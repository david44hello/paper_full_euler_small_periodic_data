-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineLaw
public import PeriodicEuler.LineRiemann
public import PeriodicEuler.PeriodicData

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize FrontConvergence Budget MeasureTheory
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

namespace SmallSemigroup
variable (a : SmallSemigroup G base R) (hr : 0 < R) (chart : ChartBounds G (closedBall base R) C)
    (valid : ∀ x ∈ closedBall base R, InChart G x)
    (smooth : ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)), ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x)

def line (hr : 0 < R) (chart : ChartBounds G (closedBall base R) C)
    (valid : ∀ x ∈ closedBall base R, InChart G x)
    (smooth : ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)), ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x) :
    LineInput G base where
  toLineSolver := a.solver hr chart valid
  resume hp := a.resumption hp
  weak := a.local_laws smooth
  rightL1 P hp :=
    line_right (L := a.solver hr chart valid) (V := P) hp
      (mul_nonneg chart.positive.le a.bound) (a.bounds chart hp).2

theorem line_bounds : LineBounds (a.line hr chart valid smooth) := by
  intro P hp
  exact ⟨C*a.M,mul_nonneg chart.positive.le a.bound,a.bounds chart hp⟩

end SmallSemigroup

/-- The outside line input is the local small-variation semigroup in
conserved coordinates together with its elementary Riemann solutions.
Its data domain may shrink with the chosen range of states. -/
def StandardLine (G : Gas) (base : State) : Prop :=
  ∃ r₀ > (0:ℝ), ∀ R ∈ Ioc (0:ℝ) r₀,
    ∃ a : SmallSemigroup G base R, Nonempty a.Riemann

namespace StandardLine
variable (gas : G.Regular base) (src : StandardLine G base)

include gas src in
theorem at_radius (r : ℝ) (hr : 0 < r) :
    ∃ L : LineInput G base, LineRange L (closedBall base r) ∧
      Nonempty (LineModels L.toLineSolver) ∧ LineBounds L ∧
      ∃ K ≥ (0:ℝ), LineErrorFormula L.toLineSolver K := by
  obtain ⟨r₀,pos,all⟩ := src
  obtain ⟨R,C,hR,small,chart,valid,smooth⟩ := gas.line_chart (lt_min hr pos)
  obtain ⟨a,⟨fan⟩⟩ := all R ⟨hR,small.trans (min_le_right _ _)⟩
  refine ⟨a.line hR chart valid smooth,?_,⟨fan.models hR chart valid⟩,
    a.line_bounds hR chart valid smooth,a.error hR chart valid⟩
  intro P hp t ht x
  exact closedBall_subset_closedBall (small.trans (min_le_left _ _))
    (a.inside _ (a.path_mem hp ht) x)

/-- Select the same solver, isolated fans and time estimates before
choosing a periodic profile, observation window or density threshold. -/
def theory (gas : G.Regular base) (src : StandardLine G base) : LineTheory G base where
  solver r hr := (at_radius gas src r hr).choose
  confined r hr := (at_radius gas src r hr).choose_spec.1
  fans r hr := (at_radius gas src r hr).choose_spec.2.1.some
  bounds r hr := (at_radius gas src r hr).choose_spec.2.2.1
  error r hr := (at_radius gas src r hr).choose_spec.2.2.2

end StandardLine

end PeriodicEuler
end
end
