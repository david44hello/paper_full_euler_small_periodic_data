-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CauchyApply
public import PeriodicEuler.StandaloneShort

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

/-- Every unit line run used in the periodic construction is an actual
orbit of one Cauchy solver with the elementary Riemann property. -/
def FromCauchy (L : LineInput G base) : Prop :=
  ∃ R > (0:ℝ), ∃ q : Cauchy G base R, Nonempty q.Elementary ∧
    ∀ V, L.line V → LineStart G base q.δ (V 0) ∧
      ∀ t ∈ Icc (0:ℝ) 1, V t = q.S (V 0) t

namespace CauchyTheory

theorem local_choice (src : CauchyTheory G base) (gas : G.Regular base)
    (r : ℝ) (hr : 0 < r) :
    ∃ L : LineInput G base, FromCauchy L ∧ LineRange L (closedBall base r) ∧
      Nonempty (LineModels L.toLineSolver) ∧ LineBounds L ∧
        ∃ K ≥ (0:ℝ), LineErrorFormula L.toLineSolver K := by
  obtain ⟨r₀,pos,source⟩ := src gas.fields
  obtain ⟨R,C,hR,cap,chart,valid,smooth⟩ := gas.line_chart (lt_min hr pos)
  obtain ⟨q,⟨fan⟩⟩ := source R ⟨hR,cap.trans (min_le_right _ _)⟩
  obtain ⟨a,same,seeds⟩ := q.unit chart right_trace_borel hR smooth
  obtain ⟨models⟩ := fan.models gas a same seeds hR chart valid
  refine ⟨a.line hR chart valid smooth,⟨R,hR,q,⟨fan⟩,?_⟩,?_,⟨models.models hR chart valid⟩,
    a.line_bounds hR chart valid smooth,a.error hR chart valid⟩
  · rintro _ ⟨u,hu,rfl⟩
    rw [a.at_start hu]
    exact ⟨seeds _ hu, fun t ht => (a.path_eq ht u).trans (congrFun (congrFun same u) t)⟩
  intro P hp t ht x
  exact closedBall_subset_closedBall (cap.trans (min_le_left _ _))
    (a.inside _ (a.path_mem hp ht) x)

theorem choose (src : CauchyTheory G base) (gas : G.Regular base) :
    ∃ line : LineTheory G base, ∀ (r : ℝ) (hr : 0 < r), FromCauchy (line.solver r hr) := by
  choose solver prop using src.local_choice gas
  exact ⟨⟨solver,fun r hr => (prop r hr).2.1,fun r hr => (prop r hr).2.2.1.some,
    fun r hr => (prop r hr).2.2.2.1, fun r hr => (prop r hr).2.2.2.2⟩,
    fun r hr => (prop r hr).1⟩

/-- Restrict the radius of the selected solver so that one and the
same solver supports the short-step and long-time estimates. -/
theorem choose_short (src : CauchyTheory G base) (gas : G.Regular base) :
    ∃ line : LineTheory G base, ∀ (r : ℝ) (hr : 0 < r), FromCauchy (line.solver r hr) ∧
      ∃ d ε c₀ H : ℝ, 0 < d ∧ d ≤ (line.solver r hr).smallRadius ∧ 0 < ε ∧ 0 < c₀ ∧ 0 < H ∧
        ShortEntropyOn (line.solver r hr) gas.solver.F d ε c₀ H := by
  obtain ⟨line,linked⟩ := src.choose gas
  obtain ⟨ρ,pos,_,step⟩ := short_entropy_uniform gas line
  let L : LineTheory G base :=
    { solver := fun r hr => line.solver (min r ρ) (lt_min hr pos)
      confined := fun r hr V hv t ht x =>
        closedBall_subset_closedBall (min_le_left r ρ)
          (line.confined _ (lt_min hr pos) V hv t ht x)
      fans := fun r hr => line.fans _ (lt_min hr pos)
      bounds := fun r hr => line.bounds _ (lt_min hr pos)
      error := fun r hr => line.error _ (lt_min hr pos) }
  refine ⟨L,fun r hr => ⟨linked _ (lt_min hr pos),?_⟩⟩
  obtain ⟨d,ε,c₀,H,hd,bound,he,hc,hH,done⟩ := step _ (lt_min hr pos) (min_le_right _ _)
  exact ⟨d,ε,c₀,H,hd,bound,he,hc,hH,done⟩

end CauchyTheory

end PeriodicEuler
end
end
