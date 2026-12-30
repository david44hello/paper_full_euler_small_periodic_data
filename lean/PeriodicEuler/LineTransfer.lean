-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineSource
public import PeriodicEuler.LineMetric
public import PeriodicEuler.LineChart
public import PeriodicEuler.LineSteps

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

def startRadius (C : ℝ) := min R (min a.δ (a.δ / C))

include hr chart in
theorem start_pos : 0 < a.startRadius C :=
  lt_min hr (lt_min a.radius (div_pos a.radius chart.positive))

include chart in
theorem mem_of_data {u : Profile} (hu : LineData base (a.startRadius C) u) : u ∈ a.dom := by
  have sub : a.startRadius C ≤ R := min_le_left _ _
  have le : a.startRadius C ≤ min a.δ (a.δ/C) := min_le_right _ _
  have val : ∀ x, u x ∈ closedBall base R := fun x => (hu.near x).trans sub
  have small : C*a.startRadius C ≤ a.δ := by
    rw [mul_comm]
    exact (le_div_iff₀ chart.positive).mp (le.trans (min_le_right _ _))
  exact a.small u ⟨hu.right,fun x => (hu.near x).trans (le.trans (min_le_left _ _)),
    (chart.var_forward val hu.variation).trans (ENNReal.ofReal_le_ofReal small),hu.tails⟩

include chart in
theorem variation {u : Profile} (hu : u ∈ a.dom) :
    eVariationOn u univ ≤ ENNReal.ofReal (C*a.M) :=
  chart.var_backward (a.inside u hu) (a.tv u hu)

include chart in
theorem bv {u : Profile} (hu : u ∈ a.dom) : BoundedVariationOn u univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (a.variation chart hu)

include chart in
theorem time_gap {P : Flow} (hp : a.member P)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    {l r : ℝ} (le : l ≤ r) : gap l r (P s) (P t) ≤ C*a.M * |s-t| := by
  have x := a.path_mem hp hs
  have y := a.path_mem hp ht
  refine (chart.gap_backward (a.inside _ x) (a.inside _ y) (a.bv chart x) (a.bv chart y) le).trans ?_
  obtain ⟨u,hu,rfl⟩ := hp
  rw [a.path_eq hs,a.path_eq ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.time u hu _ hs _ ht l r le) chart.positive.le

include chart in
theorem comparison {P Q : Flow} (hp : a.member P) (hq : a.member Q)
    (l r t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ord : l+a.speed*t ≤ r-a.speed*t) :
    gap (l+a.speed*t) (r-a.speed*t) (P t) (Q t) ≤
      (C*a.M*C)*gap l r (P 0) (Q 0) := by
  have x := a.path_mem hp ht
  have y := a.path_mem hq ht
  have span := mul_nonneg a.nonneg ht.1
  have le := (le_add_of_nonneg_right span).trans (ord.trans (sub_le_self _ span))
  refine (chart.gap_backward (a.inside _ x) (a.inside _ y) (a.bv chart x) (a.bv chart y) ord).trans ?_
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  rw [a.at_start hu,a.at_start hv,a.path_eq ht,a.path_eq ht,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((a.stability _ hu _ hv l r t ht ord).trans ?_)
    chart.positive.le
  exact mul_le_mul_of_nonneg_left (chart.gap_forward (a.inside _ hu) (a.inside _ hv)
    (a.bv chart hu) (a.bv chart hv) le) a.bound

include chart in
theorem bounds {P : Flow} (hp : a.member P) :
    (∀ t ∈ Icc (0:ℝ) 1, VarLe (P t) (C*a.M)) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → gap 0 1 (P s) (P t) ≤ C*a.M * (t-s) := by
  refine ⟨fun _ ht => ⟨mul_nonneg chart.positive.le a.bound,
    (eVariationOn.mono _ (subset_univ _)).trans (a.variation chart (a.path_mem hp ht))⟩,?_⟩
  intro s t hs le ht
  simpa only [abs_of_nonpos (sub_nonpos.mpr le),neg_sub] using
    a.time_gap chart hp ⟨hs,le.trans ht⟩ ⟨hs.trans le,ht⟩ zero_le_one

/-- Finite speed follows from the localized comparison after transporting
both metrics. The prescribed ball is only an initial data bound. -/
def solver (hr : 0 < R) (chart : ChartBounds G (closedBall base R) C)
    (valid : ∀ x ∈ closedBall base R, InChart G x) : LineSolver G base where
  radius := a.startRadius C
  radius_pos := a.start_pos hr chart
  speed := a.speed
  speed_nonneg := a.nonneg
  line := a.member
  solve u hu := by
    have mem := a.mem_of_data chart hu
    exact ⟨a.path u,⟨u,mem,rfl⟩,Eventually.of_forall (congrFun (a.at_start mem))⟩
  right hp _ ht := a.right _ (a.path_mem hp ht)
  bv hp _ ht := a.bv chart (a.path_mem hp ht)
  chart hp _ ht x := valid _ (a.inside _ (a.path_mem hp ht) x)
  translate hp r := a.translate hp r
  finiteSpeed hp hq l r le same t ht :=
    finite_of_gap (c := a.speed) (K := C*a.M*C)
      (fun _ h => ⟨a.bv chart (a.path_mem hp h), a.bv chart (a.path_mem hq h)⟩)
      le same t ht (a.comparison chart hp hq l r t ht)

theorem error : ∃ K ≥ (0:ℝ), LineErrorFormula (a.solver hr chart valid) K := by
  have pos := mul_nonneg chart.positive.le a.bound
  refine ⟨C*a.M*C, mul_nonneg pos chart.positive.le, recover_error (mul_nonneg pos chart.positive.le)
    (fun _ _ hp hq => a.comparison chart hp hq) (fun hp => a.resumption hp) ?_⟩
  intro l r ord
  refine ⟨C*a.M,pos,?_⟩
  intro P hp _ t ht
  simpa only [sub_zero,abs_of_nonneg ht.1] using
    a.time_gap chart hp ht ⟨le_rfl,zero_le_one⟩ ord

end SmallSemigroup

end PeriodicEuler
end
end
