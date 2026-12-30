-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineReach
public import PeriodicEuler.LineRestore
public import PeriodicEuler.FanBound
public import PeriodicEuler.FanCone
public import PeriodicEuler.LineDistance
public import PeriodicEuler.EulerFields

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

namespace Cauchy

variable (q : Cauchy G base R) (chart : ChartBounds G (closedBall base R) C)
    {u : Profile}

include chart in
theorem local_bv (hu : LineStart G base q.δ u) {t : ℝ} (ht : 0 ≤ t) :
    BoundedVariationOn (q.S u t) univ := by
  have hm := zero_le_one.trans q.one
  have h : eVariationOn (conservedProfile G (q.S u t)) univ ≤ ENNReal.ofReal (q.M*q.δ) := by
    rw [ENNReal.ofReal_mul hm]
    exact (q.tv u hu t ht).trans (mul_le_mul_right hu.2.2.1 _)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (chart.var_backward (q.range u hu t ht) h)

include chart in
theorem local_gap (hu : LineStart G base q.δ u) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (a b : ℝ) (le : a ≤ b) :
    gap a b (q.S u s) (q.S u t) ≤ C*q.M * |s-t| := by
  refine (chart.gap_backward (q.range _ hu _ hs) (q.range _ hu _ ht)
    (q.local_bv chart hu hs) (q.local_bv chart hu ht) le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.time u hu s hs t ht a b le) chart.positive.le

def BorelFromLine : Prop :=
  ∀ {H K : ℝ} {U : Flow}, (∀ t ∈ Icc 0 H, BoundedVariationOn (U t) univ) →
    (∀ t ∈ Icc 0 H, ∀ x, ContinuousWithinAt (U t) (Ici x) x) →
    (∀ s ∈ Icc (0:ℝ) H, ∀ t ∈ Icc (0:ℝ) H, ∀ a b : ℝ, a ≤ b →
      gap a b (U s) (U t) ≤ K * |s-t|) →
    Measurable (fun p : ↥(Icc (0:ℝ) H) × ℝ => U p.1 p.2)

include chart in
/-- The small neighbourhood of initial states need not itself be
invariant. Its forward orbit gives the common domain for unit starts. -/
theorem unit (borel : BorelFromLine) (hr : 0 < R)
    (smooth : ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)), ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x) :
    ∃ a : SmallSemigroup G base R, a.S = q.S ∧ ∀ u ∈ a.dom, LineStart G base q.δ u := by
  obtain ⟨δ,dom,hd,small,seeds,inv,shift⟩ := q.invariant_domain hr chart
  have mem {u} (hu : u ∈ dom) (x) : u x ∈ closedBall base R := by
    simpa only [q.initial u (seeds u hu)] using q.range _ (seeds _ hu) _ le_rfl x
  have meas (u) (hu : u ∈ dom) (T : ℝ) :
      Measurable (fun p : ↥(Icc (0:ℝ) T) × ℝ => q.S u p.1 p.2) :=
    borel (K := C*q.M) (fun _ ht => q.local_bv chart (seeds _ hu) ht.1)
      (fun _ ht => q.right _ (seeds _ hu) _ ht.1)
      (fun _ hs _ ht => q.local_gap chart (seeds _ hu) hs.1 ht.1)
  refine ⟨⟨dom,q.S,δ,q.speed,max q.M q.δ,hd,q.nonneg,
      q.radius.le.trans (le_max_right _ _),small,fun _ hu => (seeds _ hu).1,
      fun _ hu => mem hu,fun _ hu => (seeds _ hu).2.2.1.trans (ENNReal.ofReal_le_ofReal
        (le_max_right _ _)),fun _ hu => q.initial _ (seeds _ hu),
      fun _ hu _ ht => inv _ hu _ ht.1,?_,?_,?_,?_,fun u hu t _ => meas u hu t,?_⟩,rfl,seeds⟩
  · intro u hu s t hs ht _
    exact q.compose _ (seeds _ hu) s t hs ht (seeds _ (inv _ hu _ hs))
  · intro u hu r
    exact ⟨shift u hu r,fun t ht => q.shift u (seeds _ hu) r t ht.1⟩
  · intro u hu s hs t ht a b le
    exact (q.time _ (seeds _ hu) _ hs.1 _ ht.1 a b le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · intro u hu v hv a b t ht le
    have bound := q.stability u (seeds _ hu) v (seeds _ hv) _ _ t ht.1 le
    rw [add_sub_cancel_right,sub_add_cancel] at bound
    have span := mul_nonneg q.nonneg ht.1
    have ab := (le_add_of_nonneg_right span).trans (le.trans (sub_le_self _ span))
    refine bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact intervalIntegral.integral_nonneg ab (fun _ _ => dist_nonneg)
  intro u hu T hT
  have seed := seeds _ hu
  exact InteriorLaws.restore (K := C*q.M) hT.1 (q.laws u seed T)
    (fun _ ht => q.local_bv chart seed ht.1)
    (fun _ hs _ ht => q.local_gap chart seed hs.1 ht.1 0 2 (by norm_num))
    (fun _ ht => q.range _ seed _ ht.1) (isCompact_closedBall base R) (meas u hu T) smooth

end Cauchy

end PeriodicEuler
end
end
