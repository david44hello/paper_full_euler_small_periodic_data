-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Rectangle

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory WeakPeriod
open scoped Topology
namespace RectBV
set_option autoImplicit false

variable {H K : ℝ} {u ψ : ScalarField}

structure TimePath (u : ScalarField) (H K : ℝ) : Prop where
  pos : 0 ≤ H
  nn : 0 ≤ K
  measurable : IntegrableOn (Function.uncurry u) (Icc 0 H ×ˢ Icc 0 2)
  slices : ∀ t ∈ Icc 0 H, IntegrableOn (u t) (Icc 0 2)
  close : ∀ s t, 0 ≤ s → s ≤ t → t ≤ H →
    (∫ x in (0:ℝ)..2, |u t x - u s x|) ≤ K * (t-s)

def changeRate (u ψ : ScalarField) (t : ℝ) :=
  ∫ x in (0:ℝ)..2, u t x * deriv (fun r => ψ r x) t

def change (u ψ : ScalarField) (a b : ℝ) :=
  (localPair u ψ b - localPair u ψ a) - ∫ t in a..b, changeRate u ψ t

private theorem h₂ : (0:ℝ) ≤ 2 := by norm_num

variable (h : TimePath u H K) (smooth : ContDiff ℝ 1 (Function.uncurry ψ))

include h smooth in
theorem TimePath.integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    IntervalIntegrable (changeRate u ψ) volume a b := by
  have hi := (integrableOn_mul_derivs h.measurable smooth).1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  unfold changeRate
  simp_rw [intervalIntegral.integral_of_le h₂, ← integral_Icc_eq_integral_Ioc]
  exact IntegrableOn.mono_set hi.integral_prod_left (Icc_subset_Icc ha hb)

include h in
theorem TimePath.pair_gap {s t B : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ H)
    {w : ℝ → ℝ} (cont : Continuous w) (bound : ∀ x ∈ Icc (0:ℝ) 2, |w x| ≤ B) :
    |(∫ x in (0:ℝ)..2, u t x * w x) - (∫ x in (0:ℝ)..2, u s x * w x)| ≤ B * (K * (t-s)) := by
  have i (r : ℝ) (hr : r ∈ Icc 0 H) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr (h.slices r hr)
  have j := i t ⟨hs.trans st,ht⟩
  have k := i s ⟨hs,st.trans ht⟩
  have bj := j.mul_continuousOn cont.continuousOn
  have bk := k.mul_continuousOn cont.continuousOn
  rw [← intervalIntegral.integral_sub bj bk,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm h₂).trans ?_
  have nn := (abs_nonneg _).trans (bound 0 ⟨le_rfl,h₂⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.close s t hs st ht) nn)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h₂ (bj.sub bk).norm ((j.sub k).abs.const_mul B)
  intro x hx
  simp only [Real.norm_eq_abs,← sub_mul, abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (bound x hx) (abs_nonneg _)

include h smooth in
theorem TimePath.motion {s t D : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ H)
    (nn : 0 ≤ D) (bd : ∀ z ∈ Icc (0:ℝ) H ×ˢ Icc (0:ℝ) 2,
      |deriv (fun r => ψ r z.2) z.1| ≤ D)
    (frozen : IntervalIntegrable (changeRate (fun _ => u s) ψ) volume s t) :
    |(∫ r in s..t, changeRate u ψ r) - (∫ r in s..t, changeRate (fun _ => u s) ψ r)| ≤
      D * K * (t-s)^2 := by
  have i := h.integrable smooth hs st ht
  rw [← intervalIntegral.integral_sub i frozen,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm st).trans ?_
  have point (r : ℝ) (hr : r ∈ Icc s t) :
      ‖changeRate u ψ r - changeRate (fun _ => u s) ψ r‖ ≤ D * (K * (t-s)) := by
    have hit : r ∈ Icc 0 H := ⟨hs.trans hr.1,hr.2.trans ht⟩
    rw [Real.norm_eq_abs]
    have cont : Continuous (fun x => deriv (fun y => ψ y x) r) :=
      (continuous_time_deriv smooth).comp (continuous_const.prodMk continuous_id)
    refine (h.pair_gap hs hr.1 hit.2 cont (fun x hx => bd (r,x) ⟨hit,hx⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub hr.2 le_rfl) h.nn) nn
  refine (intervalIntegral.integral_mono_on st (i.sub frozen).norm intervalIntegrable_const
    point).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

end RectBV

end PeriodicEuler
end
end
