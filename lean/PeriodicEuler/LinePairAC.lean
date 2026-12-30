-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTest

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace PeriodicEuler
namespace LineTest
set_option autoImplicit false

/-- Pairing a smooth observable with a moving local test is absolutely
continuous in time on the fixed spatial interval [0, 2]. -/
theorem pairing {U : Flow} {V : Set State} {H K : ℝ} {f : State → ℝ} {ψ : ScalarField}
    (hH : 0 ≤ H) (bv : ∀ t ∈ Icc 0 H, BoundedVariationOn (U t) univ)
    (time : ∀ s ∈ Icc (0 : ℝ) H, ∀ t ∈ Icc (0 : ℝ) H,
      FrontConvergence.gap 0 2 (U s) (U t) ≤ K * |s - t|)
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (compact : IsCompact V)
    (smooth : ∀ y ∈ V, ContDiffAt ℝ 1 f y) (test : WeakPeriod.LocalTest ψ) :
    AbsolutelyContinuousOnInterval (WeakPeriod.localPair (field U f) ψ) 0 H := by
  suffices hlip : ∃ C, LipschitzOnWith C (WeakPeriod.localPair (field U f) ψ) (Icc 0 H) by
    obtain ⟨C, lip⟩ := hlip
    rw [← uIcc_of_le hH] at lip
    exact lip.absolutelyContinuousOnInterval
  obtain ⟨L, lip⟩ := exists_lipschitzOnWith_of_contDiffAt compact smooth
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn lip.continuousOn
  have box : IsCompact (Icc 0 H ×ˢ Icc (0 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := box.exists_bound_of_continuousOn test.1.continuous.continuousOn
  obtain ⟨D, hD⟩ := box.exists_bound_of_continuousOn
    (WeakPeriod.continuous_time_deriv test.1).continuousOn
  have hi (t : ℝ) (ht : t ∈ Icc 0 H) :
      IntervalIntegrable (fun x => field U f t x * ψ t x) volume 0 2 := by
    have hu : IntervalIntegrable (field U f t) volume 0 2 :=
      (lip.comp_boundedVariationOn (fun x _ => inside t ht x) (bv t ht)).intervalIntegrable
        (subset_univ _)
    have hx : Continuous (ψ t) := test.1.continuous.comp (continuous_const.prodMk continuous_id)
    exact hu.mul_continuousOn hx.continuousOn
  refine ⟨_, LipschitzOnWith.of_dist_le' (K := M * L * K + 2 * B * D) ?_⟩
  intro s hs t ht
  have hgap : FrontConvergence.gap 0 2 (U s) (U t) ≤ K * dist s t := by
    rw [Real.dist_eq]
    exact time s hs t ht
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM (s, 0) ⟨hs, le_rfl, h02⟩)
  have point (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) :
      ‖field U f s x * ψ s x - field U f t x * ψ t x‖ ≤
        M * L * dist (U s x) (U t x) + B * (D * dist s t) := by
    have hd : ContDiff ℝ 1 (fun r => ψ r x) := test.1.comp (contDiff_id.prodMk contDiff_const)
    have hψ : ‖ψ s x - ψ t x‖ ≤ D * dist s t := by
      rw [dist_eq_norm]
      exact (convex_Icc (0 : ℝ) H).norm_image_sub_le_of_norm_deriv_le
        (fun r _ => hd.differentiable one_ne_zero r) (fun r hr => hD (r, x) ⟨hr, hx⟩) ht hs
    have hf := lip.dist_le_mul _ (inside s hs x) _ (inside t ht x)
    rw [dist_eq_norm] at hf
    have hb := hB _ (inside t ht x)
    unfold field
    rw [show f (U s x) * ψ s x - f (U t x) * ψ t x =
      ψ s x * (f (U s x) - f (U t x)) + f (U t x) * (ψ s x - ψ t x) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_assoc M]
    exact add_le_add (mul_le_mul (hM (s, x) ⟨hs, hx⟩) hf (norm_nonneg _) hM₀)
      (mul_le_mul hb hψ (norm_nonneg _) ((norm_nonneg _).trans hb))
  have hd : IntervalIntegrable (fun x => dist (U s x) (U t x)) volume 0 2 := by
    simp only [dist_eq_norm]
    exact (((bv s hs).intervalIntegrable (subset_univ _)).sub
      ((bv t ht).intervalIntegrable (subset_univ _))).norm
  have h₁ := hd.const_mul (M * (L : ℝ))
  have h₂ : IntervalIntegrable (fun _ : ℝ => B * (D * dist s t)) volume 0 2 :=
    intervalIntegrable_const
  rw [dist_eq_norm, WeakPeriod.localPair, WeakPeriod.localPair,
    ← intervalIntegral.integral_sub (hi s hs) (hi t ht)]
  refine (intervalIntegral.norm_integral_le_integral_norm h02).trans ?_
  refine (intervalIntegral.integral_mono_on h02 ((hi s hs).sub (hi t ht)).norm
    (h₁.add h₂) point).trans ?_
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hgap (mul_nonneg hM₀ L.coe_nonneg))
    le_rfl).trans_eq (by ring)

end LineTest
end PeriodicEuler
end
end
