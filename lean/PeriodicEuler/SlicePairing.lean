-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace PeriodicEuler
open FrontConvergence

/-- Ambient C¹ regularity at the points of a compact set gives one
Lipschitz constant on the set, even when the set is not convex. -/
theorem exists_lipschitzOnWith_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} {f : E → F} (compact : IsCompact V)
    (smooth : ∀ y ∈ V, ContDiffAt ℝ 1 f y) : ∃ L, LipschitzOnWith L f V := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
  intro y hy
  obtain ⟨L, W, hW, lip⟩ := (smooth y hy).exists_lipschitzOnWith
  exact ⟨L, W, mem_nhdsWithin_of_mem_nhds hW, lip⟩

variable {U : Flow} {H K : ℝ} {V : Set State} {f : State → ℝ} {φ : ScalarField}

/-- Pairing with a moving test costs the L¹ change of the profile and
the change of the test at fixed spatial position. -/
theorem Slab.pairing_lipschitz (sl : Slab U H K)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t))
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (compact : IsCompact V)
    (smooth : ∀ y ∈ V, ContDiffAt ℝ 1 f y) (test : Test φ) :
    ∃ C, LipschitzOnWith C (pairing (field U f) φ) (Icc 0 H) := by
  obtain ⟨L, lip⟩ := exists_lipschitzOnWith_of_contDiffAt compact smooth
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn lip.continuousOn
  have box : IsCompact (Icc 0 H ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := box.exists_bound_of_continuousOn test.1.continuous.continuousOn
  obtain ⟨D, hD⟩ := box.exists_bound_of_continuousOn
    (WeakPeriod.continuous_time_deriv test.1).continuousOn
  have hi (t : ℝ) (ht : t ∈ Icc 0 H) :
      IntervalIntegrable (fun x => field U f t x * φ t x) volume 0 1 := by
    have hu : IntervalIntegrable (field U f t) volume 0 1 :=
      (lip.comp_boundedVariationOn (fun x _ => inside t ht x) (bv t ht).2.2).intervalIntegrable
        (by rw [uIcc_of_le zero_le_one])
    have hx : Continuous (φ t) := test.1.continuous.comp (continuous_const.prodMk continuous_id)
    exact hu.mul_continuousOn hx.continuousOn
  refine ⟨_, LipschitzOnWith.of_dist_le' (K := M * L * K + B * D) ?_⟩
  intro s hs t ht
  have hgap : gap 0 1 (U s) (U t) ≤ K * dist s t := by
    rcases le_total s t with h | h
    · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact sl.time s t hs.1 h ht.2
    · rw [gap_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact sl.time t s ht.1 h hs.2
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM (s, 0) ⟨hs, le_rfl, zero_le_one⟩)
  have point (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖field U f s x * φ s x - field U f t x * φ t x‖ ≤
        M * L * dist (U s x) (U t x) + B * (D * dist s t) := by
    have hd : ContDiff ℝ 1 (fun r => φ r x) := test.1.comp (contDiff_id.prodMk contDiff_const)
    have hφ : ‖φ s x - φ t x‖ ≤ D * dist s t := by
      rw [dist_eq_norm]
      exact (convex_Icc (0 : ℝ) H).norm_image_sub_le_of_norm_deriv_le
        (fun r _ => hd.differentiable one_ne_zero r) (fun r hr => hD (r, x) ⟨hr, hx⟩) ht hs
    have hf := lip.dist_le_mul _ (inside s hs x) _ (inside t ht x)
    rw [dist_eq_norm] at hf
    have hb := hB _ (inside t ht x)
    unfold field
    rw [show f (U s x) * φ s x - f (U t x) * φ t x =
      φ s x * (f (U s x) - f (U t x)) + f (U t x) * (φ s x - φ t x) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_assoc M]
    exact add_le_add (mul_le_mul (hM (s, x) ⟨hs, hx⟩) hf (norm_nonneg _) hM₀)
      (mul_le_mul hb hφ (norm_nonneg _) ((norm_nonneg _).trans hb))
  have h₁ := (dist_integrable (bv s hs) (bv t ht) 0 1).const_mul (M * (L : ℝ))
  have h₂ : IntervalIntegrable (fun _ : ℝ => B * (D * dist s t)) volume 0 1 :=
    intervalIntegrable_const
  rw [dist_eq_norm, pairing, pairing, ← intervalIntegral.integral_sub (hi s hs) (hi t ht)]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on zero_le_one ((hi s hs).sub (hi t ht)).norm
    (h₁.add h₂) point).trans ?_
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hgap (mul_nonneg hM₀ L.coe_nonneg))
    le_rfl).trans_eq (by ring)

/-- The scalar pairing is absolutely continuous up to both slab endpoints. -/
theorem Slab.pairing_ac (sl : Slab U H K) (hH : 0 < H)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t))
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (compact : IsCompact V)
    (smooth : ∀ y ∈ V, ContDiffAt ℝ 1 f y) (test : Test φ) :
    AbsolutelyContinuousOnInterval (pairing (field U f) φ) 0 H := by
  obtain ⟨C, lip⟩ := sl.pairing_lipschitz bv inside compact smooth test
  rw [← uIcc_of_le hH.le] at lip
  exact lip.absolutelyContinuousOnInterval

end PeriodicEuler
end
end
