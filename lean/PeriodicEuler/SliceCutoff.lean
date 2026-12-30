-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
namespace EntropySlice

/-- Interior time tests approaching the open cut pointwise, including at both
endpoints. This choice of endpoint values matters for arbitrary site measures. -/
structure TimeCut (H s t : ℝ) where
  η : ℕ → ℝ → ℝ
  smooth : ∀ n, ContDiff ℝ 1 (η n)
  support : ∀ n, ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo 0 H ∧ ∀ r ∉ K, η n r = 0
  bound : ∀ n r, η n r ∈ Icc (0 : ℝ) 1
  limit : ∀ r, Tendsto (fun n => η n r) atTop (𝓝 ((Ioo s t).indicator (fun _ => (1 : ℝ)) r))

namespace TimeCut
variable {H s t : ℝ}

/-- The plateau and its slightly larger support may both be empty. -/
theorem exists_cut (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) : Nonempty (TimeCut H s t) := by
  let ε (n : ℕ) : ℝ := (t - s + 1) * (1 / ((n : ℝ) + 1))
  have pos (n) : 0 < ε n :=
    mul_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hst) zero_lt_one) (by positivity)
  have small : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t - s + 1)
  let K (n : ℕ) := Icc (s + ε n / 2) (t - ε n / 2)
  have inside (n) : K n ⊆ Ioo s t :=
    Icc_subset_Ioo (lt_add_of_pos_right _ (half_pos (pos n))) (sub_lt_self _ (half_pos (pos n)))
  have gap (n) : Icc (s + ε n) (t - ε n) ⊆ Ioo (s + ε n / 2) (t - ε n / 2) :=
    Icc_subset_Ioo (by linarith [pos n]) (by linarith [pos n])
  choose η smooth range supp one using fun n =>
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_Ioo isClosed_Icc (gap n)
  have off (n r) (hr : r ∉ K n) : η n r = 0 := by
    rw [← Function.notMem_support, supp n]
    exact fun h => hr (Ioo_subset_Icc_self h)
  refine ⟨⟨η, smooth, fun n => ⟨K n, isCompact_Icc,
    (inside n).trans (Ioo_subset_Ioo hs ht), off n⟩,
    fun n r => range n (mem_range_self r), ?_⟩⟩
  intro r
  refine tendsto_const_nhds.congr' ?_
  by_cases hr : r ∈ Ioo s t
  · filter_upwards [small.eventually_lt_const (sub_pos.mpr hr.1),
      small.eventually_lt_const (sub_pos.mpr hr.2)] with n hl hu
    rw [indicator_of_mem hr]
    exact ((one n r).mp ⟨by linarith, by linarith⟩).symm
  · filter_upwards with n
    rw [indicator_of_notMem hr]
    exact (off n r fun h => hr (inside n h)).symm

variable (c : TimeCut H s t)

/-- Only the part of the integrand on the open slab needs a majorant. -/
private theorem integral_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {τ g b : X → ℝ} (hτ : Measurable τ) (hg : AEStronglyMeasurable g μ)
    (hb : Integrable b μ) (bound : ∀ x, τ x ∈ Ioo 0 H → ‖g x‖ ≤ ‖b x‖) :
    Tendsto (fun n => ∫ x, c.η n (τ x) * g x ∂μ) atTop
      (𝓝 (∫ x in τ ⁻¹' Ioo s t, g x ∂μ)) := by
  rw [← integral_indicator (measurableSet_Ioo.preimage hτ)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hb.norm ?_ ?_
  · intro n
    exact ((c.smooth n).continuous.measurable.comp hτ).aestronglyMeasurable.mul hg
  · intro n
    obtain ⟨K, _, hK, off⟩ := c.support n
    filter_upwards with x
    by_cases hx : τ x ∈ K
    · rw [norm_mul, Real.norm_of_nonneg (c.bound n _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (c.bound n _).2).trans (bound x (hK hx))
    · simp [off _ hx]
  · filter_upwards with x
    by_cases hx : τ x ∈ Ioo s t <;>
      simpa [indicator, hx] using (c.limit (τ x)).mul_const (g x)

/-- Lebesgue time gives zero mass to the endpoints of the cut. -/
theorem time_limit (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume 0 H) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..H, c.η n r * f r) atTop (𝓝 (∫ r in s..t, f r)) := by
  have hH := hs.trans (hst.trans ht)
  have sub : Ioo s t ⊆ Ioc 0 H := (Ioo_subset_Ioo hs ht).trans Ioo_subset_Ioc_self
  have hf : Integrable f (volume.restrict (Ioc 0 H)) := hi.1
  have h := c.integral_limit measurable_id hf.1 hf (fun _ _ => le_rfl)
  rw [preimage_id, Measure.restrict_restrict_of_subset sub] at h
  simp_rw [intervalIntegral.integral_of_le hH, intervalIntegral.integral_of_le hst]
  rw [integral_Ioc_eq_integral_Ioo (x := s)]
  exact h

/-- Uniform bound on a closed time slab and one closed period. -/
theorem test_bound {φ : ScalarField} (hH : 0 ≤ H) (test : Test φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (0 : ℝ) H, ∀ x ∈ Icc (0 : ℝ) 1, ‖φ r x‖ ≤ M := by
  have hc : IsCompact (Icc (0 : ℝ) H ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn test.1.continuous.continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, hH⟩, le_rfl, zero_le_one⟩),
    fun r hr x hx => hM (r, x) ⟨hr, hx⟩⟩

/-- The site measure may have atoms at the cut times or infinite total mass. -/
theorem site_limit (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)
    {μ : Measure Site} {d : Site → ℝ} {φ : ScalarField} (hi : Integrable d μ) (test : Test φ) :
    Tendsto (fun n => ∫ z, (c.η n z.1 * φ z.1 z.2) * d z ∂μ) atTop
      (𝓝 (∫ z in {z : Site | z.1 ∈ Ioo s t}, φ z.1 z.2 * d z ∂μ)) := by
  obtain ⟨M, hM, hφ⟩ := test_bound (hs.trans (hst.trans ht)) test
  have hc : Continuous (fun z : Site => φ z.1 z.2) :=
    test.1.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  simp_rw [mul_assoc]
  refine c.integral_limit measurable_fst (hc.aestronglyMeasurable.mul hi.1) (hi.const_mul M) ?_
  intro z hz
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right
    (hφ _ (Ioo_subset_Icc_self hz) _ (Ico_subset_Icc_self z.2.property)) (norm_nonneg _)

end TimeCut
end EntropySlice
end PeriodicEuler
end
end
