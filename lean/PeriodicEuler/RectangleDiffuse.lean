-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Rectangle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace RectBV.Data

/-- A test is bounded on the closed rectangle, so it preserves integrability
for any measure concentrated on the open rectangle. -/
theorem test_integrable {H : ℝ} {μ : Measure Point} {d : Point → ℝ} {φ : ScalarField}
    (box : ∀ᵐ z ∂μ, z ∈ RectBV.box H) (test : Test φ) (di : Integrable d μ) :
    Integrable (fun z => φ z.1 z.2 * d z) μ := by
  have hc : IsCompact (Icc (0 : ℝ) H ×ˢ Icc (0 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn test.1.continuous.continuousOn
  refine di.bdd_mul (c := M) test.1.continuous.aestronglyMeasurable ?_
  filter_upwards [box] with z hz
  exact hM z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

private theorem period_integral_limit {μ : Measure Point} {g : Point → ℝ}
    {η : ℕ → ℝ → ℝ} (smooth : ∀ n, ContDiff ℝ 1 (η n))
    (bound : ∀ n x, η n x ∈ Icc (0 : ℝ) 1)
    (limit : ∀ x, Tendsto (fun n => η n x) atTop
      (𝓝 ((Ico (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x)))
    (hi : Integrable g μ) :
    Tendsto (fun n => ∫ z, η n z.2 * g z ∂μ) atTop
      (𝓝 (∫ z in Prod.snd ⁻¹' Ico (1 : ℝ) 2, g z ∂μ)) := by
  rw [← integral_indicator (measurableSet_Ico.preimage measurable_snd)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hi.norm ?_ ?_
  · intro n
    exact ((smooth n).continuous.comp continuous_snd).aestronglyMeasurable.mul hi.1
  · intro n
    filter_upwards with z
    rw [norm_mul, Real.norm_of_nonneg (bound n z.2).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (bound n z.2).2
  · filter_upwards with z
    by_cases hz : z.2 ∈ Ico (1 : ℝ) 2 <;>
      simpa [indicator, hz] using (limit z.2).mul_const (g z)

/-- Restrict both terms of the BV formula to one period, retaining any
mass on the seam at x = 1. -/
theorem Split.period_limit {D : Data} {U : Flow} {V : Set State} {H : ℝ}
    (s : D.Split U V H) {φ : ScalarField} (test : Test φ)
    {η : ℕ → ℝ → ℝ} (smooth : ∀ n, ContDiff ℝ 1 (η n))
    (bound : ∀ n x, η n x ∈ Icc (0 : ℝ) 1)
    (limit : ∀ x, Tendsto (fun n => η n x) atTop
      (𝓝 ((Ico (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x)))
    {d j : Point → ℝ} (di : Integrable d D.μ) (ji : Integrable j D.length) :
    Tendsto (fun n => (∫ z, η n z.2 * φ z.1 z.2 * d z ∂D.μ) +
      (∫ z, η n z.2 * φ z.1 z.2 * j z ∂D.length)) atTop
      (𝓝 ((∫ z in Prod.snd ⁻¹' Ico (1 : ℝ) 2, φ z.1 z.2 * d z ∂D.μ) +
        (∫ z in Prod.snd ⁻¹' Ico (1 : ℝ) 2, φ z.1 z.2 * j z ∂D.length))) := by
  have hd := test_integrable (H := H) (s.precise.mono fun _ hz => hz.1) test di
  have hj := test_integrable (H := H) (s.jumps.mono fun _ hz => hz.1) test ji
  simp_rw [mul_assoc]
  exact (period_integral_limit smooth bound limit hd).add
    (period_integral_limit smooth bound limit hj)

end RectBV.Data
end PeriodicEuler
end
end
