-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FrontConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Localize FrontConvergence
variable {G : Gas} {base : State} {L : LineSolver G base}

private theorem line_interval_integrable {f : Profile} {l r : ℝ}
    (hf : BoundedVariationOn f univ) (_hlr : l ≤ r) :
    IntervalIntegrable f volume l r := hf.intervalIntegrable (subset_univ _)

/-- Exact agreement follows from the local Lipschitz inequality. -/
theorem FrontConvergence.finite_of_gap {V W : Flow} {a b c K : ℝ}
    (bv : ∀ s ∈ Icc (0:ℝ) 1, BoundedVariationOn (V s) univ ∧ BoundedVariationOn (W s) univ)
    (hab : a < b) (same : EqOn (V 0) (W 0) (Ioo a b))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (stab : a + c*t ≤ b - c*t →
      gap (a + c*t) (b - c*t) (V t) (W t) ≤ K * gap a b (V 0) (W 0)) :
    ∀ᵐ x : ℝ, x ∈ Ioo (a + c*t) (b - c*t) → V t x = W t x := by
  by_cases hle : a + c*t ≤ b - c*t
  · have h₀ : gap a b (V 0) (W 0) = 0 := by
      rw [gap_congr hab.le (V 0) same.symm]
      simp [gap]
    have hg : gap (a + c*t) (b - c*t) (V t) (W t) = 0 := by
      apply le_antisymm _ (gap_nonneg hle _ _)
      simpa only [h₀, mul_zero] using stab hle
    rw [gap, intervalIntegral.integral_of_le hle] at hg
    have hv : Integrable (V t)
        (volume.restrict (Ioc (a + c*t) (b - c*t))) :=
      (line_interval_integrable (bv t ht).1 hle).1
    have hw : Integrable (W t)
        (volume.restrict (Ioc (a + c*t) (b - c*t))) :=
      (line_interval_integrable (bv t ht).2 hle).1
    have hd : Integrable (fun x => dist (V t x) (W t x))
        (volume.restrict (Ioc (a + c*t) (b - c*t))) := by
      simp only [dist_eq_norm]
      exact (hv.sub hw).norm
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (a + c*t) (b - c*t))]
        (fun x => dist (V t x) (W t x)) :=
      Eventually.of_forall fun _ => dist_nonneg
    have hz : ∀ᵐ x ∂volume.restrict (Ioc (a + c*t) (b - c*t)),
        dist (V t x) (W t x) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hn hd).mp hg
    rw [ae_restrict_iff' measurableSet_Ioc] at hz
    filter_upwards [hz] with x hx
    intro hm
    exact dist_eq_zero.mp (hx ⟨hm.1, hm.2.le⟩)
  · filter_upwards with x
    intro hx
    exact (hle (hx.1.trans hx.2).le).elim

end PeriodicEuler
end
end
