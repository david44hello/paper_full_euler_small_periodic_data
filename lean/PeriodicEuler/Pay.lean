-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Clusters

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler

/-- Theorem 4.1, averaging the shock estimate over the short interval.
Only the coefficient of the shock sum needs a sign at this step. -/
theorem pay_of_ae {g E σ : ℝ → ℝ} {t τ C B R : ℝ}
    (hτ : 0 < τ) (hwidth : 2 * τ ≤ 1) (hC : 0 ≤ C)
    (hi : IntegrableOn σ (Icc t (t + 1)))
    (hσ : 0 ≤ᵐ[volume.restrict (Icc t (t + 1))] σ)
    (hb : (∫ r in Icc t (t + 1), σ r) ≤ B * (E (t + 1) - E t))
    (hp : ∀ᵐ r ∂volume.restrict (Icc (t + τ) (t + 2 * τ)), g t ≤ C * σ r + R) :
    g t ≤ C / τ * B * (E (t + 1) - E t) + R := by
  have hs : Icc (t + τ) (t + 2 * τ) ⊆ Icc t (t + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hτ, mul_comm _ τ, mul_assoc]
  calc
    τ * (g t - R) = ∫ _ in Icc (t + τ) (t + 2 * τ), g t - R := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    _ ≤ ∫ r in Icc (t + τ) (t + 2 * τ), C * σ r := by
      apply integral_mono_ae (integrable_const _) ((hi.mono_set hs).integrable.const_mul C)
      exact hp.mono fun _ h => sub_le_iff_le_add.mpr h
    _ ≤ C * (B * (E (t + 1) - E t)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi hσ
        (Eventually.of_forall fun _ hr => hs hr)).trans hb) hC

/-- Supply the interior estimate for Corollary 4.2 from the entropy budget
and the two-time shock estimate in Theorem 4.1. -/
theorem ClusterControl.of_pay {D : Set ℝ} {g E σ : ℝ → ℝ} {τ C B k m budget : ℝ}
    (hτ : 0 < τ) (hwidth : 2 * τ ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (initial : ∀ ⦃x y : ℝ⦄, y ∈ D → 0 ≤ x → x ≤ y → x ∈ D)
    (small : 0 ≤ k ∧ 6 * k ≤ 1) (cap : 0 ≤ m) (entropy : MonotoneOn E (Ici 0))
    (gain : ∀ t : ℝ, 0 ≤ t → E t - E 0 ≤ budget) (bounded : ∀ᵐ t : ℝ, t ∈ D → g t ≤ m)
    (hb : ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ∈ D → IntegrableOn σ (Icc t (t + 1)) ∧
      (0 ≤ᵐ[volume.restrict (Icc t (t + 1))] σ) ∧
      (∫ r in Icc t (t + 1), σ r) ≤ B * (E (t + 1) - E t))
    (hp : ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ∈ D →
      ∀ᵐ r ∂volume.restrict (Icc (t + τ) (t + 2 * τ)),
        g t ≤ C * σ r + k * peak g (window D (t - 1) (t + 1))) :
    ClusterControl D g E (C / τ * B) k m budget := by
  refine ⟨initial, by positivity, small, cap, entropy, gain, bounded, ?_⟩
  filter_upwards [hb, hp] with t ht hr
  intro h1 hD
  obtain ⟨hi, hσ, hbound⟩ := ht h1 hD
  refine ⟨_, peak_spec cap ?_, pay_of_ae hτ hwidth hC hi hσ hbound (hr h1 hD)⟩
  filter_upwards [bounded] with r h using fun x => h x.1

end PeriodicEuler
end
end
