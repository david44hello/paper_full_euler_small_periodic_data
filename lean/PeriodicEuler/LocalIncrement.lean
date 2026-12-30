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

private theorem deriv_le_of_right_step {P : ℝ → ℝ} {s c : ℝ}
    (hc : 0 ≤ c)
    (hstep : ∀ᶠ h in 𝓝[>] (0 : ℝ), P (s+h) - P s ≤ h * c) :
    deriv P s ≤ c := by
  by_cases hd : DifferentiableAt ℝ P s
  · have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
      apply nhdsWithin_mono
      intro h hh
      exact ne_of_gt (show 0 < h from hh)
    have hlim :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left hsub
    refine le_of_tendsto hlim ?_
    filter_upwards [hstep, self_mem_nhdsWithin] with h hh hpos
    change 0 < h at hpos
    have hq : (P (s+h) - P s) / h ≤ c := by
      apply (div_le_iff₀ hpos).mpr
      rw [mul_comm]
      exact hh
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, add_comm] using hq
  · rw [deriv_zero_of_not_differentiableAt hd]
    exact hc

private theorem right_step_nonneg {t B s c : ℝ} {F : ℝ → ℝ}
    (hs : s ∈ Ioo (0 : ℝ) t)
    (lip : ∀ u ∈ Icc (0 : ℝ) t, |F u - F s| ≤ B * |u-s|)
    (hstep : ∀ᶠ h in 𝓝[>] (0 : ℝ), F (s+h) - F s ≤ h * c) :
    0 ≤ c + B := by
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < t - s :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hs.2))
  obtain ⟨h, hh, hpos, hlt⟩ := (hstep.and (hp.and hsmall)).exists
  have hu : s+h ∈ Icc (0 : ℝ) t :=
    ⟨add_nonneg hs.1.le hpos.le, by linarith⟩
  have hb := (abs_le.mp (lip (s+h) hu)).1
  rw [add_sub_cancel_left, abs_of_pos hpos] at hb
  by_contra! hneg
  linarith only [hb, hh, mul_neg_of_pos_of_neg hpos hneg]

/-- An almost-everywhere right increment bound for a scalar Lipschitz
function integrates to the full endpoint estimate. -/
theorem FrontConvergence.right_increment {t B : ℝ} {F f : ℝ → ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B)
    (lip : ∀ s ∈ Icc (0 : ℝ) t, ∀ u ∈ Icc (0 : ℝ) t,
      |F u - F s| ≤ B * |u-s|)
    (hi : IntervalIntegrable f volume 0 t)
    (step : ∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) t →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), F (s+h) - F s ≤ h * f s) :
    F t - F 0 ≤ ∫ s in (0 : ℝ)..t, f s := by
  let P : ℝ → ℝ := fun s => F s + B * s
  have hP : LipschitzOnWith (Real.toNNReal (2 * B)) P (uIcc 0 t) := by
    rw [uIcc_of_le ht, lipschitzOnWith_iff_dist_le_mul]
    intro u hu s hs
    have h₂ : 0 ≤ 2 * B := by positivity
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h₂]
    change |F u + B * u - (F s + B * s)| ≤ 2 * B * |u - s|
    calc
      _ = |(F u - F s) + B * (u - s)| := by ring_nf
      _ ≤ |F u - F s| + |B * (u - s)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hB]
        linarith only [lip s hs u hu]
  have hac : AbsolutelyContinuousOnInterval P 0 t :=
    hP.absolutelyContinuousOnInterval
  have hder : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
      0 ≤ f s + B ∧ deriv P s ≤ f s + B := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
    filter_upwards [step, hne] with s hstep hst hs
    have hs' : s ∈ Ioo (0 : ℝ) t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hinc := hstep hs'
    have hc : 0 ≤ f s + B :=
      right_step_nonneg hs' (lip s ⟨hs.1.le, hs.2⟩) hinc
    refine ⟨hc, deriv_le_of_right_step hc ?_⟩
    filter_upwards [hinc] with h hh
    dsimp only [P]
    linarith only [hh]
  have hsum : IntervalIntegrable (fun s => f s + B) volume 0 t :=
    hi.add intervalIntegrable_const
  have hle : (∫ s in (0 : ℝ)..t, deriv P s) ≤
      ∫ s in (0 : ℝ)..t, f s + B := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact integral_mono_ae hac.intervalIntegrable_deriv.1 hsum.1 (hder.mono fun _ h => h.2)
  rw [hac.integral_deriv_eq_sub,
    intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  dsimp only [P] at hle
  linarith only [hle]

end PeriodicEuler
end
end
