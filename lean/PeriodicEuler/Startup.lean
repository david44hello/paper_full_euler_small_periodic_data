-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Bootstrap

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace PeriodicEuler

/-- After division by δ, the improvement and restart inequalities have
strict slack at zero. Continuity gives a common neighborhood for all bounds. -/
private theorem bootstrapSize_near_zero {L C r η Γ : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hη : 0 < η) (hΓ : 0 < Γ)
    (hstart : L ≤ Γ / 2) (hA : L + C / η * (2 * L) + C * η * Γ < Γ / 2) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → BootstrapSize δ L C r η Γ := by
  have near (f : ℝ → ℝ) (b : ℝ) (hf : Continuous f) (h : f 0 < b) :
      ∀ᶠ δ in 𝓝 (0 : ℝ), f δ < b :=
    hf.continuousAt.tendsto.eventually_lt_const h
  filter_upwards [
    near (fun δ => Γ * δ + 2 * L * δ) r (by fun_prop) (by simpa using hr),
    near (fun δ => 2 * L * δ + (Γ * δ)^2) (r * η)
      (by fun_prop) (by simpa using mul_pos hr hη),
    near (fun δ => L + C / η * (2 * L + Γ^2 * δ) + C * η * Γ) (Γ / 2)
      (by fun_prop) (by simpa using hA),
    near (fun δ => L + C * (δ + Γ^3 * δ^2)) (3 * L / 2)
      (by fun_prop) (by simp; linarith only [hL]),
    near (fun δ => Γ / 2 + C * (3 * L * δ / 2 + (Γ * δ / 2)^2) * (Γ / 2)) Γ
      (by fun_prop) (by simp; linarith only [hΓ]),
    near (fun δ => 3 * L / 2 + C * (Γ / 2)^3 * δ^2) (2 * L)
      (by fun_prop) (by simp; linarith only [hL])
  ] with δ htotal hscale ha hk hs hc
  intro hδ
  refine ⟨htotal.le, hscale.le, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right hstart hδ.le]
  · linarith only [mul_lt_mul_of_pos_right ha hδ]
  · linarith only [mul_lt_mul_of_pos_right hk hδ]
  · linarith only [mul_lt_mul_of_pos_right hs hδ]
  · linarith only [mul_lt_mul_of_pos_right hc hδ]
  · linarith only [mul_pos hΓ hδ]
  · linarith only [mul_pos hL hδ]

/-- Theorem 5.4. Fix η and Γ before choosing the data threshold d. -/
theorem exists_bootstrap_size {L C η₀ r : ℝ}
    (hL : 0 < L) (hC : 0 < C) (hη₀ : 0 < η₀) (hr : 0 < r) :
    ∃ η Γ d : ℝ, 0 < η ∧ η ≤ η₀ ∧ 0 < Γ ∧ 0 < d ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → BootstrapSize δ L C r η Γ := by
  let η := min η₀ (1 / 8 / C)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hCη : C * η ≤ 1 / 8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  let Γ := 8 * L * (1 + 2 * C / η)
  have hΓ : 0 < Γ := by unfold Γ; positivity
  have hlinear : L + C / η * (2 * L) = Γ / 8 := by unfold Γ; ring
  have hstart : L ≤ Γ / 2 := by
    linarith only [hlinear, hΓ, show 0 < C / η * (2 * L) by positivity]
  have hA : L + C / η * (2 * L) + C * η * Γ < Γ / 2 := by
    linarith only [hlinear, hΓ, mul_le_mul_of_nonneg_right hCη hΓ.le]
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (bootstrapSize_near_zero hL hr hη hΓ hstart hA)
  refine ⟨η, Γ, ε / 2, hη, min_le_left _ _, hΓ, half_pos hε, ?_⟩
  intro δ hδ hd
  refine hsmall ?_ hδ
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
  exact hd.trans_lt (half_lt_self hε)

/-- Local estimates valid up to any positive threshold suffice for Theorem 5.4. -/
theorem global_from_local_estimates {G : Gas} {base : State} (hG : G.Regular base)
    {L C η₀ r d₀ : ℝ} (hL : 0 < L) (hC : 0 < C) (hη₀ : 0 < η₀) (hr : 0 < r)
    (hd₀ : 0 < d₀)
    (localEstimates : ∀ δ : ℝ, 0 < δ → δ ≤ d₀ → ∀ u : Profile, Small base u δ →
      ∃ U A K, Estimates G u U A K δ L C η₀ r) :
    GlobalClaim G base := by
  obtain ⟨η, Γ, d, hη, he, hΓ, hd, sizes⟩ := exists_bootstrap_size hL hC hη₀ hr
  exact global_from_local hG (lt_min hd hd₀) hL hC hΓ hη he
    (fun δ hδ h => sizes δ hδ (le_min_iff.mp h).1)
    (fun δ hδ h => localEstimates δ hδ (le_min_iff.mp h).2)

end PeriodicEuler
end
end
