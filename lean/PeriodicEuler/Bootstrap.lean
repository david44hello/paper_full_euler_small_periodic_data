-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

/-- Output of the initial wave decomposition, Lemma 5.2, Propositions 5.1
and 5.3(i), and the wave-to-variation and lower semicontinuity estimates.
These are premises of the continuation argument. -/
structure Estimates (G : Gas) (u : Profile) (U : Flow) (A K : ℝ → ℝ)
    (δ L C η₀ r : ℝ) : Prop where
  data : U 0 = u
  init : WaveBounds A K (L * δ) (L * δ) 0
  localStep : ∀ b l : ℝ, 0 < b → 0 ≤ l → b + l ≤ r → Restart G U A K b l C
  contacts : ∀ a k T : ℝ, 0 < a → 0 ≤ k → a + k ≤ r → 0 < T →
    Controlled G U A K a k T →
    ∀ᵐ s : ℝ, s ∈ Icc 0 T → K s ≤ K 0 + C * (δ^2 + a^3)
  sound : ∀ a k T η : ℝ, 0 < a → 0 ≤ k → a + k ≤ r → 0 < T →
    0 < η → η ≤ η₀ → k + a^2 ≤ r * η → Controlled G U A K a k T →
    ∀ᵐ s : ℝ, s ∈ Icc 0 T → A s ≤ A 0 + C / η * (k + a^2) + C * η * a
  size : ∀ a k t : ℝ, 0 < a → 0 ≤ k → a + k ≤ r → 0 ≤ t → RegularTime G U t →
    WaveBounds A K a k t → VarLe (U t) (C * (a + k))
  lower : (∀ t ≥ 0, PeriodBV (U t)) → LowerVariation U

structure BootstrapSize (δ L C r η Γ : ℝ) : Prop where
  total : Γ * δ + 2 * L * δ ≤ r
  scale : 2 * L * δ + (Γ * δ)^2 ≤ r * η
  start : L * δ ≤ Γ * δ / 2
  improveA : L * δ + C / η * (2 * L * δ + (Γ * δ)^2) + C * η * (Γ * δ) ≤ Γ * δ / 2
  improveK : L * δ + C * (δ^2 + (Γ * δ)^3) ≤ 3 * L * δ / 2
  restart : Margins (Γ * δ) (2 * L * δ) (Γ * δ / 2) (3 * L * δ / 2) C

theorem Estimates.global {G : Gas} {u : Profile} {U : Flow} {A K : ℝ → ℝ}
    {δ L C η₀ r η Γ : ℝ} (est : Estimates G u U A K δ L C η₀ r)
    (hd : 0 < δ) (hL : 0 < L) (hΓ : 0 < Γ) (hη : 0 < η) (he : η ≤ η₀)
    (h : BootstrapSize δ L C r η Γ) :
    GlobalBound G u U (C * (Γ + 2 * L) * δ) := by
  have hb : 0 < Γ * δ / 2 := by positivity
  have hl : 0 ≤ 3 * L * δ / 2 := by positivity
  have hstep := est.localStep _ _ hb hl
    ((add_le_add h.restart.sound_le h.restart.contact_le).trans h.total)
  rw [show C * (Γ + 2 * L) * δ = C * (Γ * δ + 2 * L * δ) by ring]
  refine global_of_estimates est.data h.restart
    ⟨est.init.1.trans h.start, est.init.2.trans (by linarith [mul_pos hL hd])⟩
    hstep ?_ (est.size _ _ · (by positivity) (by positivity) h.total) est.lower
  intro T hT hrun
  have hs := est.sound _ _ _ _ (by positivity) (by positivity) h.total hT hη he h.scale hrun
  have hk := est.contacts _ _ _ (by positivity) (by positivity) h.total hT hrun
  filter_upwards [hs,hk] with t ht ht'
  intro hmem
  exact ⟨(ht hmem).trans ((add_le_add_left (add_le_add_left est.init.1 _) _).trans h.improveA),
    (ht' hmem).trans ((add_le_add_left est.init.2 _).trans h.improveK)⟩

/-- Uniformity in the size of the initial data. -/
theorem global_from_local {G : Gas} {base : State} (hG : G.Regular base)
    {L C r η₀ d η Γ : ℝ} (hd : 0 < d) (hL : 0 < L) (hC : 0 < C)
    (hΓ : 0 < Γ) (hη : 0 < η) (he : η ≤ η₀)
    (sizes : ∀ δ : ℝ, 0 < δ → δ ≤ d → BootstrapSize δ L C r η Γ)
    (localEstimates : ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ u : Profile, Small base u δ →
      ∃ U A K, Estimates G u U A K δ L C η₀ r) :
    GlobalClaim G base := by
  refine ⟨d, C * (Γ + 2 * L), hd, by positivity, ?_⟩
  intro δ hd' u hu
  rcases (hu.2.2.1).eq_or_lt with hδ | hδ
  · subst δ
    have hu' : u = fun _ => base := funext fun x => dist_le_zero.mp (hu.2.1 x)
    rw [hu', mul_zero]
    exact ⟨_,constant_solution hG.at_base⟩
  · obtain ⟨U, A, K, h⟩ := localEstimates δ hδ hd' u hu
    exact ⟨U, h.global hδ hL hΓ hη he (sizes _ hδ hd')⟩

end PeriodicEuler
end
end
