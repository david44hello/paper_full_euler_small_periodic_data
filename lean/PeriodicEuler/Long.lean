-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Mean
public import PeriodicEuler.Tail
public import PeriodicEuler.Jump

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

/-- A and K denote upper envelopes on the remaining half-line. The last
two hypotheses specify the variation comparisons before absorption. -/
structure TailEstimates (U : Flow) (S : ℝ → ℝ) (A K : ℝ → ℝ) (C D η₀ κ₀ : ℝ) : Prop where
  soundNonneg : ∀ t ≥ 0, 0 ≤ A t
  contactNonneg : ∀ t ≥ 0, 0 ≤ K t
  soundMono : AntitoneOn A (Ici 0)
  contactMono : AntitoneOn K (Ici 0)
  smallK : 4 * C * K 0 ≤ 1
  smallA : 4 * C * A 0 ≤ 1
  smallRadius : A 0 ≤ tailRadius D (4 * C) η₀ κ₀
  sound : TailSoundBound A K D η₀ κ₀
  contact : ∀ t ≥ 0, K t ≤ variation S + C * (A t + K t)^2
  variationBounds : ∀ t ≥ 0, ∀ᵐ r : ℝ, t ≤ r →
    RatesAt U S (C * A t) (C * (A t + K t)^2) r

def rateFactor (C D η₀ : ℝ) := tailLambda D (4 * C) η₀ + 2 * tailL D (4 * C)

def longConstant (C D η₀ : ℝ) :=
  C * rateFactor C D η₀ + 4 * C * (1 + rateFactor C D η₀)^2

variable {G : Gas} {u : Profile} {U : Flow} {S : ℝ → ℝ} {A K : ℝ → ℝ}
  {C D η₀ κ₀ : ℝ}

theorem longConstant_pos (hC : 0 < C) (hD : 0 < D) (hη : 0 < η₀) :
    0 < longConstant C D η₀ := by
  have h₁ := tailLambda_pos hD (show 0 ≤ 4*C from by positivity) hη
  have h₂ := tailL_pos hD (show 0 ≤ 4*C from by positivity)
  unfold longConstant rateFactor
  positivity

theorem TailEstimates.rates (h : TailEstimates U S A K C D η₀ κ₀)
    (hC : 0 < C) (hD : 0 < D) (hη : 0 < η₀)
    (hu : ∀ t ≥ 0, PeriodBV (U t)) (hr : RightL1 U) (hs : PeriodBV S)
    (t : ℝ) (ht : 0 < t) :
    RatesAt U S (longConstant C D η₀ * (variation S + 1/t))
      (longConstant C D η₀ * (variation S + 1/t)^2) t := by
  let P := rateFactor C D η₀
  let k := variation S
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hΛ := tailLambda_pos hD (show 0 ≤ 4*C from by positivity) hη
  have hL := tailL_pos hD (show 0 ≤ 4*C from by positivity)
  have hP : 0 < P := by unfold P rateFactor; positivity
  have hA : A t ≤ P * (k + 1/t) := by
    apply (tail_decay hC.le hD hη hk h.soundMono h.contactMono h.contactNonneg
      h.smallK h.smallRadius h.contact h.sound ht).trans
    unfold P rateFactor
    rw [div_eq_mul_one_div]
    linarith only [mul_nonneg hΛ.le (show 0 ≤ 1/t by positivity), mul_nonneg hL.le hk]
  have hK := tail_contact_le hC.le (h.contactNonneg _ ht.le)
    ((mul_le_mul_of_nonneg_left (h.contactMono (Set.mem_Ici.mpr le_rfl) ht.le ht.le)
      (by positivity : 0 ≤ 4*C)).trans h.smallK) (h.contact t ht.le)
  have hsm := (mul_le_mul_of_nonneg_left (h.soundMono (Set.mem_Ici.mpr le_rfl) ht.le ht.le)
      (by positivity : 0 ≤ 4*C)).trans h.smallA
  have hA0 := h.soundNonneg t ht.le
  have hE := tail_entropy_le hA0 (h.contactNonneg _ ht.le) hC.le hsm hK
    (le_refl (C * (A t + K t)^2))
  apply (rates_of_ae hu hs hr ht.le (h.variationBounds t ht.le)).weaken
  · calc
      C * A t ≤ C * P * (k + 1/t) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity : 0 ≤ k + 1/t)
  · refine hE.trans ?_
    have hsum : k + A t ≤ (1 + P) * (k + 1/t) := by linarith [one_div_pos.mpr ht]
    calc
      _ ≤ 4 * C * ((1 + P) * (k + 1/t))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hk hA0) hsum 2) (by positivity)
      _ = 4 * C * (1 + P)^2 * (k + 1/t)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ C * P)) (sq_nonneg _)

/-- Theorem 5.5, conditional on the cluster, short-step, geometric
and tail estimates. The constant is independent of the trajectory. -/
theorem long_of_estimates {W : ℝ → Waves} {β : ℝ} {B k m budget θ L : ℝ} {V : Set State}
    (hC : 0 < C) (hD : 0 < D) (hη : 0 < η₀)
    (hu : EntropySolution G u U) (hr : RightL1 U) (hc : ChartBounds G V L)
    (hV : ∀ t ≥ 0, ∀ x, U t x ∈ V)
    (cluster : ClusterControl (Ici 0) (clusterSize W β) (Budget.periodEntropy U) B k m budget)
    (hθ : 0 < θ)
    (step : ∀ᵐ s : ℝ, 0 ≤ s → ∀ t ∈ Icc s (s + θ),
      VarLe (field U entropy t - field U entropy s) (C * clusterSize W β s))
    (charge : VelocityCharge U W)
    (tail : ∀ S : ℝ → ℝ, EntropyLimit U S → ∃ A K, TailEstimates U S A K C D η₀ κ₀) :
    LongTime U (longConstant C D η₀) := by
  have hbv (t : ℝ) (ht : 0 ≤ t) := (hu.2 t ht).1
  obtain ⟨S,hS⟩ := cluster.entropyLimit hθ hC.le hbv step
  obtain ⟨A,K,he⟩ := tail S hS
  have rates := he.rates hC hD hη hbv hr hS.1
  refine ⟨S,hS,cluster_shock_decay cluster hbv hr charge, rates, fun hk => ?_⟩
  refine constant_of_rates (C := longConstant C D η₀) hc hu hV hS.1 hk ?_
  intro t ht
  simpa only [show variation S = 0 from hk, zero_add] using rates t ht

end PeriodicEuler
end
end
