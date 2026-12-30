-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Envelopes

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

/-- Uniform coefficient of the entropy increment. The lower bound one
also lets the same coefficient multiply the inverse-time term. -/
def entropyCeiling (p : Parameters) (Γ : ℝ) : ℝ :=
  max 1 (accumulated p.θ p.H p.factor (p.D * Γ^2) p.D)

/-- The consequence following Theorem 5.5. Control on finite initial
segments bounds the variation of the limiting entropy. For constant
initial entropy this bounds both sound components and their sum. -/
theorem entropy_ceiling {G : Gas} {U : Flow} {W : ℝ → Waves} {K S : ℝ → ℝ}
    {p : Parameters} {δ Γ L C : ℝ}
    (hsmall : Γ * δ ≤ 1)
    (run : ∀ T ≥ 0, Controlled G U (soundMass W) K (Γ * δ) (2 * L * δ) T)
    (seg : SegmentFamily G U W K p δ (Γ * δ) (2 * L * δ))
    (hS : EntropyLimit U S) (hC : 0 ≤ C)
    (rates : ∀ t > 0, RatesAt U S (C * (variation S + 1/t))
      (C * (variation S + 1/t)^2) t) :
    variation S ≤ variation (field U entropy 0) + entropyCeiling p Γ * δ^2 ∧
    (variation (field U entropy 0) = 0 → ∀ t > 0,
      VarLe (field U velocity t) (C * entropyCeiling p Γ * (δ^2 + 1/t)) ∧
      VarLe (field U pressure t) (C * entropyCeiling p Γ * (δ^2 + 1/t)) ∧
      variation (field U velocity t) + variation (field U pressure t) ≤
        2 * (C * entropyCeiling p Γ) * (δ^2 + 1/t)) := by
  have hbv (t : ℝ) (ht : 0 ≤ t) : PeriodBV (U t) :=
    ((run t ht).valid t (right_mem_Icc.mpr ht)).1
  have ha : 0 ≤ Γ * δ := (soundMass_nonneg W 0).trans (run 0 le_rfl).start.1
  have hacc : accumulated p.θ p.H p.factor (p.D * (Γ * δ)^3) (p.D * δ^2) ≤
      entropyCeiling p Γ * δ^2 := by
    have hcube : (Γ * δ)^3 ≤ Γ^2 * δ^2 := by
      rw [pow_succ, ← mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hsmall
    have hD := zero_le_one.trans p.hD
    have hH := p.hH
    have hm := mul_le_mul_of_nonneg_left hcube
      (show 0 ≤ (p.H + (⌈1 / p.θ⌉₊ : ℝ) * p.H * 6) * p.D by positivity)
    unfold entropyCeiling
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg δ))
    unfold accumulated
    linarith only [hm]
  have hdiff : VarLe (field U entropy 0 - S) (entropyCeiling p Γ * δ^2) := by
    apply limit_difference hbv hS le_rfl
    intro t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨d⟩ := seg _ hT
    have h := run _ hT.le
    apply VarLe.weaken _ hacc
    refine variation_on_interval (S := field U entropy) (d.control ha hT.le h) p.hθ p.hH
      (fun s hs => (hbv s hs.1).entropy_profile) ?_ ?_ t ⟨ht, by linarith⟩
    · intro r hr hrT
      exact (d.shortStep 0 (left_mem_Icc.mpr hT.le) h.start.1 h.start.2 r
        (by simpa using hr) hrT).weaken (mul_le_mul_of_nonneg_left (cluster_cap p h.start.1) p.hH)
    · filter_upwards [h.bounds] with s hs
      exact fun hm => d.shortStep s hm (hs hm).1 (hs hm).2
  have hlim : variation S ≤ variation (field U entropy 0) + entropyCeiling p Γ * δ^2 := by
    have h0 : PeriodBV (field U entropy 0) := (hbv 0 le_rfl).entropy_profile
    have hv := variation_step h0 hS.1 (periodBV_const (0 : ℝ)) hdiff
    change dist (variation (field U entropy 0 - 0)) (variation (S - 0)) ≤ _ at hv
    rw [sub_zero, sub_zero, Real.dist_eq, abs_le] at hv
    linarith only [hv.1]
  refine ⟨hlim, ?_⟩
  intro h0 t ht
  rw [h0, zero_add] at hlim
  have hone : 1 ≤ entropyCeiling p Γ := le_max_left _ _
  have hrate : C * (variation S + 1/t) ≤ C * entropyCeiling p Γ * (δ^2 + 1/t) := by
    rw [mul_assoc, mul_add (entropyCeiling p Γ)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add hlim (le_mul_of_one_le_left (by positivity) hone)) hC
  have hu := (rates t ht).1.weaken hrate
  have hp := (rates t ht).2.1.weaken hrate
  refine ⟨hu, hp, ?_⟩
  rw [mul_assoc 2, two_mul]
  exact add_le_add hu.real hp.real

end PeriodicEuler
end
end
