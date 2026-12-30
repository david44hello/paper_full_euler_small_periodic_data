-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RunInput

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private theorem clip_contraction (c b x y : ℝ) :
    dist (RunInput.clip c b x) (RunInput.clip c b y) ≤ dist x y := by
  have aux (u v : ℝ) :
      RunInput.clip c b u - RunInput.clip c b v ≤ |u - v| := by
    unfold RunInput.clip
    have h₁ := le_max_left (c - b) (min v (c + b))
    have h₂ := le_max_right (c - b) (min v (c + b))
    rw [sub_le_iff_le_add]
    refine max_le (by linarith only [h₁, abs_nonneg (u - v)]) ?_
    rcases le_total v (c + b) with hv | hv
    · rw [min_eq_left hv] at h₂ ⊢
      linarith only [h₂, min_le_left u (c + b), le_abs_self (u - v)]
    · rw [min_eq_right hv] at h₂ ⊢
      linarith only [h₂, min_le_right u (c + b), abs_nonneg (u - v)]
  rw [Real.dist_eq, Real.dist_eq]
  refine abs_le.mpr ⟨?_, aux x y⟩
  have h := aux y x
  rw [abs_sub_comm y x] at h
  linarith

private theorem clip_on_segment (c z : ℝ) {b : ℝ} (hb : 0 ≤ b)
    {x : ℝ} (hx : x ∈ uIcc c (RunInput.clip c b z)) :
    RunInput.clip c b x = x := by
  have hz := RunInput.clip_dist c z hb
  rw [Real.dist_eq, abs_le] at hz
  apply RunInput.clip_eq
  rw [abs_le]
  rcases Set.mem_uIcc.mp hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    constructor <;> linarith

theorem RunInput.localPotential_lip {F : RiemannSolver} {base : State} {b K : ℝ}
    (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hl : ∀ x ∈ closedBall base b, ∀ y ∈ closedBall base b,
      |(F.speed x)⁻¹ - (F.speed y)⁻¹| ≤ K * dist x y)
    (p q S T : ℝ) :
    |(RunInput.localPotential F base b p S - RunInput.localPotential F base b q S) -
      (RunInput.localPotential F base b p T - RunInput.localPotential F base b q T)| ≤
      K * |S-T| * |p-q| := by
  let P := RunInput.clip (pressure base) b
  let E := RunInput.clip (entropy base) b
  let u : ℝ → ℝ → State := fun r x => (velocity base, P x, E r)
  let f : ℝ → ℝ → ℝ := fun r x => (F.speed (u r x))⁻¹
  have hu (r x : ℝ) : u r x ∈ closedBall base b := by
    apply Metric.mem_closedBall.mpr
    change max (dist (velocity base) (velocity base))
      (max (dist (P x) (pressure base)) (dist (E r) (entropy base))) ≤ b
    rw [dist_self]
    exact max_le hb (max_le (RunInput.clip_dist (pressure base) x hb)
      (RunInput.clip_dist (entropy base) r hb))
  have hdiff (r s x y : ℝ) :
      |f r x - f s y| ≤ K * max (dist x y) (dist r s) := by
    refine (hl _ (hu r x) _ (hu s y)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    change max (dist (velocity base) (velocity base))
      (max (dist (P x) (P y)) (dist (E r) (E s))) ≤ max (dist x y) (dist r s)
    rw [dist_self]
    exact max_le (le_trans dist_nonneg (le_max_left _ _))
      (max_le
        ((clip_contraction (pressure base) b x y).trans (le_max_left _ _))
        ((clip_contraction (entropy base) b r s).trans (le_max_right _ _)))
  have hc (r : ℝ) : Continuous (f r) := by
    have h : LipschitzWith ⟨K, hK⟩ (f r) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq (f r x) (f r y)]
      have hxy := hdiff r r x y
      rw [dist_self, max_eq_left dist_nonneg] at hxy
      exact hxy
    exact h.continuous
  have hi (r a d : ℝ) : IntervalIntegrable (f r) volume a d :=
    (hc r).intervalIntegrable a d
  have hpot (z r : ℝ) :
      RunInput.localPotential F base b z r =
        ∫ x in pressure base..P z, f r x := by
    unfold RunInput.localPotential RunInput.potential
    apply intervalIntegral.integral_congr
    intro x hx
    have he : P x = x := clip_on_segment (pressure base) z hb hx
    change (F.speed (velocity base, x, E r))⁻¹ =
      (F.speed (velocity base, P x, E r))⁻¹
    rw [he]
  have hstep (r : ℝ) :
      RunInput.localPotential F base b p r - RunInput.localPotential F base b q r =
        ∫ x in P q..P p, f r x := by
    rw [hpot p r, hpot q r, sub_eq_iff_eq_add, add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi r (pressure base) (P q)) (hi r (P q) (P p))).symm
  have hbound (x : ℝ) : ‖f S x - f T x‖ ≤ K * |S - T| := by
    rw [Real.norm_eq_abs]
    have h := hdiff S T x x
    rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq] at h
    exact h
  have hpq : |P p - P q| ≤ |p - q| := by
    simpa only [Real.dist_eq] using clip_contraction (pressure base) b p q
  rw [hstep S, hstep T,
    ← intervalIntegral.integral_sub (hi S (P q) (P p)) (hi T (P q) (P p)),
    ← Real.norm_eq_abs]
  calc
    ‖∫ x in P q..P p, f S x - f T x‖ ≤ K * |S - T| * |P p - P q| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hbound x)
    _ ≤ K * |S - T| * |p - q| :=
      mul_le_mul_of_nonneg_left hpq (mul_nonneg hK (abs_nonneg _))

end PeriodicEuler
end
end
