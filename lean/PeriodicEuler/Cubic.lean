-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open Finset
namespace PeriodicEuler

variable {ι α : Type*}

/-- Weighted cubic Jensen without a normalization condition. -/
theorem cube_sum (G : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ G, 0 ≤ w i) (hf : ∀ i ∈ G, 0 ≤ f i) :
    (∑ i ∈ G, w i * f i)^3 ≤ (∑ i ∈ G, w i)^2 * (∑ i ∈ G, w i * f i^3) := by
  let m := ∑ i ∈ G, w i
  rcases (show 0 ≤ m from sum_nonneg hw).eq_or_lt with hm | hm
  · have hzero : ∀ i ∈ G, w i = 0 := (sum_eq_zero_iff_of_nonneg hw).mp hm.symm
    have : ∀ g : ι → ℝ, (∑ i ∈ G, w i * g i) = 0 := fun g =>
      sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    rw [this f, this (fun i => f i^3), mul_zero]
    norm_num
  have h := Real.pow_arith_mean_le_arith_mean_pow G (fun i => w i / m) f
    (fun i hi => div_nonneg (hw i hi) hm.le)
    (by rw [← sum_div]; exact div_self hm.ne') hf 3
  simp only [div_mul_eq_mul_div, ← sum_div, div_pow] at h
  rw [div_le_div_iff₀ (by positivity) hm] at h
  apply le_of_mul_le_mul_right _ hm
  change _ ≤ m ^ 2 * _ * m
  linarith only [h]

/-- The cubic estimate in Lemma 4.3 for a common set of source weights. -/
theorem cube_family (G : Finset ι) (J : Finset α) (w : ι → ℝ) (y : ι → α → ℝ)
    (hw : ∀ i ∈ G, 0 ≤ w i) (hy : ∀ i ∈ G, ∀ j ∈ J, 0 ≤ y i j) :
    (∑ j ∈ J, (∑ i ∈ G, w i * y i j)^3) ≤
      (∑ i ∈ G, w i)^2 * ∑ i ∈ G, w i * ∑ j ∈ J, (y i j)^3 := by
  refine (sum_le_sum (s := J) (fun j hj =>
    cube_sum G w (fun i => y i j) hw (fun i hi => hy i hi j hj))).trans_eq ?_
  rw [← mul_sum, sum_comm (s := J)]
  simp only [mul_sum]

/-- Bound the sum of the cubes of the sources after the contact and
interaction contributions have been split into disjoint shares. -/
theorem source_cubes (G : Finset ι) (J : Finset α) (w : ι → ℝ) (y : ι → α → ℝ)
    (S : α → ℝ) {C k W : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hW : 0 ≤ W)
    (hw : ∀ i ∈ G, 0 ≤ w i) (hy : ∀ i ∈ G, ∀ j ∈ J, 0 ≤ y i j)
    (hS : ∀ j ∈ J, 0 ≤ S j)
    (hbound : ∀ j ∈ J, S j ≤ C * ∑ i ∈ G, w i * y i j)
    (mass : (∑ i ∈ G, w i) ≤ C * k)
    (each : ∀ i ∈ G, (∑ j ∈ J, (y i j)^3) ≤ 2 * W) :
    (∑ j ∈ J, (S j)^3) ≤ 2 * C^6 * k^3 * W := by
  have htotal := sum_nonneg hw
  have hagg : (∑ i ∈ G, w i * ∑ j ∈ J, (y i j)^3) ≤ C * k * (2 * W) := by
    refine (sum_le_sum (s := G) (fun i hi =>
      mul_le_mul_of_nonneg_left (each i hi) (hw i hi))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right mass (by positivity)
  calc
    _ ≤ ∑ j ∈ J, (C * ∑ i ∈ G, w i * y i j)^3 :=
      sum_le_sum fun j hj => pow_le_pow_left₀ (hS j hj) (hbound j hj) 3
    _ = C^3 * ∑ j ∈ J, (∑ i ∈ G, w i * y i j)^3 := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_pow _ _ _
    _ ≤ C^3 * ((C*k)^2 * (C*k*(2*W))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (cube_family G J w y hw hy).trans
      exact (mul_le_mul_of_nonneg_left hagg (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htotal mass 2) (by positivity))
    _ = _ := by ring

end PeriodicEuler
end
end
