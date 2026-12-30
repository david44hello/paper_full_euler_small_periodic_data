-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section

noncomputable section

namespace PeriodicEuler

set_option autoImplicit false

/-- The finite tridiagonal estimate with three exceptional indices. -/
theorem tridiagonal (a e : ℕ → ℝ) (m k : ℝ) (N : ℕ)
    (ha : ∀ i, 0 ≤ a i) (he : ∀ i, 0 ≤ e i)
    (_hm : 0 ≤ m) (hk : 0 ≤ k) (hk6 : 6 * k ≤ 1)
    (hN : 3 ≤ N)
    (ha0 : a 0 ≤ m) (haNm : a (N - 1) ≤ m) (haN : a N ≤ m)
    (hstep : ∀ i : ℕ, 1 ≤ i → i ≤ N - 2 →
      a i ≤ e i + k * (a (i - 1) + a i + a (i + 1))) :
    (∑ i ∈ Finset.range (N + 1), a i) ≤
      2 * (∑ i ∈ Finset.range (N + 1), e i) + 6 * m := by
  have hshift (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
      (j : ℕ) (hj : j ≤ 2) :
      (∑ i ∈ Finset.range (N - 2), f (i + j)) ≤
        ∑ i ∈ Finset.range (N + 1), f i := by
    calc
      _ ≤ (∑ i ∈ Finset.range j, f i) +
          (∑ i ∈ Finset.range (N - 2), f (i + j)) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hf i)
      _ = ∑ i ∈ Finset.range (j + (N - 2)), f i := by
        simpa only [Nat.add_comm] using
          (Finset.sum_range_add f j (N - 2)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun i _ _ => hf i)
  have hsum :
      (∑ i ∈ Finset.range (N - 2), a (i + 1)) ≤
        ∑ i ∈ Finset.range (N - 2),
          (e (i + 1) + k * (a i + a (i + 1) + a (i + 2))) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := hstep (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htriple := add_le_add
    (add_le_add (hshift a ha 0 (by omega)) (hshift a ha 1 (by omega)))
    (hshift a ha 2 (by omega))
  have hbound := hsum.trans
    (add_le_add (hshift e he 1 (by omega))
      (mul_le_mul_of_nonneg_left htriple hk))
  have hfirst := Finset.sum_range_succ' a (N - 2)
  have hlast := Finset.sum_range_succ a (N - 1)
  rw [show N - 2 + 1 = N - 1 by omega] at hfirst
  rw [show N - 1 + 1 = N by omega] at hlast
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range (N + 1), a i :=
    Finset.sum_nonneg fun i _ => ha i
  linarith only [ha0, haNm, haN, hfirst, hlast,
    Finset.sum_range_succ a N, hbound,
    mul_le_mul_of_nonneg_right hk6 hnonneg]

/-- Uniform boundedness and summable forcing give summability and the
same quantitative estimate on the infinite time interval. -/
theorem tridiagonal_infinite (a e : ℕ → ℝ) (m k : ℝ)
    (ha : ∀ i, 0 ≤ a i) (he : ∀ i, 0 ≤ e i)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hk6 : 6 * k ≤ 1)
    (ham : ∀ i, a i ≤ m) (hse : Summable e)
    (hstep : ∀ i : ℕ, 1 ≤ i →
      a i ≤ e i + k * (a (i - 1) + a i + a (i + 1))) :
    Summable a ∧ (∑' i, a i) ≤ 2 * (∑' i, e i) + 6 * m := by
  have hpartial : ∀ n : ℕ, (∑ i ∈ Finset.range n, a i) ≤
      2 * (∑' i, e i) + 6 * m := by
    intro n
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 3 + 1), a i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) (fun i _ _ => ha i)
      _ ≤ 2 * (∑ i ∈ Finset.range (n + 3 + 1), e i) + 6 * m :=
        tridiagonal a e m k (n + 3) ha he hm hk hk6 (by omega)
          (ham 0) (ham _) (ham _) (fun i hi _ => hstep i hi)
      _ ≤ _ := by
        have h := hse.sum_le_tsum (Finset.range (n + 3 + 1))
          (fun i _ => he i)
        linarith only [h]
  have hsa : Summable a := summable_of_sum_range_le ha hpartial
  exact ⟨hsa, le_of_tendsto hsa.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall hpartial)⟩

end PeriodicEuler

end

end
