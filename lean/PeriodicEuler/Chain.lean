-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

variable {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}
  {θ C m T : ℝ} {a : ℕ → ℝ}

/-- Advance the open right endpoint of the estimate by one unit. Each of
the N subdivisions uses a good start strictly inside the same unit interval.
The endpoint stays open so a mesh width equal to θ also works. -/
private theorem chain_unit {n N : ℕ} {z : E} {B : ℝ}
    (hN : 0 < (N : ℝ)) (hmesh : 1 / (N : ℝ) ≤ θ)
    (hcost : 0 ≤ C * a n)
    (step : ∀ᵐ s : ℝ, 0 ≤ s → ∀ u ∈ Icc s (s + θ), u ≤ T →
      dist (f u) (f s) ≤ C * a ⌊s⌋₊)
    (start : ∀ u ∈ Ico (n : ℝ) (n + θ), u ≤ T → dist (f u) z ≤ B) :
    ∀ u ∈ Ico (n : ℝ) (n + 1 + θ), u ≤ T →
      dist (f u) z ≤ B + N * (C * a n) := by
  let d := 1 / (N : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hNd : (N : ℝ) * d = 1 := by unfold d; field_simp
  have advance (k : ℕ) (hk : k ≤ N) :
      ∀ u ∈ Ico (n : ℝ) (n + k * d + θ), u ≤ T →
        dist (f u) z ≤ B + k * (C * a n) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have hk' : ((k : ℝ) + 1) * d ≤ 1 := by
        conv_rhs => rw [← hNd]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd.le
      have hprev := ih (Nat.le_of_succ_le hk)
      rw [Nat.cast_succ]
      rintro u ⟨hnu, hu⟩ huT
      by_cases h : u < n + k * d + θ
      · exact (hprev u ⟨hnu, h⟩ huT).trans (by linarith only [hcost])
      have hcut : (n : ℝ) + ((k : ℝ) + 1) * d ≤ n + k * d + θ := by
        linarith only [show d ≤ θ from hmesh]
      obtain ⟨s, ⟨hs, hs'⟩, good⟩ := exists_good_time
        (show max (n : ℝ) (u - θ) < n + ((k : ℝ) + 1) * d from
          max_lt (lt_add_of_pos_right _ (by positivity)) (by linarith only [hu])) step
      obtain ⟨hns, hus⟩ := max_lt_iff.mp hs
      have hs0 := (Nat.cast_nonneg n).trans hns.le
      have hsu := (hs'.le.trans hcut).trans (not_lt.mp h)
      have hfloor : ⌊s⌋₊ = n :=
        (Nat.floor_eq_iff hs0).mpr ⟨hns.le, by linarith only [hs', hk']⟩
      have hlocal := good hs0 u ⟨hsu, by linarith only [hus]⟩ huT
      rw [hfloor] at hlocal
      have hsB := hprev s ⟨hns.le, hs'.trans_le hcut⟩ (hsu.trans huT)
      exact (dist_triangle (f u) (f s) z).trans (by linarith only [hsB, hlocal])
  simpa only [hNd] using advance N le_rfl

/-- Finite form of the unit summation in Proposition 5.1. Given a bound
on the first θ-window at n, pay at most ⌈1 / θ⌉₊ times each unit cost.
The step estimate and the initial bound need only hold up to T. -/
theorem unit_averaging_fin {n : ℕ} {z : E} {B : ℝ}
    (hθ : 0 < θ) (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i)
    (step : ∀ᵐ s : ℝ, 0 ≤ s → ∀ u ∈ Icc s (s + θ), u ≤ T →
      dist (f u) (f s) ≤ C * a ⌊s⌋₊)
    (start : ∀ u ∈ Ico (n : ℝ) (n + θ), u ≤ T → dist (f u) z ≤ B)
    (l : ℕ) :
    ∀ t ∈ Ico (n : ℝ) (↑(l + n) + θ), t ≤ T →
      dist (f t) z ≤ B + (⌈1 / θ⌉₊ : ℝ) * C * ∑ i ∈ Finset.range l, a (i + n) := by
  have hN : 0 < (⌈1 / θ⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hmesh := (one_div_le hN hθ).mpr (Nat.le_ceil (1 / θ))
  induction l with
  | zero => simpa using start
  | succ l ih =>
    have next := chain_unit hN hmesh (mul_nonneg hC (ha (l + n))) step
      (z := z) (B := B + (⌈1 / θ⌉₊ : ℝ) * C * ∑ i ∈ Finset.range l, a (i + n))
      (fun u hu huT => ih u ⟨le_trans (by exact_mod_cast Nat.le_add_left n l) hu.1, hu.2⟩ huT)
    rw [Nat.succ_add, Nat.cast_succ, Finset.sum_range_succ, mul_add, ← add_assoc]
    rintro t ⟨hnt, ht⟩ htT
    rcases lt_or_ge t (↑(l + n) : ℝ) with h | h
    · exact (ih t ⟨hnt, by linarith⟩ htT).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hN.le hC) (ha _)))
    · simpa only [mul_assoc] using next t ⟨h, ht⟩ htT

/-- Start the summation at any integer, with any fixed reference point. -/
theorem unit_averaging_from {n : ℕ} {z : E} {B : ℝ}
    (hθ : 0 < θ) (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    (step : ∀ᵐ s : ℝ, 0 ≤ s → ∀ u ∈ Icc s (s + θ),
      dist (f u) (f s) ≤ C * a ⌊s⌋₊)
    (start : ∀ u ∈ Ico (n : ℝ) (n + θ), dist (f u) z ≤ B)
    (t : ℝ) (ht : (n : ℝ) ≤ t) :
    dist (f t) z ≤ B + (⌈1 / θ⌉₊ : ℝ) * C * ∑' i, a (i + n) := by
  obtain ⟨l, hl⟩ := exists_nat_gt t
  have hlt : t < (↑(l + n) : ℝ) + θ := by
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfin := unit_averaging_fin (n := n) (z := z) (B := B) (T := t) hθ hC ha
    (step.mono fun _ hs hs0 u hu _ => hs hs0 u hu) (fun u hu _ => start u hu)
    l t ⟨ht, hlt⟩ le_rfl
  have hs := (summable_nat_add_iff n).mpr hsum
  exact hfin.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Finset.range l) (fun i _ => ha _)) (by positivity)) _)

/-- Proposition 5.1, the unit summation of Lemma 4.8. Only the first
window is charged to the initial cluster cap. No continuity of f is needed. -/
theorem unit_averaging (hθ : 0 < θ) (hC : 0 ≤ C) (_hm : 0 ≤ m)
    (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    (step : ∀ᵐ s : ℝ, 0 ≤ s → ∀ u ∈ Icc s (s + θ),
      dist (f u) (f s) ≤ C * a ⌊s⌋₊)
    (start : ∀ u ∈ Icc (0 : ℝ) θ, dist (f u) (f 0) ≤ C * m)
    (t : ℝ) (ht : 0 ≤ t) :
    dist (f t) (f 0) ≤ C * m + (⌈1 / θ⌉₊ : ℝ) * C * ∑' n, a n := by
  have h0 : ∀ u ∈ Ico ((0 : ℕ) : ℝ) (↑(0 : ℕ) + θ), dist (f u) (f 0) ≤ C * m := by
    simp only [Nat.cast_zero, zero_add]
    exact fun u hu => start u (Ico_subset_Icc_self hu)
  simpa using unit_averaging_from hθ hC ha hsum step h0 t (by simpa using ht)

/-- The diameter after n + 1 is bounded by the series tail starting at n.
A good time just before n + 1 controls both points in the first window,
so neither endpoint needs to be a good time. -/
theorem unit_averaging_tail (hθ : 0 < θ) (hC : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    (step : ∀ᵐ s : ℝ, 0 ≤ s → ∀ u ∈ Icc s (s + θ),
      dist (f u) (f s) ≤ C * a ⌊s⌋₊)
    (n : ℕ) {x y : ℝ} (hx : (n : ℝ) + 1 ≤ x) (hy : (n : ℝ) + 1 ≤ y) :
    dist (f x) (f y) ≤ 2 * (⌈1 / θ⌉₊ : ℝ) * C * ∑' i, a (i + n) := by
  let K := (⌈1 / θ⌉₊ : ℝ) * C
  let R := ∑' i, a (i + (n + 1))
  let I := Ico (↑(n + 1) : ℝ) (↑(n + 1) + θ)
  have pair (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) :
      dist (f u) (f v) ≤ 2 * C * a n := by
    simp only [I, mem_Ico, Nat.cast_succ] at hu hv
    obtain ⟨s, ⟨hs, hs'⟩, good⟩ := exists_good_time
      (show max (n : ℝ) (max (u - θ) (v - θ)) < n + 1 from
        max_lt (by linarith) (max_lt (by linarith) (by linarith))) step
    rw [max_lt_iff, max_lt_iff] at hs
    have hs0 := (Nat.cast_nonneg n).trans hs.1.le
    specialize good hs0
    rw [(Nat.floor_eq_iff hs0).mpr ⟨hs.1.le, hs'⟩] at good
    have hu' := good u ⟨hs'.le.trans hu.1, by linarith⟩
    have hv' := good v ⟨hs'.le.trans hv.1, by linarith⟩
    exact (dist_triangle_right (f u) (f v) (f s)).trans (by linarith)
  have first (u : ℝ) (hu : u ∈ I) : dist (f u) (f y) ≤ 2 * C * a n + K * R := by
    rw [dist_comm]
    exact unit_averaging_from (n := n + 1) hθ hC ha hsum step
      (fun v hv => pair v hv u hu) y (by simpa using hy)
  have both := unit_averaging_from (n := n + 1) hθ hC ha hsum step first x (by simpa using hx)
  have hsplit : (∑' i, a (i + n)) = a n + R := by
    rw [((summable_nat_add_iff n).mpr hsum).tsum_eq_zero_add]
    simp only [R, zero_add, Nat.add_assoc, Nat.add_comm 1 n]
  have hK : C ≤ K := le_mul_of_one_le_left hC (by
    exact_mod_cast (Nat.one_le_ceil_iff.mpr (show 0 < 1 / θ by positivity)))
  rw [hsplit, mul_assoc 2 _ C]
  change dist (f x) (f y) ≤ 2 * K * (a n + R)
  change dist (f x) (f y) ≤ 2 * C * a n + K * R + K * R at both
  linarith only [both, mul_le_mul_of_nonneg_right hK (ha n)]

/-- Summable unit costs make the trajectory Cauchy at infinity, without
any hypothesis on its initial window. -/
theorem cauchy_atTop_of_unit_averaging (hθ : 0 < θ) (hC : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    (step : ∀ᵐ s : ℝ, 0 ≤ s → ∀ u ∈ Icc s (s + θ),
      dist (f u) (f s) ≤ C * a ⌊s⌋₊) :
    Cauchy (map f atTop) := by
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩
  have hlim : Tendsto (fun n : ℕ => 2 * (⌈1 / θ⌉₊ : ℝ) * C * ∑' i, a (i + n))
      atTop (𝓝 0) := by
    simpa using (tendsto_sum_nat_add a).const_mul (2 * (⌈1 / θ⌉₊ : ℝ) * C)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨f '' Ici ((n : ℝ) + 1), image_mem_map (Ici_mem_atTop _), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (unit_averaging_tail hθ hC ha hsum step n hx hy).trans_lt hn

end PeriodicEuler
end
end
