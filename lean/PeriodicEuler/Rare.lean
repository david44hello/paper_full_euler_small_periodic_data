-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Restart

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace PeriodicEuler

set_option autoImplicit false

variable {ι α : Type*}

/-- Lemma 4.6, summation over the good subintervals of one interval.
The time span is a, p and m are the two masses, and n is the terminal net
strength. The same error majorant e can cover the trace and (L3). -/
theorem rare_subintervals_le {t : Finset ι} {a C v d S η : ℝ}
    {p m n len src e : ι → ℝ} (ha : 1 / 2 ≤ a) (hC : 0 ≤ C)
    (hp : v - η ≤ ∑ i ∈ t, p i) (hm : ∑ i ∈ t, m i ≤ η)
    (hlen : ∑ i ∈ t, len i ≤ d) (hsrc : ∑ i ∈ t, src i ≤ S)
    (hl : ∀ i ∈ t, 0 ≤ len i) (he : ∀ i ∈ t, 0 ≤ e i)
    (htrace : ∀ i ∈ t, |n i - (p i - m i)| ≤ C * src i + e i)
    (hL3 : ∀ i ∈ t, a * n i ≤ C * (len i + a * src i) + e i) :
    v ≤ 2 * C * (d + S) + (2 * η + 3 * ∑ i ∈ t, e i) := by
  have hsum : ∑ i ∈ t, (p i - m i) ≤
      ∑ i ∈ t, (2 * C * (len i + src i) + 3 * e i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hn : n i ≤ C * src i + 2 * (C * len i + e i) := by
      apply le_of_mul_le_mul_left _ (show 0 < a by linarith only [ha])
      linarith only [hL3 i hi, mul_le_mul_of_nonneg_right ha
        (add_nonneg (mul_nonneg hC (hl i hi)) (he i hi))]
    linarith only [hn, (abs_le.mp (htrace i hi)).1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith only [hp, hm, hsum,
    mul_le_mul_of_nonneg_left (add_le_add hlen hsrc) hC]

/-- Data of an interval after shortening. The length is d, the positive
mass is v, and the total variation is q. -/
structure RareInterval (b d v q : ℝ) : Prop where
  length : 0 ≤ d
  positive : 0 < v
  dense : b / 2 * d ≤ v
  total : v ≤ q

/-- C majorizes the constants in the summed (L3) and the terminal (L2)
estimates. K is the threshold constant from the long-strip estimate.
The lower bound on b is independent of B. -/
structure RareParameters (b B C K κ : ℝ) : Prop where
  one : 1 ≤ C
  large : 8 * C ≤ b
  threshold : 0 ≤ K
  nonneg : 0 ≤ κ
  absorb : 4 * C * K * κ ≤ 1 / 2
  density : 16 * C ^ 2 * K * κ * B ≤ b / 2

variable {b B C K κ : ℝ}

/-- The same smallness choice works for all b above B₁ = 8 C. Only B
and the strip constants enter the two upper bounds on κ. -/
theorem rare_parameters_small (B : ℝ) (hC : 1 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ κ : ℝ in 𝓝[≥] 0, ∀ b : ℝ, 8 * C ≤ b → RareParameters b B C K κ := by
  have hid : Tendsto (fun κ : ℝ => κ) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun κ : ℝ => 4 * C * K * κ) (𝓝[≥] 0) (𝓝 0) := by
    simpa using hid.const_mul (4 * C * K)
  have hd : Tendsto (fun κ : ℝ => 16 * C ^ 2 * K * κ * B) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (hid.const_mul (16 * C ^ 2 * K)).mul_const B
  filter_upwards [self_mem_nhdsWithin, ha.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 1 / 2)), hd.eventually (eventually_le_nhds zero_lt_one)]
    with κ hκ hsmall hdense
  intro b hb
  exact ⟨hC, hb, hK, hκ, hsmall, hdense.trans (by linarith only [hC, hb])⟩

namespace RareInterval

variable {d v q S D e : ℝ}

/-- The length and the approximation error each cost at most v/4. -/
theorem le_source (h : RareInterval b d v q) (hb : 8 * C ≤ b)
    (hdecay : v ≤ C * (d + S) + e) (he : e ≤ v / 4) :
    v ≤ 2 * C * S := by
  linarith only [mul_le_mul_of_nonneg_right hb h.length, h.dense, hdecay, he]

/-- Bound the maximal width by eliminating the terminal length in (L2). -/
theorem width_le (h : RareInterval b d v q) (hC : 1 ≤ C) (hb : 8 * C ≤ b)
    (hs : 0 ≤ S) (hwidth : D ≤ C * (d + q + S) + e) (he : e ≤ v / 4) :
    D ≤ 4 * C * (q + S) := by
  have hq := h.positive.le.trans h.total
  have hd : C * d ≤ v / 4 := by
    linarith only [mul_le_mul_of_nonneg_right hb h.length, h.dense]
  linarith only [hwidth, he, hd, h.total, hq, hs,
    mul_le_mul_of_nonneg_right hC (add_nonneg hq hs)]

/-- Below the long-strip threshold, absorb the source term on the right.
The density conclusion uses positivity of v, so no division by κ is needed. -/
theorem absorb (h : RareInterval b d v q) (P : RareParameters b B C K κ)
    (hs : 0 ≤ S) (hv : v ≤ 2 * C * S) (hw : D ≤ 4 * C * (q + S))
    (hsmall : S ≤ K * κ * D) :
    v ≤ 16 * C ^ 2 * K * κ * q ∧ B * d ≤ q := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one P.one
  have hS : S ≤ 2 * (4 * C * K * κ) * q := by
    linarith only [hsmall, mul_le_mul_of_nonneg_left hw (mul_nonneg P.threshold P.nonneg),
      mul_le_mul_of_nonneg_right P.absorb hs]
  have hvq : v ≤ 16 * C ^ 2 * K * κ * q := by
    linarith only [hv, mul_le_mul_of_nonneg_left hS (show 0 ≤ 2 * C by positivity)]
  have hpos : 0 < 16 * C ^ 2 * K * κ :=
    (mul_pos_iff_of_pos_right (h.positive.trans_le h.total)).mp (h.positive.trans_le hvq)
  refine ⟨hvq, le_of_mul_le_mul_left ?_ hpos⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right P.density h.length).trans (h.dense.trans hvq)

end RareInterval

/-- Inputs for one choice of composite strips. E bounds the errors after
summing over the subintervals, in (L2), and in Lemma 4.5. Only subfamilies
above the threshold are covered by the long-strip hypothesis. -/
structure RareStripBounds (s : Finset ι) (d v q S D : ι → ℝ) (C K κ L G E : ℝ) : Prop where
  source : ∀ i ∈ s, 0 ≤ S i
  decay : ∀ i ∈ s, v i ≤ C * (d i + S i) + E
  width : ∀ i ∈ s, D i ≤ C * (d i + q i + S i) + E
  long : ∀ t ⊆ s, (∀ i ∈ t, K * κ * D i ≤ S i) →
    ∑ i ∈ t, S i ^ 3 ≤ L * κ ^ 3 * G + E

variable {s : Finset ι} {d v q S D : ι → ℝ} {L G E : ℝ}

private theorem rare_sum_mul_cube {t : Finset ι} {x y : ι → ℝ} {A H : ℝ}
    (hA : 0 ≤ A) (hx : ∀ i ∈ t, 0 ≤ x i) (hxy : ∀ i ∈ t, x i ≤ A * y i)
    (hy : ∑ i ∈ t, y i ^ 3 ≤ H) :
    ∑ i ∈ t, x i ^ 3 ≤ A ^ 3 * H := by
  calc
    _ ≤ ∑ i ∈ t, (A * y i) ^ 3 :=
      Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hx i hi) (hxy i hi) 3
    _ ≤ _ := by
      simp only [mul_pow, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hy (pow_nonneg hA _)

/-- Lemma 4.6, finite sum with explicit error. Split at K κ D, charging
the upper part to Lemma 4.5 and the lower part to the B-dense intervals. -/
theorem rare_sum_cubes_le (P : RareParameters b B C K κ)
    (h : ∀ i ∈ s, RareInterval b (d i) (v i) (q i))
    (H : RareStripBounds s d v q S D C K κ L G E) (he : ∀ i ∈ s, E ≤ v i / 4)
    (hconc : ∀ t ⊆ s, (∀ i ∈ t, B * d i ≤ q i) → ∑ i ∈ t, q i ^ 3 ≤ G) :
    ∑ i ∈ s, v i ^ 3 ≤ ((2 * C) ^ 3 * L + (16 * C ^ 2 * K) ^ 3) * κ ^ 3 * G +
      (2 * C) ^ 3 * E := by
  have hc := zero_le_one.trans P.one
  have hk := P.threshold
  have hκ := P.nonneg
  have hv (i) (hi : i ∈ s) := (h i hi).le_source P.large (H.decay i hi) (he i hi)
  let big (i : ι) := K * κ * D i ≤ S i
  let small (i : ι) := ¬ big i
  have hlow (i) (hi : i ∈ s.filter small) :
      v i ≤ 16 * C ^ 2 * K * κ * q i ∧ B * d i ≤ q i := by
    obtain ⟨his, hi'⟩ := Finset.mem_filter.mp hi
    exact (h i his).absorb P (H.source i his) (hv i his)
      ((h i his).width_le P.one P.large (H.source i his) (H.width i his) (he i his))
      (le_of_not_ge hi')
  have hbig : ∑ i ∈ s.filter big, v i ^ 3 ≤ (2 * C) ^ 3 * (L * κ ^ 3 * G + E) :=
    rare_sum_mul_cube (by positivity)
      (fun i hi => (h i (Finset.mem_filter.mp hi).1).positive.le)
      (fun i hi => hv i (Finset.mem_filter.mp hi).1)
      (H.long _ (Finset.filter_subset _ _) (fun _ hi => (Finset.mem_filter.mp hi).2))
  have hsmall : ∑ i ∈ s.filter small, v i ^ 3 ≤ (16 * C ^ 2 * K * κ) ^ 3 * G :=
    rare_sum_mul_cube (by positivity)
      (fun i hi => (h i (Finset.mem_filter.mp hi).1).positive.le)
      (fun i hi => (hlow i hi).1)
      (hconc _ (Finset.filter_subset _ _) (fun i hi => (hlow i hi).2))
  rw [← Finset.sum_filter_add_sum_filter_not s big]
  exact (add_le_add hbig hsmall).trans_eq (by ring)

variable {I : ι → Set α} {M : ℝ}

/-- A fixed finite family needs only arbitrarily accurate composite strips.
Finiteness and positive masses give a common error tolerance, although the
partition at the source threshold can change with the strips. -/
theorem rare_sum_cubes_le_of_approx (P : RareParameters b B C K κ)
    (hs : (s : Set ι).PairwiseDisjoint I)
    (h : ∀ i ∈ s, RareInterval b (d i) (v i) (q i))
    (hq : ∀ i, 0 ≤ q i)
    (hm : ∀ t : Finset ι, (t : Set ι).PairwiseDisjoint I → ∑ i ∈ t, q i ≤ M)
    (hG : cubeConcentration I d q B ≤ G)
    (hstrip : ∀ E : ℝ, 0 < E → ∃ S D, RareStripBounds s d v q S D C K κ L G E) :
    ∑ i ∈ s, v i ^ 3 ≤ ((2 * C) ^ 3 * L + (16 * C ^ 2 * K) ^ 3) * κ ^ 3 * G := by
  let R := ((2 * C) ^ 3 * L + (16 * C ^ 2 * K) ^ 3) * κ ^ 3 * G
  have herr : ∀ᶠ E : ℝ in 𝓝[>] 0, ∀ i ∈ s, E ≤ v i / 4 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact (eventually_le_nhds (div_pos (h i hi).positive (by norm_num : (0 : ℝ) < 4))).filter_mono
      nhdsWithin_le_nhds
  have hlim : Tendsto (fun E : ℝ => R + (2 * C) ^ 3 * E) (𝓝[>] 0) (𝓝 R) := by
    have hid : Tendsto (fun E : ℝ => E) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.const_mul ((2 * C) ^ 3)).const_add R
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, herr] with E hE he
  obtain ⟨S, D, H⟩ := hstrip E hE
  exact rare_sum_cubes_le P h H he fun t ht hd =>
    (sum_cubes_le_cubeConcentration hq hm (hs.subset ht) hd).trans hG

/-- Lemma 4.6 for one family at a fixed good time. Shortening to good
endpoints and construction of the strips are separate geometric inputs.
Only the shortened family must have strictly positive masses. -/
theorem rare_cubeConcentration_le {good : ι → Prop} (P : RareParameters b B C K κ)
    (hq : ∀ i, 0 ≤ q i)
    (hm : ∀ t : Finset ι, (t : Set ι).PairwiseDisjoint I → ∑ i ∈ t, q i ≤ M)
    (hG : cubeConcentration I d q B ≤ G)
    (hshort : ∀ t : Finset ι, (t : Set ι).PairwiseDisjoint I →
      (∀ i ∈ t, b * d i ≤ v i) → ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι,
        (s : Set ι).PairwiseDisjoint I ∧ (∀ i ∈ s, good i ∧ RareInterval b (d i) (v i) (q i)) ∧
        ∑ i ∈ t, v i ^ 3 ≤ (∑ i ∈ s, v i ^ 3) + ε)
    (hstrip : ∀ s : Finset ι, (s : Set ι).PairwiseDisjoint I →
      (∀ i ∈ s, good i ∧ RareInterval b (d i) (v i) (q i)) →
      ∀ E : ℝ, 0 < E → ∃ S D, RareStripBounds s d v q S D C K κ L G E) :
    cubeConcentration I d v b ≤ ((2 * C) ^ 3 * L + (16 * C ^ 2 * K) ^ 3) * κ ^ 3 * G := by
  refine csSup_le ⟨0, ∅, by simp⟩ ?_
  rintro _ ⟨t, ht, hd, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs, hi, hsum⟩ := hshort t ht hd ε hε
  exact hsum.trans (add_le_add_left (rare_sum_cubes_le_of_approx P hs
    (fun i his => (hi i his).2) hq hm hG (hstrip s hs hi)) ε)

end PeriodicEuler
end
end
