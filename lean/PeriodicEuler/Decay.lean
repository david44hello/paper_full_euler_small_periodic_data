-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis
public import PeriodicEuler.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

set_option autoImplicit false

namespace Decay

abbrev Piece := ℝ × ℝ

def interval (i : Piece) : Set ℝ := Icc i.1 i.2

def Admissible (good : ℝ → Prop) (J : Set ℝ) (i : Piece) : Prop :=
  i.1 < i.2 ∧ good i.1 ∧ good i.2 ∧ interval i ⊆ J

structure Family (good : ℝ → Prop) (J : Set ℝ) (F : Finset Piece) : Prop where
  sub : ∀ i ∈ F, Admissible good J i
  disjoint : (F : Set Piece).PairwiseDisjoint interval

variable {good : ℝ → Prop} {J K U : Set ℝ} {F : Finset Piece}

/-- A minimum-cardinality cover by admissible closed intervals is disjoint.
Merging a touching pair only uses endpoints already known to be good. -/
private theorem disjoint_cover
    (ex : ∃ F : Finset Piece, (∀ i ∈ F, Admissible good U i) ∧
      K ⊆ ⋃ i ∈ F, interval i) :
    ∃ F : Finset Piece, Family good U F ∧ K ⊆ ⋃ i ∈ F, interval i := by
  classical
  let p (n : ℕ) := ∃ F : Finset Piece, F.card = n ∧
    (∀ i ∈ F, Admissible good U i) ∧ K ⊆ ⋃ i ∈ F, interval i
  have hex : ∃ n, p n := by
    obtain ⟨F, hF⟩ := ex
    exact ⟨_, F, rfl, hF⟩
  obtain ⟨F, hc, hF, hK⟩ := Nat.find_spec hex
  refine ⟨F, ⟨hF, ?_⟩, hK⟩
  intro i hi j hj hne
  change i ∈ F at hi
  change j ∈ F at hj
  change Disjoint (interval i) (interval j)
  by_contra hn
  obtain ⟨x, ⟨hix, hxi⟩, ⟨hjx, hxj⟩⟩ := Set.not_disjoint_iff.mp hn
  let k : Piece := (min i.1 j.1, max i.2 j.2)
  have hm : interval k = interval i ∪ interval j :=
    (Icc_union_Icc' (hjx.trans hxi) (hix.trans hxj)).symm
  obtain ⟨hil, hi₁, hi₂, hiU⟩ := hF i hi
  obtain ⟨_, hj₁, hj₂, hjU⟩ := hF j hj
  have hk : Admissible good U k := by
    refine ⟨lt_of_le_of_lt (min_le_left _ _) (hil.trans_le (le_max_left _ _)), ?_, ?_, ?_⟩
    · change good (min i.1 j.1)
      exact (min_choice i.1 j.1).elim (fun e => e.symm ▸ hi₁) (fun e => e.symm ▸ hj₁)
    · change good (max i.2 j.2)
      exact (max_choice i.2 j.2).elim (fun e => e.symm ▸ hi₂) (fun e => e.symm ▸ hj₂)
    · rw [hm]
      exact union_subset hiU hjU
  let G := insert k ((F.erase i).erase j)
  have hsmall : G.card < F.card := by
    have h₁ := Finset.card_erase_lt_of_mem hi
    have h₂ := Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hj⟩ :
      j ∈ F.erase i)
    exact (Finset.card_insert_le _ _).trans_lt (by omega)
  apply Nat.find_min hex (hsmall.trans_eq hc)
  refine ⟨G, rfl, ?_, ?_⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hk
    exact hF l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2
  · intro y hy
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.mp (hK hy)
    by_cases e : l = i ∨ l = j
    · refine mem_iUnion₂.mpr ⟨k, Finset.mem_insert_self _ _, ?_⟩
      rw [hm]
      rcases e with rfl | rfl
      · exact Or.inl hyl
      · exact Or.inr hyl
    · obtain ⟨hi', hj'⟩ := not_or.mp e
      exact mem_iUnion₂.mpr ⟨l, Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hj', Finset.mem_erase.mpr ⟨hi', hl⟩⟩), hyl⟩

private theorem compact_cover (hg : ∀ᵐ x : ℝ, good x)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ F : Finset Piece, Family good U F ∧ K ⊆ ⋃ i ∈ F, interval i := by
  classical
  let B := {i : Piece | Admissible good U i}
  have hcov : K ⊆ ⋃ i ∈ B, Ioo i.1 i.2 := by
    intro x hx
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hU.mem_nhds (hKU hx))
    obtain ⟨a, ⟨hla, hax⟩, ha⟩ := exists_good_time hl hg
    obtain ⟨b, ⟨hxb, hbr⟩, hb⟩ := exists_good_time hr hg
    exact mem_iUnion₂.mpr ⟨(a, b), ⟨hax.trans hxb, ha, hb,
      fun _ h => hsub ⟨hla.trans_le h.1, h.2.trans_lt hbr⟩⟩, hax, hxb⟩
  obtain ⟨s, hs, hfin, hsc⟩ := hK.elim_finite_subcover_image
    (fun _ _ => isOpen_Ioo) hcov
  apply disjoint_cover
  refine ⟨hfin.toFinset, fun _ hi => hs (hfin.mem_toFinset.mp hi), ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsc hx)
  exact mem_iUnion₂.mpr ⟨i, hfin.mem_toFinset.mpr hi, Ioo_subset_Icc_self hxi⟩

theorem Family.mass (h : Family good J F) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    μ.real (⋃ i ∈ F, interval i) = ∑ i ∈ F, μ.real (interval i) :=
  measureReal_biUnion_finset h.disjoint (fun _ _ => measurableSet_Icc)
    (fun _ _ => isCompact_Icc.measure_ne_top)

theorem Family.subset (h : Family good J F) : (⋃ i ∈ F, interval i) ⊆ J :=
  iUnion₂_subset fun i hi => (h.sub i hi).2.2.2

theorem Family.length (h : Family good J F) (hJ : volume J ≠ ⊤) :
    ∑ i ∈ F, (i.2 - i.1) ≤ volume.real J := by
  calc
    _ = ∑ i ∈ F, volume.real (interval i) :=
      Finset.sum_congr rfl fun i hi => (Real.volume_real_Icc_of_le (h.sub i hi).1.le).symm
    _ ≤ _ := by rw [← h.mass]; exact measureReal_mono h.subset hJ

variable {μp μm : Measure ℝ} {l r ε : ℝ}

/-- The two Jordan masses on the final slice. Only the positive part must be
atomless. The outer interval can include either, both or neither endpoint. -/
theorem select_intervals [IsLocallyFiniteMeasure μp] [IsLocallyFiniteMeasure μm]
    [NullSingletonClass μp] (hsing : μp ⟂ₘ μm) (hg : ∀ᵐ x : ℝ, good x)
    (hopen : Ioo l r ⊆ J) (hclosed : J ⊆ Icc l r) (hε : 0 < ε) :
    ∃ F : Finset Piece, Family good J F ∧
      μp.real J ≤ (∑ i ∈ F, μp.real (interval i)) + ε ∧
      (∑ i ∈ F, μm.real (interval i)) ≤ ε := by
  obtain ⟨N, hn, hp, hm⟩ := hsing
  have hε' := ENNReal.ofReal_pos.mpr hε
  have hfin : μp (Ioo l r \ N) ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset.trans Ioo_subset_Icc_self) isCompact_Icc.measure_ne_top
  obtain ⟨K, hK, hcomp, hmass⟩ :=
    (measurableSet_Ioo.diff hn).exists_isCompact_lt_add hfin hε'.ne'
  have hzero : μm K = 0 := measure_mono_null (fun _ hx => (hK hx).2) hm
  obtain ⟨U, hKU, hu, hneg⟩ := K.exists_isOpen_lt_of_lt (μ := μm)
    (ENNReal.ofReal ε) (by rw [hzero]; exact hε')
  obtain ⟨F, hf, hcov⟩ := compact_cover hg hcomp (hu.inter isOpen_Ioo)
    (fun _ hx => ⟨hKU hx, (hK hx).1⟩)
  have hfJ : Family good J F := by
    refine ⟨fun i hi => ?_, hf.disjoint⟩
    obtain ⟨hi₀, ha, hb, hs⟩ := hf.sub i hi
    exact ⟨hi₀, ha, hb, fun _ hx => hopen (hs hx).2⟩
  refine ⟨F, hfJ, ?_, ?_⟩
  · rw [← hf.mass]
    calc
      _ ≤ μp.real (Icc l r) := measureReal_mono hclosed isCompact_Icc.measure_ne_top
      _ = μp.real (Ioo l r \ N) := by
        rw [measureReal_def, measureReal_def, measure_sdiff_null hp, measure_congr Ioo_ae_eq_Icc]
      _ ≤ μp.real K + ε := by
        have h := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hcomp.measure_ne_top, ENNReal.ofReal_ne_top⟩) hmass.le
        rwa [ENNReal.toReal_add hcomp.measure_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hε.le] at h
      _ ≤ _ := add_le_add_left (measureReal_mono hcov
        (measure_ne_top_of_subset (hfJ.subset.trans hclosed) isCompact_Icc.measure_ne_top)) _
  · rw [← hf.mass]
    calc
      _ ≤ μm.real U := measureReal_mono (hf.subset.trans inter_subset_left)
        (hneg.trans_le le_top).ne
      _ ≤ ε := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal hε.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hneg.le

/-- The signed mass evaluated on a bounded interval, in terms of its Jordan parts. -/
def signedMass (μp μm : Measure ℝ) (I : Set ℝ) : ℝ := μp.real I - μm.real I

variable {a L B W : ℝ}

/-- Sum (L3) before dividing by the elapsed time. The four error contributions
are the uncovered positive mass, covered negative mass, endpoint errors and
the (L3) errors divided by time. No positivity of the net waves is needed. -/
theorem sum_L3 {ι : Type*} [Fintype ι] {total length u v : ℝ}
    {pos neg signed n D S e f : ι → ℝ}
    (ha : 0 < a) (hL : 0 ≤ L)
    (hpos : total ≤ (∑ i, pos i) + u) (hneg : (∑ i, neg i) ≤ v)
    (hsigned : ∀ i, signed i = pos i - neg i)
    (hend : ∀ i, |n i - signed i| ≤ B * S i + e i)
    (hL3 : ∀ i, a * n i ≤ L * (D i + a * S i) + f i)
    (hD : (∑ i, D i) ≤ W * length) :
    total ≤ L * W * length / a + (L + B) * (∑ i, S i) +
      (u + v + (∑ i, e i) + (∑ i, f i) / a) := by
  have h₁ : (∑ i, pos i) ≤ ∑ i, (n i + B * S i + e i + neg i) := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [hsigned i, (abs_le.mp (hend i)).1]
  have h₂ : (∑ i, a * n i) ≤ ∑ i, (L * (D i + a * S i) + f i) :=
    Finset.sum_le_sum fun i _ => hL3 i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h₁ h₂
  have h₃ : (∑ i, n i) ≤ L * W * length / a + L * (∑ i, S i) + (∑ i, f i) / a := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add, mul_add, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne']
    linarith only [h₂, mul_le_mul_of_nonneg_left hD hL]
  linarith only [hpos, hneg, h₁, h₃]

/-- Data for the composite strips over a fixed chain of M runs. For each run
and time, slice is the spatial section and fronts are the assigned fronts
of the family, numbered modulo periodic translation. Both are empty off
that run. The error is the additive remainder in the right-hand (L3) estimate. -/
structure Strips (P : Type*) (M : ℕ) where
  slice : Fin M → P → ℝ → Set ℝ
  fronts : Fin M → P → ℝ → Set ℕ
  finish : P → Set ℝ
  width : P → ℝ
  net : P → ℝ
  source : P → ℝ
  error : P → ℝ

variable {P : Type*} {M : ℕ} {d : Strips P M}

def Strips.Realizes (d : Strips P M) (F : Finset Piece) (p : F → P) : Prop :=
  (∀ i, d.finish (p i) = interval i.val) ∧
    ∀ k t, Pairwise fun i j =>
      Disjoint (d.fronts k (p i) t) (d.fronts k (p j) t) ∧
      ∀ z : ℤ, Disjoint (interior (d.slice k (p i) t))
        ((fun x : ℝ => x + z) '' interior (d.slice k (p j) t))

/-- The simultaneous choice in Proposition 3.5, with the endpoint variation
charge included in the source. The tolerance may depend on the finite family.
The small (L3) remainder and the comparison of final width to length are
recorded separately from the endpoint mass comparison. -/
def Strips.FiniteFamilies (d : Strips P M) (good : ℝ → Prop) (J : Set ℝ)
    (μp μm : Measure ℝ) (B W : ℝ) : Prop :=
  ∀ F : Finset Piece, Family good J F → ∀ δ : ℝ, 0 < δ →
    ∃ p : F → P, d.Realizes F p ∧ ∀ i : F,
      |d.net (p i) - signedMass μp μm (interval i.val)| ≤ B * d.source (p i) + δ ∧
      d.error (p i) ≤ δ ∧ d.width (p i) ≤ W * (i.val.2 - i.val.1)

/-- Recover the inputs of the summation directly from the source formula
and Proposition 3.5(iii). Here Q, V₀, V₁ are the run source, incoming
variation and outgoing variation. Only the last outgoing term is needed
to pay for the endpoint error. The final width is a weighted integral. -/
theorem Strips.finiteFamilies_of_runs {d : Strips P (M + 1)} {A : ℝ}
    {Q V₀ V₁ : P → Fin (M + 1) → ℝ} {weight : P → ℝ → ℝ}
    (hB : 0 ≤ B)
    (hnonneg : ∀ p k, 0 ≤ Q p k ∧ 0 ≤ V₀ p k ∧ 0 ≤ V₁ p k)
    (hsource : ∀ p, d.source p = ∑ k, (Q p k + A^2 * V₀ p k + A^2 * V₁ p k))
    (hchoose : ∀ F : Finset Piece, Family good J F → ∀ δ : ℝ, 0 < δ →
      ∃ p : F → P, d.Realizes F p ∧ ∀ i : F,
        |d.net (p i) - signedMass μp μm (interval i.val)| ≤
          B * A^2 * V₁ (p i) (Fin.last M) + δ ∧
        d.error (p i) ≤ δ ∧
        d.width (p i) = (∫ x in i.val.1..i.val.2, weight (p i) x) ∧
        IntervalIntegrable (weight (p i)) volume i.val.1 i.val.2 ∧
        ∀ x ∈ interval i.val, weight (p i) x ≤ W) :
    d.FiniteFamilies good J μp μm B W := by
  have paid (q : P) : A^2 * V₁ q (Fin.last M) ≤ d.source q := by
    let cost (k : Fin (M + 1)) := Q q k + A^2 * V₀ q k + A^2 * V₁ q k
    have hbase (k) : 0 ≤ Q q k + A^2 * V₀ q k :=
      add_nonneg (hnonneg q k).1 (mul_nonneg (sq_nonneg _) (hnonneg q k).2.1)
    rw [hsource]
    calc
      _ ≤ cost (Fin.last M) := le_add_of_nonneg_left (hbase _)
      _ ≤ ∑ k, cost k := Finset.single_le_sum (f := cost)
        (fun k _ => add_nonneg (hbase k) (mul_nonneg (sq_nonneg _) (hnonneg q k).2.2))
        (Finset.mem_univ _)
  intro F hf δ hδ
  obtain ⟨p, hr, hp⟩ := hchoose F hf δ hδ
  refine ⟨p, hr, fun i => ?_⟩
  obtain ⟨he, herr, hw, hi, hweight⟩ := hp i
  refine ⟨he.trans ?_, herr, ?_⟩
  · rw [mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (paid _) hB) _
  · rw [hw]
    calc
      _ ≤ ∫ _x in i.val.1..i.val.2, W :=
        intervalIntegral.integral_mono_on (hf.sub i.val i.property).1.le hi
          intervalIntegrable_const hweight
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

def Strips.L3 (d : Strips P M) (a L : ℝ) : Prop :=
  ∀ p, a * d.net p ≤ L * (d.width p + a * d.source p) + d.error p

/-- Corollary 3.7 for a fixed chain. The chain smallness and one-period
restriction enter through the availability of (L3) and the finite families.
The two constants in the conclusion are displayed without enlarging them. -/
theorem local_rarefaction_decay [IsLocallyFiniteMeasure μp] [IsLocallyFiniteMeasure μm]
    [NullSingletonClass μp] (hsing : μp ⟂ₘ μm) (hg : ∀ᵐ x : ℝ, good x)
    (hopen : Ioo l r ⊆ J) (hclosed : J ⊆ Icc l r)
    (ha : 0 < a) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (families : d.FiniteFamilies good J μp μm B W) (hL3 : d.L3 a L)
    {η : ℝ} (hη : 0 < η) :
    ∃ (F : Finset Piece) (p : F → P), Family good J F ∧ d.Realizes F p ∧
      μp.real J ≤ L * W * volume.real J / a + (L + B) * (∑ i, d.source (p i)) + η := by
  have hq : 0 < η / 4 := by positivity
  obtain ⟨F, hf, hp, hm⟩ := select_intervals hsing hg hopen hclosed hq
  let x := (η / 4) / (F.card + 1 : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hx' : F.card * x ≤ η / 4 := by
    have h : ((F.card : ℝ) + 1) * x = η / 4 :=
      mul_div_cancel₀ _ (by positivity : (F.card : ℝ) + 1 ≠ 0)
    linarith only [hx, h]
  let δ := min x (a * x)
  have hδ : 0 < δ := lt_min hx (mul_pos ha hx)
  obtain ⟨p, hreal, hs⟩ := families F hf δ hδ
  refine ⟨F, p, hf, hreal, ?_⟩
  have hwidth : (∑ i : F, d.width (p i)) ≤ W * volume.real J := by
    calc
      _ ≤ ∑ i : F, W * (i.val.2 - i.val.1) := Finset.sum_le_sum fun i _ => (hs i).2.2
      _ = W * ∑ i ∈ F, (i.2 - i.1) := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort F (fun i => i.2 - i.1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hf.length (measure_ne_top_of_subset hclosed isCompact_Icc.measure_ne_top)) hW
  have hendpoint : (∑ _i : F, δ) ≤ η / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans hx'
  have herror : (∑ i : F, d.error (p i)) / a ≤ η / 4 := by
    rw [div_le_iff₀ ha]
    calc
      _ ≤ ∑ _i : F, a * x :=
        Finset.sum_le_sum fun i _ => (hs i).2.1.trans (min_le_right _ _)
      _ = (F.card * x) * a := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx' ha.le
  rw [← Finset.sum_coe_sort F (fun i => μp.real (interval i))] at hp
  rw [← Finset.sum_coe_sort F (fun i => μm.real (interval i))] at hm
  have hsum := sum_L3 (signed := fun i : F => signedMass μp μm (interval i.val))
    (n := fun i => d.net (p i)) (S := fun i => d.source (p i)) (B := B)
    (e := fun _ => δ) (f := fun i => d.error (p i))
    ha hL hp hm (fun _ => rfl) (fun i => (hs i).1) (fun i => hL3 (p i)) hwidth
  exact hsum.trans (add_le_add_right (by linarith only [hendpoint, herror]) _)

/-! ### Remark 3.8. Good times

`I` is the interval of existence. The additional full-measure condition
`ok` can exclude any prescribed null set. The step scale b can be any
positive number at most one. -/

variable {I : Set ℝ} {ok : ℝ → Prop} {goodFor : ℝ → ℝ → Prop} {b s t : ℝ}

structure GoodChain (I : Set ℝ) (ok : ℝ → Prop) (goodFor : ℝ → ℝ → Prop)
    (b s t : ℝ) (M : ℕ) (τ : ℕ → ℝ) : Prop where
  positive : 0 < M
  start : τ 0 = s
  finish : τ M = t
  valid : ∀ i ≤ M, τ i ∈ I ∧ ok (τ i)
  step : ∀ i < M, τ i < τ (i + 1) ∧ τ (i + 1) - τ i < b ∧ goodFor (τ i) (τ (i + 1))

/-- Almost every target is good for each fixed admissible starting time. -/
def GoodSteps (I : Set ℝ) (ok : ℝ → Prop) (goodFor : ℝ → ℝ → Prop) : Prop :=
  ∀ x ∈ I, ok x → ∀ᵐ y : ℝ, y ∈ I → y ∈ Ioo x (x + 1) → goodFor x y

private theorem GoodSteps.next_ae (h : GoodSteps I ok goodFor)
    (hok : ∀ᵐ y : ℝ, y ∈ I → ok y) (x : ℝ) :
    ∀ᵐ y : ℝ, x ∈ I → ok x → y ∈ I → y ∈ Ioo x (x + 1) → goodFor x y ∧ ok y := by
  by_cases hx : x ∈ I ∧ ok x
  · filter_upwards [hok, h x hx.1 hx.2] with y hy hg
    exact fun _ _ hi hxy => ⟨hg hi hxy, hy hi⟩
  exact Eventually.of_forall fun _ hi ho => (hx ⟨hi, ho⟩).elim

/-- The first crossing of t gives a positive number of runs, with the last
one possibly shorter than b/2. -/
private theorem first_crossing {σ : ℕ → ℝ} (hb : 0 < b) (h0 : σ 0 = s)
    (hstep : ∀ n, σ n + b / 2 < σ (n + 1)) (hst : s < t) :
    ∃ n : ℕ, (∀ i ≤ n, σ i < t) ∧ t ≤ σ (n + 1) ∧
      ((n + 1 : ℕ) : ℝ) * b ≤ 2 * (t - s) + b := by
  have hlow (i : ℕ) : s + i * (b / 2) ≤ σ i := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hstep i]
  have hex : ∃ i, t ≤ σ i := by
    obtain ⟨i, hi⟩ := exists_nat_gt ((t - s) / (b / 2))
    have he := (div_lt_iff₀ (by positivity : 0 < b / 2)).mp hi
    exact ⟨i, by linarith only [hlow i, he]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro h
    have he := Nat.find_spec hex
    rw [h, h0] at he
    exact hst.not_ge he)
  have hprev (i : ℕ) (hi : i ≤ n) : σ i < t :=
    lt_of_not_ge (Nat.find_min hex (show i < Nat.find hex by omega))
  refine ⟨n, hprev, by simpa only [hn] using Nat.find_spec hex, ?_⟩
  rw [Nat.cast_succ]
  linarith only [hlow n, hprev n le_rfl]

/-- A sequence fixed before the choice of t. Once the sequence leaves I,
its further values are used only to detect the last partial step. -/
private theorem fixed_sequence (hI : OrdConnected I) (hok : ∀ᵐ y : ℝ, y ∈ I → ok y)
    (hg : GoodSteps I ok goodFor) (hb : 0 < b) (hb' : b ≤ 1)
    (hs : s ∈ I) (hsok : ok s) :
    ∃ σ : ℕ → ℝ, σ 0 = s ∧ StrictMono σ ∧
      (∀ n, σ n + b / 2 < σ (n + 1) ∧ σ (n + 1) < σ n + b) ∧
      (∀ n, σ n ∈ I → ok (σ n)) ∧
      (∀ n, σ (n + 1) ∈ I → goodFor (σ n) (σ (n + 1))) := by
  have next (x : ℝ) : ∃ y ∈ Ioo (x + b / 2) (x + b),
      x ∈ I → ok x → y ∈ I → goodFor x y ∧ ok y := by
    obtain ⟨y, ⟨hl, hr⟩, hy⟩ := exists_good_time
      (show x + b / 2 < x + b by linarith) (hg.next_ae hok x)
    exact ⟨y, ⟨hl, hr⟩, fun hx ho hi => hy hx ho hi ⟨by linarith, by linarith⟩⟩
  choose f hf hgood using next
  let σ := fun n : ℕ => f^[n] s
  have hz : σ 0 = s := rfl
  have he (n : ℕ) : σ (n + 1) = f (σ n) := Function.iterate_succ_apply' f n s
  have hstep (n : ℕ) : σ n + b / 2 < σ (n + 1) ∧ σ (n + 1) < σ n + b := by
    rw [he]
    exact hf (σ n)
  have hmono : StrictMono σ := strictMono_nat_of_lt_succ fun n => by
    linarith only [hb, (hstep n).1]
  have hprev (n : ℕ) (hi : σ (n + 1) ∈ I) : σ n ∈ I :=
    hI.out hs hi ⟨hmono.monotone (Nat.zero_le n), (hmono (Nat.lt_succ_self n)).le⟩
  have hvalid (n : ℕ) : σ n ∈ I → ok (σ n) := by
    induction n with
    | zero => exact fun _ => hsok
    | succ n ih =>
      intro h
      have h' := hprev n h
      rw [he] at h ⊢
      exact (hgood _ h' (ih h') h).2
  refine ⟨σ, hz, hmono, hstep, hvalid, ?_⟩
  intro n hi
  have hn := hprev n hi
  rw [he] at hi ⊢
  exact (hgood _ hn (hvalid n hn) hi).1

/-- Remark 3.8 for fixed s. The exceptional set is taken only over the
countably many terms of a single sequence σ. -/
theorem ae_good_chains_from (hI : OrdConnected I) (hok : ∀ᵐ y : ℝ, y ∈ I → ok y)
    (hg : GoodSteps I ok goodFor) (hb : 0 < b) (hb' : b ≤ 1)
    (hs : s ∈ I) (hsok : ok s) :
    ∃ σ : ℕ → ℝ, σ 0 = s ∧ StrictMono σ ∧
      (∀ n, σ n + b / 2 < σ (n + 1) ∧ σ (n + 1) < σ n + b) ∧
      ∀ᵐ t : ℝ, t ∈ I → s < t → ∃ (M : ℕ) (τ : ℕ → ℝ),
        GoodChain I ok goodFor b s t M τ ∧ (∀ i < M, τ i = σ i) ∧
        M * b ≤ 2 * (t - s) + b := by
  obtain ⟨σ, hz, hmono, hstep, hvalid, hgood⟩ := fixed_sequence hI hok hg hb hb' hs hsok
  refine ⟨σ, hz, hmono, hstep, ?_⟩
  have hall : ∀ᵐ t : ℝ, ∀ n : ℕ, σ n ∈ I → ok (σ n) → t ∈ I →
      t ∈ Ioo (σ n) (σ n + 1) → goodFor (σ n) t ∧ ok t :=
    ae_all_iff.mpr fun n => hg.next_ae hok (σ n)
  filter_upwards [hall] with t ht
  intro htI hst
  obtain ⟨n, hprev, hlast, hbound⟩ := first_crossing hb hz (fun i => (hstep i).1) hst
  have hmem (i : ℕ) (hi : i ≤ n) : σ i ∈ I := by
    apply hI.out hs htI
    exact ⟨hz ▸ hmono.monotone (Nat.zero_le i), (hprev i hi).le⟩
  have hshort : t < σ n + b := hlast.trans_lt (hstep n).2
  obtain ⟨hgt, hot⟩ := ht n (hmem n le_rfl) (hvalid n (hmem n le_rfl)) htI
    ⟨hprev n le_rfl, by linarith only [hshort, hb']⟩
  let τ (i : ℕ) := if i ≤ n then σ i else t
  have he (i : ℕ) (hi : i ≤ n) : τ i = σ i := ite_eq_left hi
  have hend : τ (n + 1) = t := ite_eq_right (Nat.not_succ_le_self n)
  refine ⟨n + 1, τ, ⟨Nat.succ_pos _, (he 0 (Nat.zero_le n)).trans hz, hend, ?_, ?_⟩,
    fun i hi => he i (Nat.le_of_lt_succ hi), hbound⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | h
    · rw [hend]
      exact ⟨htI, hot⟩
    have hi' := Nat.le_of_lt_succ h
    rw [he i hi']
    exact ⟨hmem i hi', hvalid i (hmem i hi')⟩
  · intro i hi
    rw [he i (Nat.le_of_lt_succ hi)]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
    · rw [hend]
      exact ⟨hprev _ le_rfl, by linarith only [hshort], hgt⟩
    rw [he (i + 1) h]
    exact ⟨hmono (Nat.lt_succ_self i), by linarith only [(hstep i).2],
      hgood i (hmem (i + 1) h)⟩

/-- One countable set Z of run starts works for almost every t, simultaneously
for every duration scale a fitting to its left in the interval of existence. -/
theorem ae_good_chains (hI : OrdConnected I) (hok : ∀ᵐ y : ℝ, y ∈ I → ok y)
    (hg : GoodSteps I ok goodFor) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ᵐ t : ℝ, t ∈ I → ∀ a : ℝ, 0 < a → t - a ∈ I →
      ∃ (s : ℝ) (M : ℕ) (τ : ℕ → ℝ), a / 2 < t - s ∧ t - s < a ∧
        GoodChain I ok goodFor b s t M τ ∧ (∀ i < M, τ i ∈ Z) ∧
        M * b ≤ 2 * (t - s) + b := by
  obtain ⟨D, hd, hc, hdense⟩ := (Measure.dense_of_ae hok).exists_countable_dense_subset
  let A := D ∩ I
  have hA : A.Countable := hc.mono inter_subset_left
  let : Countable A := hA.to_subtype
  have chains (x : A) := ae_good_chains_from hI hok hg hb hb'
    x.property.2 (hd x.property.1 x.property.2)
  choose σ _ _ _ hσ using chains
  let Z := ⋃ x : A, Set.range (σ x)
  refine ⟨Z, countable_iUnion fun x => countable_range (σ x), ?_⟩
  filter_upwards [ae_all_iff.mpr hσ] with t ht
  intro htI a ha hta
  obtain ⟨s, ⟨hs, hs'⟩, hsD⟩ := dense_iff_inter_open.mp hdense
    (Ioo (t - a) (t - a / 2)) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  have hst : s < t := by linarith
  have hsI : s ∈ I := hI.out hta htI ⟨hs.le, hst.le⟩
  let x : A := ⟨s, hsD, hsI⟩
  obtain ⟨M, τ, hch, he, hbound⟩ := ht x htI hst
  refine ⟨s, M, τ, by linarith, by linarith, hch, ?_, hbound⟩
  intro i hi
  exact mem_iUnion.mpr ⟨x, i, (he i hi).symm⟩

/-- The unit step scale of Remark 3.8 with the stated run count. -/
theorem ae_good_chains_unit (hI : OrdConnected I) (hok : ∀ᵐ y : ℝ, y ∈ I → ok y)
    (hg : GoodSteps I ok goodFor) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ᵐ t : ℝ, t ∈ I → ∀ a : ℝ, 0 < a → t - a ∈ I →
      ∃ (s : ℝ) (M : ℕ) (τ : ℕ → ℝ), a / 2 < t - s ∧ t - s < a ∧
        GoodChain I ok goodFor 1 s t M τ ∧ (∀ i < M, τ i ∈ Z) ∧
        (M : ℝ) ≤ 2 * (t - s) + 1 := by
  simpa only [mul_one] using ae_good_chains hI hok hg zero_lt_one le_rfl


end Decay
end PeriodicEuler
end
end

