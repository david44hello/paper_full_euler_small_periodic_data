-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis
public import PeriodicEuler.Step

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Limits

/-! Lemma 3.4. Work on a lift of one period. Measures on the lift may
be extended by zero. Half-open intervals avoid double counting, and at
good endpoints either convention gives the same wave measurements. -/

def Good (g J : Set ℝ) : Prop :=
  ∃ a ∈ g, ∃ b ∈ g, b - a ≤ 1 ∧ J = Ioc a b

variable {g J : Set ℝ} {F : Finset (Set ℝ)}

theorem Good.measurable (h : Good g J) : MeasurableSet J := by
  obtain ⟨a, _, b, _, _, rfl⟩ := h
  exact measurableSet_Ioc

structure Family (g J : Set ℝ) (F : Finset (Set ℝ)) : Prop where
  good : ∀ I ∈ F, Good g I
  inside : ∀ I ∈ F, I ⊆ J
  disj : (F : Set (Set ℝ)).PairwiseDisjoint id

/-- There is no bound on the required number of subintervals. -/
private theorem partition (hg : Dense g) (hJ : Good g J) {d : ℝ} (hd : 0 < d) :
    ∃ F, Family g J F ∧ (⋃ I ∈ F, I) = J ∧
      ∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, dist x y < d := by
  classical
  obtain ⟨a, ha, b, hb, hlen, rfl⟩ := hJ
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (d / 2))
  have h : b - a < n * (d / 2) := (div_lt_iff₀ (by positivity)).mp hn
  clear hn
  induction n generalizing a with
  | zero =>
    have he : Ioc a b = ∅ := Ioc_eq_empty (by push_cast at h; linarith)
    exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp [he], by simp⟩
  | succ n ih =>
    have small (x y : ℝ) (hx : x ∈ g) (hy : y ∈ g) (hl : y - x ≤ 1)
        (hs : y - x < d) :
        Good g (Ioc x y) ∧ ∀ u ∈ Ioc x y, ∀ v ∈ Ioc x y, dist u v < d := by
      refine ⟨⟨x, hx, y, hy, hl, rfl⟩, ?_⟩
      rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    by_cases hs : b - a < d
    · obtain ⟨h₁, h₂⟩ := small a b ha hb hlen hs
      exact ⟨{Ioc a b}, ⟨by simpa using h₁, by simp, by simp⟩, by simp, by simpa using h₂⟩
    obtain ⟨c, hc, hac, hca⟩ := hg.exists_mem_open (isOpen_Ioo (a := a + d/2) (b := a+d))
      (nonempty_Ioo.mpr (by linarith))
    have ac : a ≤ c := by linarith
    have cb : c ≤ b := by linarith
    obtain ⟨S, hS, hu, hdS⟩ := ih c hc (by linarith) (by push_cast at h; linarith)
    obtain ⟨h₁, h₂⟩ := small a c ha hc (by linarith) (by linarith)
    refine ⟨insert (Ioc a c) S, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro h₁ hS.good
    · rw [Finset.forall_mem_insert]
      exact ⟨Ioc_subset_Ioc le_rfl cb, fun I hi =>
        (hS.inside I hi).trans (Ioc_subset_Ioc ac le_rfl)⟩
    · rw [Finset.coe_insert, pairwiseDisjoint_insert]
      exact ⟨hS.disj, fun I hi _ =>
        (Ioc_disjoint_Ioc_of_le (le_refl c)).mono le_rfl (hS.inside I hi)⟩
    · rw [Finset.set_biUnion_insert, hu, Ioc_union_Ioc_eq_Ioc ac cb]
    · rw [Finset.forall_mem_insert]
      exact ⟨h₂, hdS⟩

/-- Variation on a lifted interval. -/
def tv (μ : SignedMeasure ℝ) (I : Set ℝ) := μ.totalVariation.real I

theorem tv_nonneg (μ : SignedMeasure ℝ) (I : Set ℝ) : 0 ≤ tv μ I :=
  measureReal_nonneg

theorem abs_le_tv (μ : SignedMeasure ℝ) (hJ : MeasurableSet J) : |μ J| ≤ tv μ J := by
  rw [μ.apply_eq_posPart_real_sub_negPart_real hJ, tv, SignedMeasure.totalVariation,
    measureReal_add_apply, abs_le]
  constructor <;> linarith only
    [show 0 ≤ μ.toJordanDecomposition.posPart.real J from measureReal_nonneg,
     show 0 ≤ μ.toJordanDecomposition.negPart.real J from measureReal_nonneg]

theorem Family.sum_tv (h : Family g J F) (μ : SignedMeasure ℝ) :
    ∑ I ∈ F, tv μ I ≤ tv μ J := by
  have eq := measureReal_biUnion_finset (μ := μ.totalVariation)
    h.disj (fun I hi => (h.good I hi).measurable)
  exact eq.ge.trans (measureReal_mono (iUnion₂_subset fun I hi => h.inside I hi))

private theorem compact_part (μ : Measure ℝ) [IsFiniteMeasure μ] (J : Set ℝ)
    (hJ : MeasurableSet J) {E : Set ℝ} (hE : MeasurableSet E) (hz : μ Eᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ J ∩ E, IsCompact K ∧ μ.real J ≤ μ.real K + ε := by
  obtain ⟨K, hK, hc, he⟩ := (hJ.inter hE).exists_isCompact_lt_add
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨K, hK, hc, ?_⟩
  have hnull : μ (J \ E) = 0 := measure_mono_null (sdiff_subset_compl ..) hz
  have h := measureReal_inter_add_sdiff (μ := μ) (s := J) hE
  rw [measureReal_def (s := J \ E), hnull, ENNReal.toReal_zero, add_zero] at h
  rw [← h]
  have hh := ENNReal.toReal_mono (by finiteness) he.le
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hε.le] at hh

/-- On an interval missing one compact part there is no cancellation
between the two retained parts of the Jordan decomposition. -/
private theorem cell (μ : SignedMeasure ℝ) {P N I : Set ℝ} (hI : MeasurableSet I)
    (hs : Disjoint I P ∨ Disjoint I N) :
    2 * (μ.toJordanDecomposition.posPart.real (I ∩ P) +
      μ.toJordanDecomposition.negPart.real (I ∩ N)) ≤ |μ I| + tv μ I := by
  rw [μ.apply_eq_posPart_real_sub_negPart_real hI, tv, SignedMeasure.totalVariation,
    measureReal_add_apply]
  rcases hs with h | h
  · rw [disjoint_iff_inter_eq_empty.mp h, measureReal_empty]
    linarith only [measureReal_mono (μ := μ.toJordanDecomposition.negPart)
      (inter_subset_left (s := I) (t := N)), neg_le_abs
        (μ.toJordanDecomposition.posPart.real I - μ.toJordanDecomposition.negPart.real I)]
  · rw [disjoint_iff_inter_eq_empty.mp h, measureReal_empty]
    linarith only [measureReal_mono (μ := μ.toJordanDecomposition.posPart)
      (inter_subset_left (s := I) (t := P)), le_abs_self
        (μ.toJordanDecomposition.posPart.real I - μ.toJordanDecomposition.negPart.real I)]

/-- Choose the family before taking a limit in the approximation index.
Only density is needed, even for signed measures with atoms. -/
theorem exists_family (μ : SignedMeasure ℝ) (hg : Dense g) (hJ : Good g J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F, Family g J F ∧ tv μ J ≤ (∑ I ∈ F, |μ I|) + ε := by
  let p := μ.toJordanDecomposition.posPart
  let q := μ.toJordanDecomposition.negPart
  obtain ⟨E, hE, hp, hq⟩ := μ.toJordanDecomposition.mutuallySingular
  obtain ⟨P, hP, hcP, hpP⟩ := compact_part p J hJ.measurable hE.compl
    (by simpa using hp) (show 0 < ε / 4 by positivity)
  obtain ⟨N, hN, hcN, hqN⟩ := compact_part q J hJ.measurable hE hq
    (show 0 < ε / 4 by positivity)
  have dis : Disjoint P N := disjoint_left.mpr fun _ hx hy => (hP hx).2 (hN hy).2
  obtain ⟨d, hd, sep⟩ := dis.exists_thickenings hcP hcN.isClosed
  obtain ⟨S, hS, hu, hf⟩ := partition hg hJ hd
  refine ⟨S, hS, ?_⟩
  have cells (I : Set ℝ) (hi : I ∈ S) : Disjoint I P ∨ Disjoint I N := by
    by_cases h : Disjoint I P
    · exact .inl h
    obtain ⟨x, hx, hxP⟩ := not_disjoint_iff.mp h
    exact .inr (disjoint_left.mpr fun y hy hyN => disjoint_left.mp sep
      (Metric.mem_thickening_iff.mpr ⟨x, hxP, hf I hi y hy x hx⟩)
      (Metric.self_subset_thickening hd N hyN))
  have mass (m : Measure ℝ) [IsFiniteMeasure m] (K : Set ℝ) (hK : K ⊆ J) :
      m.real K ≤ ∑ I ∈ S, m.real (I ∩ K) := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top m _)) (measureReal_biUnion_finset_le S (fun I => I ∩ K))
    intro x hx
    have h := hK hx
    rw [← hu, mem_iUnion₂] at h
    obtain ⟨I, hi, hxi⟩ := h
    exact mem_iUnion₂.mpr ⟨I, hi, hxi, hx⟩
  have tot := Finset.sum_le_sum fun I hi => cell μ (hS.good I hi).measurable (cells I hi)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at tot
  have eq : tv μ J = p.real J + q.real J := measureReal_add_apply
  linarith only [eq, hpP, hqN, tot, hS.sum_tv μ,
    mass p P (hP.trans inter_subset_left), mass q N (hN.trans inter_subset_left)]

theorem tv_eq_sup (μ : SignedMeasure ℝ) (hg : Dense g) (hJ : Good g J) :
    tv μ J = sSup {x : ℝ | ∃ F, Family g J F ∧ x = ∑ I ∈ F, |μ I|} := by
  have upper : ∀ x ∈ {x : ℝ | ∃ F, Family g J F ∧ x = ∑ I ∈ F, |μ I|}, x ≤ tv μ J := by
    rintro _ ⟨S, hS, rfl⟩
    exact (Finset.sum_le_sum fun I hi => abs_le_tv μ (hS.good I hi).measurable).trans
      (hS.sum_tv μ)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨S, hS, hs⟩ := exists_family μ hg hJ hε
    exact hs.trans (add_le_add_left (le_csSup ⟨_, upper⟩ ⟨S, hS, rfl⟩) _)
  · exact csSup_le ⟨0, ∅, ⟨by simp, by simp, by simp⟩, by simp⟩ upper

/-- The two acoustic families, with true denoting w and false denoting z. -/
abbrev Sound := Bool → SignedMeasure ℝ

def V (μ : Sound) (I : Set ℝ) := tv (μ true) I + tv (μ false) I

theorem V_nonneg (μ : Sound) (I : Set ℝ) : 0 ≤ V μ I :=
  add_nonneg (tv_nonneg _ _) (tv_nonneg _ _)

theorem Family.sum_V (h : Family g J F) (μ : Sound) :
    ∑ I ∈ F, V μ I ≤ V μ J := by
  unfold V
  rw [Finset.sum_add_distrib]
  exact add_le_add (h.sum_tv _) (h.sum_tv _)

/-- The coefficient q in (prelim) includes the factor A². The mesh threshold
may depend on the interval, the family, and the requested accuracy. -/
def Prelim (g : Set ℝ) (μ : Sound) (ν : ℕ → Sound) (q : ℝ) : Prop :=
  ∀ I, Good g I → ∀ f : Bool, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    |ν n f I - μ f I| ≤ q * (V (ν n) I + V μ I) + δ

variable {μ : Sound} {ν : ℕ → Sound} {q δ : ℝ}

/-- Keep this finite family fixed as the mesh tends to zero. -/
theorem Prelim.sum (h : Prelim g μ ν q) (hq : 0 ≤ q) (hF : Family g J F)
    (f : Bool) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∑ I ∈ F, |μ f I| ≤ tv (ν n f) J + q * (V (ν n) J + V μ J) + δ := by
  let e := δ / (F.card + 1 : ℝ)
  have he : 0 < e := by unfold e; positivity
  have herr : (F.card : ℝ) * e ≤ δ := by
    have heq : (F.card + 1 : ℝ) * e = δ := mul_div_cancel₀ _ (by positivity)
    linarith only [he, heq]
  have all : ∀ᶠ n in atTop, ∀ I ∈ F,
      |ν n f I - μ f I| ≤ q * (V (ν n) I + V μ I) + e :=
    (eventually_all_finset F).mpr fun I hi => h I (hF.good I hi) f e he
  filter_upwards [all] with n hn
  have each (I : Set ℝ) (hi : I ∈ F) :
      |μ f I| ≤ tv (ν n f) I + q * (V (ν n) I + V μ I) + e := by
    have h₁ := abs_le.mp (hn I hi)
    have h₂ := abs_le.mp (abs_le_tv (ν n f) (hF.good I hi).measurable)
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (add_le_add (hF.sum_tv _) (mul_le_mul_of_nonneg_left
    (add_le_add (hF.sum_V _) (hF.sum_V _)) hq)) herr

theorem Prelim.variation (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hJ : Good g J) (f : Bool) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, tv (μ f) J ≤ tv (ν n f) J + q * (V (ν n) J + V μ J) + δ := by
  obtain ⟨S, hS, hs⟩ := exists_family (μ f) hg hJ (half_pos hδ)
  filter_upwards [h.sum hq hS f (half_pos hδ)] with n hn
  linarith only [hn, hs]

/-- The factor 2 costs exactly the smallness condition 6 q ≤ 1 for
the two preliminary estimates. No convergence of V along the runs is used. -/
theorem Prelim.absorb (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hs : 6 * q ≤ 1) (hJ : Good g J) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, V μ J ≤ 2 * V (ν n) J + δ := by
  have hd : 0 < δ / 3 := by positivity
  filter_upwards [h.variation hg hq hJ true hd, h.variation hg hq hJ false hd] with n hw hz
  have small := mul_le_mul_of_nonneg_right hs (add_nonneg (V_nonneg (ν n) J) (V_nonneg μ J))
  unfold V at *
  linarith only [hw, hz, small]

/-- Both conclusions in Lemma 3.4 with a common additive tolerance. -/
def Sharp (μ ν : Sound) (J : Set ℝ) (k δ : ℝ) : Prop :=
  ∀ f : Bool, |ν f J - μ f J| ≤ k * V ν J + δ ∧
    tv (μ f) J ≤ tv (ν f) J + k * V ν J + δ

theorem Prelim.sharp (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hs : 6 * q ≤ 1) (hJ : Good g J) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Sharp μ (ν n) J (3 * q) δ := by
  unfold Sharp
  rw [eventually_all]
  intro f
  filter_upwards [h.absorb hg hq hs hJ hδ, h J hJ f _ (half_pos hδ),
    h.variation hg hq hJ f (half_pos hδ)] with n ha hn hv
  have he := mul_le_mul_of_nonneg_right hs hδ.le
  have hm := mul_le_mul_of_nonneg_left ha hq
  constructor <;> linarith only [he, hm, hn, hv, hδ]

theorem Prelim.finite (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hs : 6 * q ≤ 1) (hF : ∀ I ∈ F, Good g I) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ I ∈ F, Sharp μ (ν n) I (3 * q) δ :=
  (eventually_all_finset F).mpr fun I hi => h.sharp hg hq hs (hF I hi) hδ

/-- A literal o(1) valid for both signs and both variations at once. -/
theorem Prelim.limits (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hs : 6 * q ≤ 1) (hJ : Good g J) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, 0 ≤ e n ∧ Sharp μ (ν n) J (3*q) (e n) := by
  let loss (n : ℕ) (f : Bool) :=
    max (|ν n f J - μ f J| - 3*q * V (ν n) J)
      (tv (μ f) J - (tv (ν n f) J + 3*q * V (ν n) J))
  let e (n : ℕ) := max 0 (max (loss n true) (loss n false))
  have iff (n : ℕ) (d : ℝ) : e n ≤ d ↔ 0 ≤ d ∧ Sharp μ (ν n) J (3*q) d := by
    simp only [e, loss, max_le_iff, sub_le_iff_le_add', Sharp, Bool.forall_bool]
    tauto
  refine ⟨e, Metric.tendsto_nhds.mpr ?_, fun n => (iff n _).mp le_rfl⟩
  intro ε hε
  filter_upwards [h.sharp hg hq hs hJ (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _ : 0 ≤ e n)]
  exact ((iff n _).mpr ⟨(half_pos hε).le, hn⟩).trans_lt (half_lt_self hε)

theorem Sharp.sound {v : Sound} {k : ℝ} (h : Sharp μ v J k δ) :
    V μ J ≤ V v J + 2*k * V v J + 2*δ := by
  have hw := (h true).2
  have hz := (h false).2
  unfold V at *
  linarith only [hw, hz]

/-- The sound field of Lemma 5.2. The good-point subsequence may be
chosen separately at each good time. An upper bound on its mass suffices. -/
theorem Prelim.sound_of_error (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hs : 6 * q ≤ 1) (hJ : Good g J)
    {r : ℕ → OneStep.Run} {σ : ℕ → ℕ} {a b c t : ℝ}
    (hσ : Tendsto σ atTop atTop) (ha : a ≤ V μ J)
    {error : ℕ → ℝ} (he : Tendsto error atTop (𝓝 0))
    (hv : ∀ᶠ n in atTop, V (ν n) J ≤ (r (σ n)).sound t + error n)
    (hc : 6 * q ≤ c * (OneStep.coarse c * b)^2) :
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
      a ≤ (r n).sound t + c * (OneStep.coarse c * b)^2 * (r n).sound t + δ := by
  intro ε hε
  apply hσ.frequently
  apply Eventually.frequently
  let k := c * (OneStep.coarse c * b)^2
  have vanish : Tendsto (fun n => (1+k)*error n) atTop (𝓝 0) := by
    simpa using he.const_mul (1+k)
  filter_upwards [h.sharp hg hq hs hJ (show 0 < ε / 4 by positivity), hv,
    vanish.eventually_le_const (half_pos hε)] with n hn hnv herr
  have le := mul_le_mul hc hnv (V_nonneg (ν n) J) (by linarith only [hc, hq])
  unfold k at herr
  linarith only [le, hnv, ha, hn.sound, herr]

theorem Prelim.sound (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hs : 6 * q ≤ 1) (hJ : Good g J)
    {r : ℕ → OneStep.Run} {σ : ℕ → ℕ} {a b c t : ℝ}
    (hσ : Tendsto σ atTop atTop) (ha : a ≤ V μ J)
    (hv : ∀ᶠ n in atTop, V (ν n) J ≤ (r (σ n)).sound t)
    (hc : 6 * q ≤ c * (OneStep.coarse c * b)^2) :
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
      a ≤ (r n).sound t + c * (OneStep.coarse c * b)^2 * (r n).sound t + δ := by
  exact h.sound_of_error hg hq hs hJ hσ ha (error := fun _ => 0) tendsto_const_nhds
    (by simpa using hv) hc

theorem Prelim.goodLimit (h : Prelim g μ ν q) (hg : Dense g) (hq : 0 ≤ q)
    (hs : 6 * q ≤ 1) (hJ : Good g J)
    {r : ℕ → OneStep.Run} {σ : ℕ → ℕ} {a k b c t : ℝ} {u : Profile} {err : ℕ → ℝ}
    (hσ : Tendsto σ atTop atTop) (ha : a ≤ V μ J)
    (hv : ∀ᶠ n in atTop, V (ν n) J ≤ (r (σ n)).sound t)
    (hc : 6 * q ≤ c * (OneStep.coarse c * b)^2)
    (approx : ∃ᶠ n in atTop,
      VarLe (entropy ∘ (r n).profile t) ((r n).contacts t + c * ((r n).sound t)^3 + err n))
    (exactContact : ∀ d : ℝ, VarLe (entropy ∘ u) d → k ≤ d + c * a^3) :
    OneStep.GoodLimit r err u a k b c t :=
  ⟨h.sound hg hq hs hJ hσ ha hv hc, approx, exactContact⟩

/-! The fixed entropy approximation. At each step jump m it is enough
to control approximate variation in a small open neighborhood of m. -/

/-- Portmanteau on each closed window followed by continuity at the
singleton. The order of the two eventual quantifiers is essential. -/
theorem small_windows {L : FiniteMeasure ℝ} {Λ : ℕ → FiniteMeasure ℝ} {t D : ℝ}
    (hw : Tendsto Λ atTop (𝓝 L)) (ht : (L : Measure ℝ) {t} = 0) (hD : 0 < D)
    (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      (Λ n : Measure ℝ).real (Icc (t - D*ρ) (t + D*ρ)) < δ := by
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := (L : Measure ℝ))
    ⟨1, one_pos, measure_ne_top _ _⟩ (isClosed_singleton (x := t))
  rw [ht] at hlim
  have scale : Tendsto (fun ρ => D*ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ)))).const_mul D
  filter_upwards [self_mem_nhdsWithin,
    (hlim.comp scale).eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)] with ρ hρ hsmall
  change (L : Measure ℝ) (Metric.cthickening (D*ρ) {t}) < _ at hsmall
  rw [Metric.cthickening_singleton t (mul_nonneg hD.le (le_of_lt hρ)),
    Real.closedBall_eq_Icc] at hsmall
  have hl := FiniteMeasure.limsup_measure_closed_le_of_tendsto hw
    (isClosed_Icc (a := t - D*ρ) (b := t + D*ρ))
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hsmall)] with n hn
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn
  rwa [ENNReal.toReal_ofReal hδ.le] at hh

/-- The front tracking input at one jump of a step function. Λ counts
passages at m plus changes of strength in the period. The time and mass
multipliers can both be enlarged to C. -/
def TrackingAt (ν : ℕ → Sound) (t m : ℝ) : Prop :=
  ∃ (Λ : ℕ → FiniteMeasure ℝ) (L : FiniteMeasure ℝ) (C : ℝ) (e : ℕ → ℝ),
    Tendsto Λ atTop (𝓝 L) ∧ (L : Measure ℝ) {t} = 0 ∧ 0 < C ∧
    Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      V (ν n) (Ioo (m-ρ) (m+ρ)) ≤
        C * (Λ n : Measure ℝ).real (Icc (t-C*ρ) (t+C*ρ)) + e n

variable {t m c A : ℝ} {e : ℕ → ℝ}

theorem TrackingAt.small (h : TrackingAt ν t m) (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, V (ν n) (Ioo (m-ρ) (m+ρ)) < δ := by
  obtain ⟨Λ, L, C, err, hw, ht, hc, he, hbound⟩ := h
  filter_upwards [hbound, small_windows hw ht hc (show 0 < δ / 2 / C by positivity)]
    with ρ hρ hs
  filter_upwards [hρ, hs, he.eventually_lt_const (half_pos hδ)] with n hn hs' he'
  linarith only [hn, (lt_div_iff₀ hc).mp hs', he']

theorem V_mono (μ : Sound) {I J : Set ℝ} (h : I ⊆ J) : V μ I ≤ V μ J :=
  add_le_add (measureReal_mono h) (measureReal_mono h)

/-- Use right-continuous pressure and left entropy in the jump integrals.
Compare the pressure at m to the pressure a little to the right at a good
point. This avoids requiring a separate lower semicontinuity result for
the exact pressure variation on the deleted intervals. -/
theorem TrackingAt.pressure (h : TrackingAt ν t m) (hg : Dense g)
    {p : ℝ → ℝ} {p' : ℕ → ℝ → ℝ}
    (hr : ContinuousWithinAt p (Ici m) m)
    (hp : ∀ x ∈ g, Tendsto (fun n => p' n x) atTop (𝓝 (p x)))
    (hc : 0 < c) (he : Tendsto e atTop (𝓝 0))
    (osc : ∀ᶠ n in atTop, ∀ y, m < y → y - m ≤ 1 →
      |p' n y - p' n m| ≤ c * V (ν n) (Ioc m y) + e n) :
    Tendsto (fun n => p' n m) atTop (𝓝 (p m)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨ρ, hρ, hs⟩ := ((show ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ from self_mem_nhdsWithin).and
    (h.small (show 0 < ε / 4 / c by positivity))).exists
  have close : ∀ᶠ y in 𝓝[>] m, dist (p y) (p m) < ε / 4 :=
    Metric.tendsto_nhds.mp (hr.mono Ioi_subset_Ici_self) _ hd
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((close.and (Ioo_mem_nhdsGT (show m < m+ρ by linarith))).and
      (Ioo_mem_nhdsGT (show m < m+1 by linarith)))
  obtain ⟨y, hy, hyu⟩ := hg.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hu)
  obtain ⟨⟨hy₁, -, hy₂⟩, -, hy₃⟩ := hu' hyu
  have incl : Ioc m y ⊆ Ioo (m-ρ) (m+ρ) :=
    fun _ hx => ⟨by linarith [hx.1], hx.2.trans_lt hy₂⟩
  filter_upwards [osc, he.eventually_lt_const hd, hs, Metric.tendsto_nhds.mp (hp y hy) _ hd]
    with n hn he' hs' hn'
  have b := hn y hyu.1 (by linarith)
  have b' := (lt_div_iff₀ hc).mp ((V_mono (ν n) incl).trans_lt hs')
  change dist (p y) (p m) < ε / 4 at hy₁
  rw [Real.dist_eq, abs_lt] at hy₁ hn' ⊢
  constructor <;> linarith only [hy₁.1, hy₁.2, hn'.1, hn'.2, (abs_le.mp b).1,
    (abs_le.mp b).2, he', b']

/-- A left-continuous step approximation to the initial entropy. The
value at a cut belongs to the preceding interval. -/
structure Frozen where
  S : ℝ → ℝ
  cuts : Finset ℝ
  flat : ∀ x y : ℝ, x < y → (∀ m ∈ cuts, m ∉ Ioo x y) →
    ∀ z ∈ Ioc x y, S z = S y

/-- Split at the actual interior cuts, in any order. The predicate on
endpoints need only hold on the cuts and at the two outer endpoints. -/
private theorem Frozen.split (s : Frozen) (P : ℝ → Prop) (Q : ℝ → ℝ → Prop)
    (cuts : ∀ m ∈ s.cuts, P m)
    (piece : ∀ x y : ℝ, x < y → y - x ≤ 1 → P x → P y →
      (∀ z ∈ Ioc x y, s.S z = s.S y) → Q x y)
    (join : ∀ x m y : ℝ, x < m → m < y → Q x m → Q m y → Q x y)
    {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 1) (ha : P a) (hb : P b) : Q a b := by
  suffices aux : ∀ T : Finset ℝ, ∀ x y : ℝ, x < y → y - x ≤ 1 → P x → P y →
      (∀ z ∈ s.cuts, z ∈ Ioo x y → z ∈ T) → Q x y from
    aux s.cuts a b hab hlen ha hb (fun _ hz _ => hz)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro x y hxy hl hx hy incl
    exact piece x y hxy hl hx hy (s.flat x y hxy fun z hz hz' =>
      Finset.notMem_empty _ (incl z hz hz'))
  | @insert m T _ ih =>
    intro x y hxy hl hx hy incl
    have sub (z : ℝ) (hz : z ∈ s.cuts) (hi : z ∈ Ioo x y) (hne : z ≠ m) : z ∈ T :=
      (Finset.mem_insert.mp (incl z hz hi)).resolve_left hne
    by_cases hm : m ∈ s.cuts ∧ m ∈ Ioo x y
    · obtain ⟨hcut, hxm, hmy⟩ := hm
      have hp := cuts m hcut
      apply join x m y hxm hmy
      · exact ih x m hxm (by linarith) hx hp fun z hz hi =>
          sub z hz ⟨hi.1, hi.2.trans hmy⟩ hi.2.ne
      · exact ih m y hmy (by linarith) hp hy fun z hz hi =>
          sub z hz ⟨hxm.trans hi.1, hi.2⟩ hi.1.ne'
    · exact ih x y hxy hl hx hy fun z hz hi => sub z hz hi fun he =>
        hm (he ▸ And.intro hz hi)

/-- A pressure integral is written against a positive control measure W
(e.g. pressure variation). The density includes the orientation of dp and
the secant of φ across an atom. S supplies the left entropy trace. -/
structure Slice where
  u : ℝ → ℝ
  p : ℝ → ℝ
  S : ℝ → ℝ
  W : Measure ℝ
  [finite : IsFiniteMeasure W]
  density : ℝ → ℝ → ℝ

attribute [instance] Slice.finite

def Slice.integrand (v : Slice) (S : ℝ → ℝ) (x : ℝ) := v.density x (S x)
def Slice.integral (v : Slice) (S : ℝ → ℝ) (I : Set ℝ) :=
  ∫ x in I, v.integrand S x ∂v.W

/-- The constant entropy BV chain rule and pointwise dependence of
the pressure coefficient on entropy. -/
structure Primitive (v : Slice) (φ : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  actual : Integrable (v.integrand v.S) v.W
  constant : ∀ r : ℝ, Integrable (fun x => v.density x r) v.W
  chain : ∀ r x y : ℝ, x < y → y - x ≤ 1 →
    (∫ z in Ioc x y, v.density z r ∂v.W) = φ (v.p y) r - φ (v.p x) r
  lip : ∀ x r : ℝ, |v.density x (v.S x) - v.density x r| ≤ c * |v.S x - r|

variable {v : Slice} {w : ℕ → Slice} {φ : ℝ → ℝ → ℝ}

theorem Primitive.integrable (h : Primitive v φ c) (s : Frozen)
    {a b : ℝ} (hab : a < b) (hl : b - a ≤ 1) :
    IntegrableOn (v.integrand s.S) (Ioc a b) v.W := by
  apply s.split (fun _ => True) (fun x y => IntegrableOn (v.integrand s.S) (Ioc x y) v.W)
    (fun _ _ => trivial) _ _ hab hl trivial trivial
  · intro x y _ _ _ _ hs
    exact (h.constant (s.S y)).integrableOn.congr_fun
      (fun z hz => congrArg (v.density z) (hs z hz).symm) measurableSet_Ioc
  · intro x m y hx hy h₁ h₂
    rw [← Ioc_union_Ioc_eq_Ioc hx.le hy.le]
    exact h₁.union h₂

theorem Primitive.piece (h : Primitive v φ c) (s : Frozen) {a b : ℝ}
    (hab : a < b) (hl : b - a ≤ 1) (hs : ∀ z ∈ Ioc a b, s.S z = s.S b) :
    v.integral s.S (Ioc a b) = φ (v.p b) (s.S b) - φ (v.p a) (s.S b) := by
  rw [← h.chain _ _ _ hab hl]
  exact setIntegral_congr_fun measurableSet_Ioc fun z hz => congrArg (v.density z) (hs z hz)

private theorem Primitive.add (h : Primitive v φ c) (s : Frozen) {x m y : ℝ}
    (hx : x < m) (hy : m < y) (hl : y - x ≤ 1) :
    v.integral s.S (Ioc x y) = v.integral s.S (Ioc x m) + v.integral s.S (Ioc m y) := by
  unfold Slice.integral
  rw [← Ioc_union_Ioc_eq_Ioc hx.le hy.le]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (h.integrable s hx (by linarith)) (h.integrable s hy (by linarith))

/-- Convergence for fixed j follows from endpoint convergence, including
the cut points. No uniformity in j is needed. -/
theorem Frozen.tendsto (s : Frozen) (h : Primitive v φ c)
    (hn : ∀ᶠ n in atTop, Primitive (w n) φ c)
    (hc : ∀ x r, ContinuousAt (fun z => φ z r) (v.p x))
    (hJ : Good g J) (hp : ∀ x ∈ g, Tendsto (fun n => (w n).p x) atTop (𝓝 (v.p x)))
    (hj : ∀ x ∈ s.cuts, Tendsto (fun n => (w n).p x) atTop (𝓝 (v.p x))) :
    Tendsto (fun n => (w n).integral s.S J) atTop (𝓝 (v.integral s.S J)) := by
  obtain ⟨a, ha, b, hb, hl, rfl⟩ := hJ
  by_cases hab : a < b
  · let P (x : ℝ) := Tendsto (fun n => (w n).p x) atTop (𝓝 (v.p x))
    let Q (x y : ℝ) := y - x ≤ 1 →
      Tendsto (fun n => (w n).integral s.S (Ioc x y)) atTop (𝓝 (v.integral s.S (Ioc x y)))
    refine s.split P Q hj ?_ ?_ hab hl (hp a ha) (hp b hb) hl
    · intro x y hxy hlen hx hy hs _
      rw [h.piece s hxy hlen hs]
      exact (((hc y (s.S y)).tendsto.comp hy).sub
        ((hc x (s.S y)).tendsto.comp hx)).congr' (hn.mono fun n h' =>
          (h'.piece s hxy hlen hs).symm)
    · intro x m y hxm hmy h₁ h₂ hlen
      rw [h.add s hxm hmy hlen]
      exact ((h₁ (by linarith)).add (h₂ (by linarith))).congr'
        (hn.mono fun n h' => (h'.add s hxm hmy hlen).symm)
  · simp [Ioc_eq_empty hab, Slice.integral]

/-- Cost of freezing the entropy against the control measure. -/
theorem Primitive.replace (h : Primitive v φ c) (hc : 0 ≤ c) (s : Frozen)
    (hJ : Good g J) {d : ℝ} (hs : ∀ x, |v.S x - s.S x| ≤ d) :
    |v.integral v.S J - v.integral s.S J| ≤ c * d * v.W.real J := by
  obtain ⟨a, _, b, _, hl, rfl⟩ := hJ
  by_cases hab : a < b
  · unfold Slice.integral
    rw [← integral_sub h.actual.integrableOn (h.integrable s hab hl)]
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top v.W _) ?_
    intro x _
    rw [Real.norm_eq_abs]
    exact (h.lip _ _).trans (mul_le_mul_of_nonneg_left (hs _) hc)
  · simp [Ioc_eq_empty hab, Slice.integral]

/-! Comparison with velocity and the pressure integral at a single time. -/

/-- Separate spatial estimates for a slice, with error zero for the
exact solution. The two wave identities use the sum and the difference,
before extracting either signed family. -/
structure Comparison (v : Slice) (μ : Sound) (φ : ℝ → ℝ → ℝ) (c A err : ℝ) : Prop where
  primitive : Primitive v φ c
  oscillation : ∀ x y : ℝ, x < y → y - x ≤ 1 → |v.p y - v.p x| ≤ v.W.real (Ioc x y)
  mass : ∀ x y : ℝ, x < y → y - x ≤ 1 → v.W.real (Ioc x y) ≤ c * V μ (Ioc x y) + err
  sum : ∀ x y : ℝ, x < y → y - x ≤ 1 →
    |μ true (Ioc x y) + μ false (Ioc x y) - (v.u y - v.u x)| ≤ err
  diff : ∀ x y : ℝ, x < y → y - x ≤ 1 →
    |μ true (Ioc x y) - μ false (Ioc x y) - v.integral v.S (Ioc x y)| ≤
      c * A^2 * V μ (Ioc x y) + err

/-- Explicit coefficient per signed family after dividing by two. -/
def factor (c A : ℝ) := (c + c^3) * A^2 / 2

theorem factor_nonneg (hc : 0 ≤ c) (A : ℝ) : 0 ≤ factor c A := by
  unfold factor
  positivity

private def remainder (c M r err : ℝ) :=
  (1 + c^2) * err + c * (r + err) * M

/-- The O(A³) displacement of entropy is paid for with A² times the
local sound mass. Only the vanishing terms use an interval-wide cap M. -/
private theorem Comparison.frozen {a b err M r : ℝ}
    (h : Comparison v μ φ c A err)
    (hc : 0 ≤ c) (ha : 0 ≤ A) (ha' : A ≤ 1) (he : 0 ≤ err) (hr : 0 ≤ r)
    (hab : a < b) (hl : b - a ≤ 1)
    (hM : v.W.real (Ioc a b) ≤ M) (s : Frozen)
    (hs : ∀ x, |v.S x - s.S x| ≤ c*A^3 + (r + err)) :
    |μ true (Ioc a b) - μ false (Ioc a b) - v.integral s.S (Ioc a b)| ≤
      2 * factor c A * V μ (Ioc a b) + remainder c M r err := by
  have good : Good univ (Ioc a b) := ⟨a, trivial, b, trivial, hl, rfl⟩
  have cost := h.primitive.replace hc s good hs
  have h₁ := mul_le_mul_of_nonneg_left (h.mass a b hab hl) (show 0 ≤ c^2*A^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hM (show 0 ≤ c*(r+err) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha ha' (by decide : 2 ≤ 3))
    (mul_nonneg (pow_nonneg hc 3) (V_nonneg μ (Ioc a b)))
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_one₀ ha ha' (n := 3))
    (mul_nonneg (sq_nonneg c) he)
  have d := h.diff a b hab hl
  unfold factor remainder
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, h₃, h₄, (abs_le.mp d).1, (abs_le.mp d).2,
    (abs_le.mp cost).1, (abs_le.mp cost).2]

/-- Recover both signed families with the same error. -/
private theorem recover {x y u z x' y' u' z' d d' err : ℝ}
    (h₁ : |x+y-u| ≤ 0) (h₂ : |x-y-z| ≤ d)
    (h₃ : |x'+y'-u'| ≤ err) (h₄ : |x'-y'-z'| ≤ d') :
    2 * |x'-x| ≤ d + d' + err + |u'-u| + |z'-z| ∧
    2 * |y'-y| ≤ d + d' + err + |u'-u| + |z'-z| := by
  rw [abs_le] at h₁ h₂ h₃ h₄
  have hu := abs_le.mp (le_refl |u'-u|)
  have hz := abs_le.mp (le_refl |z'-z|)
  constructor <;> rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, abs_le] <;>
    constructor <;> linarith

/-- The data before (prelim). S₀ is the entropy used at restart, and
the one error envelope can dominate both sampling and front errors. -/
structure GoodTime (g : Set ℝ) (t c A : ℝ) (φ : ℝ → ℝ → ℝ)
    (v : Slice) (w : ℕ → Slice) (μ : Sound) (ν : ℕ → Sound)
    (S₀ : ℝ → ℝ) (s : ℕ → Frozen) (e : ℕ → ℝ) : Prop where
  dense : Dense g
  positive : 0 < c
  scale : A ∈ Icc 0 1
  vanish : Tendsto e atTop (𝓝 0)
  nonneg : ∀ᶠ n in atTop, 0 ≤ e n
  exactSlice : Comparison v μ φ c A 0
  runs : ∀ᶠ n in atTop, Comparison (w n) (ν n) φ c A (e n)
  bounded : ∀ J, Good g J → ∃ B : ℝ, ∀ᶠ n in atTop, V (ν n) J ≤ B
  velocity : ∀ x ∈ g, Tendsto (fun n => (w n).u x) atTop (𝓝 (v.u x))
  pressure : ∀ x ∈ g, Tendsto (fun n => (w n).p x) atTop (𝓝 (v.p x))
  right : ∀ x, ContinuousWithinAt v.p (Ici x) x
  continuous : ∀ x r, ContinuousAt (fun z => φ z r) (v.p x)
  entropy : ∀ x ∈ g, Tendsto (fun n => (w n).S x) atTop (𝓝 (v.S x))
  left : ∀ x, ContinuousWithinAt (fun y => v.S y - S₀ y) (Iic x) x
  drift : ∀ᶠ n in atTop, ∀ x, |(w n).S x - S₀ x| ≤ c*A^3 + e n
  step : ∀ (j : ℕ) x, |S₀ x - (s j).S x| ≤ 1 / ((j : ℝ) + 1)
  track : ∀ j, ∀ m ∈ (s j).cuts, TrackingAt ν t m

variable {s : ℕ → Frozen} {S₀ : ℝ → ℝ}

namespace GoodTime

variable (h : GoodTime g t c A φ v w μ ν S₀ s e)
include h

/-- Uniform drift on the left traces in the limit follows from convergence
at good points and left continuity of the entropy representatives. -/
theorem exact_drift (x : ℝ) : |v.S x - S₀ x| ≤ c*A^3 := by
  have onGood (y : ℝ) (hy : y ∈ g) : |v.S y - S₀ y| ≤ c*A^3 := by
    have lim := tendsto_const_nhds (x := c*A^3) |>.add h.vanish
    rw [add_zero] at lim
    exact le_of_tendsto_of_tendsto ((h.entropy y hy).sub_const _).abs lim
      (h.drift.mono fun n hn => hn y)
  by_contra! bad
  have lim : Tendsto (fun y => |v.S y - S₀ y|) (𝓝[<] x) (𝓝 |v.S x - S₀ x|) :=
    (h.left x |>.mono Iio_subset_Iic_self).tendsto.abs
  obtain ⟨a, ha, hi⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (lim.eventually_const_lt bad)
  obtain ⟨y, hy, hy'⟩ := h.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ha)
  exact (onGood y hy).not_gt (hi hy')

theorem fixed (j : ℕ) (hJ : Good g J) :
    Tendsto (fun n => (w n).integral (s j).S J) atTop (𝓝 (v.integral (s j).S J)) := by
  refine (s j).tendsto h.exactSlice.primitive (h.runs.mono fun n hn => hn.primitive)
    h.continuous hJ h.pressure ?_
  intro m hm
  apply (h.track j m hm).pressure h.dense (h.right m) h.pressure h.positive h.vanish
  filter_upwards [h.runs] with n hn
  exact fun y hy hl => (hn.oscillation m y hy hl).trans (hn.mass m y hy hl)


/-- (prelim), including the order of limits. Choose the step accuracy
using an interval-wide bound, then hold the step fixed as n tends to
infinity. There is no diagonal convergence assumption on the integrals. -/
theorem prelim : Prelim g μ ν (factor c A) := by
  intro J hJ f δ hδ
  obtain ⟨B, hB⟩ := h.bounded J hJ
  let M := max (v.W.real J) (c*B + 1)
  have stepLim : Tendsto (fun j : ℕ =>
      2 * (c * (1 / ((j : ℝ) + 1)) * M)) atTop (𝓝 0) := by
    simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).const_mul c).mul_const M).const_mul 2
  obtain ⟨j, hj⟩ := (stepLim.eventually_lt_const (show 0 < 2 * δ by positivity)).exists
  let r := 1 / ((j : ℝ) + 1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hint := h.fixed j hJ
  obtain ⟨a, ha, b, hb, hl, rfl⟩ := hJ
  by_cases hab : a < b
  case neg =>
    exact Eventually.of_forall fun n => by
      simpa [Ioc_eq_empty hab, V, tv] using hδ.le
  have hu := (h.velocity b hb).sub (h.velocity a ha)
  have hrem : Tendsto (fun n => remainder c M r (e n)) atTop (𝓝 (remainder c M r 0)) :=
    (h.vanish.const_mul _).add (((h.vanish.const_add r).const_mul c).mul_const M)
  have lim := ((((hrem.const_add (remainder c M r 0)).add h.vanish).add
    (hu.sub_const (v.u b - v.u a)).abs).add
      (hint.sub_const (v.integral (s j).S (Ioc a b))).abs)
  have small : remainder c M r 0 + remainder c M r 0 + 0 +
      |v.u b - v.u a - (v.u b - v.u a)| +
      |v.integral (s j).S (Ioc a b) - v.integral (s j).S (Ioc a b)| < 2 * δ := by
    simpa [remainder, two_mul, r] using hj
  have bound (x : ℝ) : |v.S x - (s j).S x| ≤ c*A^3 + (r + 0) := by
    rw [add_zero]
    exact (abs_sub_le _ (S₀ x) _).trans (add_le_add (h.exact_drift x) (h.step j x))
  have d := h.exactSlice.frozen h.positive.le h.scale.1 h.scale.2 le_rfl hr hab hl
    (le_max_left _ (c*B + 1)) (s j) bound
  filter_upwards [h.runs, h.nonneg, h.drift, hB, h.vanish.eventually_le_const zero_lt_one,
    lim.eventually_lt_const small] with n hn he hdr hnB he' herr
  have mass : (w n).W.real (Ioc a b) ≤ M :=
    (hn.mass a b hab hl).trans ((add_le_add (mul_le_mul_of_nonneg_left hnB h.positive.le)
      he').trans (le_max_right _ _))
  have bound' (x : ℝ) : |(w n).S x - (s j).S x| ≤ c*A^3 + (r + e n) := by
    refine (abs_sub_le _ (S₀ x) _).trans ?_
    have step : |S₀ x - (s j).S x| ≤ r := h.step j x
    linarith only [step, hdr x]
  have d' := hn.frozen h.positive.le h.scale.1 h.scale.2 he hr hab hl mass (s j) bound'
  have both := recover (h.exactSlice.sum a b hab hl) d (hn.sum a b hab hl) d'
  cases f with
  | false => linarith only [both.2, herr]
  | true => linarith only [both.1, herr]

/-- Lemma 3.4 from the separate one-time spatial and tracking hypotheses. -/
theorem limits (hs : 6 * factor c A ≤ 1) (hJ : Good g J) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n, 0 ≤ err n ∧ Sharp μ (ν n) J (3 * factor c A) (err n) :=
  h.prelim.limits h.dense (factor_nonneg h.positive.le A) hs hJ

/-- Lemma 5.2, with A bounded by the coarse sound estimate and C
chosen large enough for the two families. Any convention for the
nonphysical waves with a vanishing total discrepancy is allowed. -/
theorem sound (hs : 6 * factor c A ≤ 1) (hJ : Good g J)
    {r : ℕ → OneStep.Run} {σ : ℕ → ℕ} {a b C : ℝ}
    (hσ : Tendsto σ atTop atTop) (ha : a ≤ V μ J)
    (hv : ∀ᶠ n in atTop, V (ν n) J ≤ (r (σ n)).sound t + e n)
    (hc : 3 * (c + c^3) ≤ C) (hA : A ≤ OneStep.coarse C * b) :
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
      a ≤ (r n).sound t + C * (OneStep.coarse C * b)^2 * (r n).sound t + δ := by
  apply h.prelim.sound_of_error h.dense (factor_nonneg h.positive.le A) hs hJ hσ ha h.vanish hv
  have hp := h.positive
  have hC : 0 ≤ C := (by positivity : 0 ≤ 3*(c+c^3)).trans hc
  have le := mul_le_mul hc (pow_le_pow_left₀ h.scale.1 hA 2) (sq_nonneg _) hC
  unfold factor
  linarith only [le]

end GoodTime

/-! Sufficient inputs for the separate front estimates in GoodTime. -/

/-- Estimate entropy drift by comparing the two profiles directly.
Here D is the change from the sampled initial entropy. A representative
in the unit period exists both for periodic data and their constant
extensions from that period. -/
theorem drift_of_mean {S Sinit S₀ : ℝ → ℝ} {d b r : ℝ}
    (sample : ∀ x, |Sinit x - S₀ x| ≤ r)
    (rep : ∀ x, ∃ y ∈ Icc (0 : ℝ) 1, S x - Sinit x = S y - Sinit y)
    (variation : VarLe (fun x => S x - Sinit x) d)
    (integrable : IntervalIntegrable (fun x => S x - Sinit x) volume 0 1)
    (mean : |∫ x in (0 : ℝ)..1, S x - Sinit x| ≤ b) (x : ℝ) :
    |S x - S₀ x| ≤ d + b + r := by
  let D (y : ℝ) := S y - Sinit y
  obtain ⟨z, hz, hx⟩ := rep x
  have centered : ‖∫ y in (0 : ℝ)..1, D x - D y‖ ≤ d * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le zero_le_one] at hy
    rw [← dist_eq_norm, show D x = D z from hx, ← ENNReal.ofReal_le_ofReal_iff variation.1,
      ← edist_dist]
    exact (eVariationOn.edist_le D hz (Ioc_subset_Icc_self hy)).trans variation.2
  rw [intervalIntegral.integral_sub intervalIntegrable_const integrable,
    intervalIntegral.integral_const, sub_zero, one_smul, abs_one, mul_one, Real.norm_eq_abs]
    at centered
  refine (abs_sub_le _ (Sinit x) _).trans (add_le_add ?_ (sample x))
  have triangle := abs_sub_le (D x) (∫ y in (0 : ℝ)..1, D y) 0
  rw [sub_zero, sub_zero] at triangle
  exact triangle.trans (add_le_add centered mean)

/-- Sum a cubic shock defect against the local absolute sound strength.
The index may run over all atoms, including infinitely many exact shocks.
The nonphysical residual is kept separate. -/
theorem cubic_defect {ι : Type*} {σ defect : ι → ℝ} {mass residual err : ℝ}
    (hc : 0 ≤ c) (size : ∀ i, |σ i| ≤ A)
    (localBound : ∀ i, |defect i| ≤ c * |σ i|^3)
    (budget : ∀ F : Finset ι, ∑ i ∈ F, |σ i| ≤ mass)
    (sum : HasSum defect residual) {gap : ℝ} (hgap : |gap - residual| ≤ err) :
    |gap| ≤ c * A^2 * mass + err := by
  have est (F : Finset ι) : |∑ i ∈ F, defect i| ≤ c * A^2 * mass := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget F) (by positivity : 0 ≤ c*A^2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine (localBound i).trans ?_
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (size i) 2) hc) (abs_nonneg _)
  have main : |residual| ≤ c * A^2 * mass :=
    le_of_tendsto sum.abs (Eventually.of_forall est)
  have tri := abs_sub_le gap residual 0
  rw [sub_zero, sub_zero] at tri
  linarith only [tri, hgap, main]

/-- Follow one or more groups, processing events in the tracing direction
of each group. At a passage the mass hit leaves the group. At an
interaction, the group contains at most the whole incoming mass, and
if it participates, it follows all continuations. In backward tracing
before and after exchange their physical roles. -/
structure Following where
  last : ℕ
  G : ℕ → ℝ
  hit : ℕ → ℝ
  before : ℕ → ℝ
  after : ℕ → ℝ
  keptIn : ℕ → ℝ
  keptOut : ℕ → ℝ
  balance : ∀ i < last, G i - G (i+1) = hit i + keptIn i - keptOut i
  subset : ∀ i < last, keptIn i ≤ before i
  continueAll : ∀ i < last, keptIn i ≤ keptOut i ∨ after i ≤ keptOut i
  finished : G last = 0

namespace Following

def passages (p : Following) := ∑ i ∈ Finset.range p.last, p.hit i
def changes (p : Following) := ∑ i ∈ Finset.range p.last, |p.before i - p.after i|

theorem bound (p : Following) : p.G 0 ≤ p.passages + p.changes := by
  have localLoss (i : ℕ) (hi : i ∈ Finset.range p.last) :
      p.G i - p.G (i+1) ≤ p.hit i + |p.before i - p.after i| := by
    have hi' := Finset.mem_range.mp hi
    rw [p.balance i hi']
    rcases p.continueAll i hi' with h | h
    · linarith only [h, abs_nonneg (p.before i - p.after i)]
    · linarith only [h, p.subset i hi', le_abs_self (p.before i - p.after i)]
  have h := Finset.sum_le_sum localLoss
  rw [Finset.sum_range_sub' p.G, p.finished, sub_zero, Finset.sum_add_distrib] at h
  exact h

end Following

/-- The geometric input now consists of tracing to completion inside
the speed window and charging the events to the two time measures. -/
theorem TrackingAt.of_following {Λm Λstar : ℕ → FiniteMeasure ℝ} {L Lstar : FiniteMeasure ℝ}
    (hm : Tendsto Λm atTop (𝓝 L)) (hs : Tendsto Λstar atTop (𝓝 Lstar))
    (ht : (L : Measure ℝ) {t} = 0) (ht' : (Lstar : Measure ℝ) {t} = 0)
    (hc : 0 < c) (he : Tendsto e atTop (𝓝 0))
    (run : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      ∃ p : Following, V (ν n) (Ioo (m-ρ) (m+ρ)) ≤ p.G 0 + e n ∧
        p.passages ≤ c * (Λm n : Measure ℝ).real (Icc (t-c*ρ) (t+c*ρ)) ∧
        p.changes ≤ c * (Λstar n : Measure ℝ).real (Icc (t-c*ρ) (t+c*ρ))) :
    TrackingAt ν t m := by
  refine ⟨fun n => Λm n + Λstar n, L + Lstar, c, e, hm.add hs, ?_, hc, he, ?_⟩
  · rw [FiniteMeasure.toMeasure_add, add_apply, ht, ht', add_zero]
  · filter_upwards [run] with ρ hr
    filter_upwards [hr] with n hn
    obtain ⟨p, h₁, h₂, h₃⟩ := hn
    rw [FiniteMeasure.toMeasure_add, measureReal_add_apply, mul_add]
    exact h₁.trans (add_le_add_left (p.bound.trans (add_le_add h₂ h₃)) _)

/-- Uniform step approximation on a lifted unit period with constant
extensions. At each point use left continuity and the right limit
separately. From a finite subcover keep the centres and right endpoints
as cuts, then sample at the next cut, including the cut itself. -/
theorem Frozen.exists_close (S : ℝ → ℝ)
    (bv : BoundedVariationOn S univ) (left : ∀ x, ContinuousWithinAt S (Iic x) x)
    (before : ∀ x ≤ 0, S x = S 0) (after : ∀ x ≥ 1, S x = S 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Frozen, ∀ x, |S x - f.S x| ≤ ε := by
  classical
  have around (x : ℝ) :
      ∃ a b : ℝ, a < x ∧ x < b ∧
        (∀ y ∈ Ioc a x, dist (S y) (S x) < ε / 2) ∧
        (∀ y ∈ Ioc x b, dist (S y) (S.rightLim x) < ε / 2) := by
    have l := Metric.tendsto_nhds.mp (left x |>.mono Iio_subset_Iic_self).tendsto _ (half_pos hε)
    have r := Metric.tendsto_nhds.mp (bv.tendsto_rightLim x) _ (half_pos hε)
    obtain ⟨a, ha, h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp l
    obtain ⟨b, hb, h₂⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp r
    refine ⟨a, b, ha, hb, ?_, fun y hy => h₂ hy⟩
    rintro y ⟨hy, hy'⟩
    rcases hy'.eq_or_lt with rfl | hyx
    · simpa using half_pos hε
    · exact h₁ ⟨hy, hyx⟩
  choose a b ha hb hl hr using around
  obtain ⟨T, _, cover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun x => Ioo (a x) (b x)) (fun x _ => Ioo_mem_nhds (ha x) (hb x))
  let K := insert 0 (T ∪ T.image b)
  let pick (F : Finset ℝ) := if h : F.Nonempty then F.min' h else 1
  let nextCut (x : ℝ) := pick (K.filter (x ≤ ·))
  have between (x y : ℝ) (hy : y ∈ K) (hxy : x ≤ y) :
      x ≤ nextCut x ∧ nextCut x ≤ y := by
    have hm : y ∈ K.filter (x ≤ ·) := Finset.mem_filter.mpr ⟨hy, hxy⟩
    have hne : (K.filter (x ≤ ·)).Nonempty := ⟨y, hm⟩
    unfold nextCut pick
    rw [dite_eq_left hne]
    exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, Finset.min'_le _ y hm⟩
  have flat (x y : ℝ) (_ : x < y) (hc : ∀ z ∈ K, z ∉ Ioo x y) (u : ℝ) (hu : u ∈ Ioc x y) :
      S (nextCut u) = S (nextCut y) := by
    have heq : K.filter (u ≤ ·) = K.filter (y ≤ ·) := by
      apply Finset.filter_congr
      intro z hz
      exact ⟨fun huz => le_of_not_gt fun hzy => hc z hz ⟨hu.1.trans_le huz, hzy⟩,
        fun hyz => hu.2.trans hyz⟩
    unfold nextCut
    rw [heq]
  refine ⟨⟨S ∘ nextCut, K, flat⟩, ?_⟩
  intro y
  change |S y - S (nextCut y)| ≤ ε
  by_cases hy : y ≤ 0
  · rw [before y hy, before _ (between y 0 (Finset.mem_insert_self ..) hy).2,
      sub_self, abs_zero]
    exact hε.le
  by_cases hy' : 1 ≤ y
  · have hh : 1 ≤ nextCut y := by
      unfold nextCut pick
      split
      next h => exact hy'.trans (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      next => exact le_rfl
    rw [after y hy', after _ hh, sub_self, abs_zero]
    exact hε.le
  obtain ⟨x, hx, hxy, hyb⟩ := mem_iUnion₂.mp (cover ⟨(not_le.mp hy).le, (not_le.mp hy').le⟩)
  have close (z : ℝ) (h₁ : dist (S y) z < ε/2) (h₂ : dist (S (nextCut y)) z < ε/2) :
      |S y - S (nextCut y)| ≤ ε := by
    rw [← Real.dist_eq]
    exact (dist_triangle_right _ _ z).trans ((add_le_add h₁.le h₂.le).trans_eq (add_halves _))
  rcases le_or_gt y x with h | h
  · have hx' : x ∈ K := Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    obtain ⟨hu, hv⟩ := between y x hx' h
    exact close _ (hl x y ⟨hxy, h⟩) (hl x _ ⟨hxy.trans_le hu, hv⟩)
  · have hb' : b x ∈ K := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem b hx))
    obtain ⟨hu, hv⟩ := between y (b x) hb' hyb.le
    exact close _ (hr x y ⟨h, hyb.le⟩) (hr x _ ⟨h.trans_le hu, hv⟩)

theorem Frozen.sequence (S : ℝ → ℝ)
    (bv : BoundedVariationOn S univ) (left : ∀ x, ContinuousWithinAt S (Iic x) x)
    (before : ∀ x ≤ 0, S x = S 0) (after : ∀ x ≥ 1, S x = S 1) :
    ∃ s : ℕ → Frozen, ∀ (j : ℕ) x, |S x - (s j).S x| ≤ 1 / ((j : ℝ) + 1) := by
  choose s hs using fun j : ℕ => Frozen.exists_close S bv left before after
    (show 0 < 1 / ((j : ℝ) + 1) by positivity)
  exact ⟨s, hs⟩

/-! Choice of a common subsequence for the time measures. -/

/-- The jump set of the chosen approximants is countable. -/
theorem Frozen.countable_cuts (s : ℕ → Frozen) :
    (⋃ j, ((s j).cuts : Set ℝ)).Countable :=
  countable_iUnion fun j => (s j).cuts.countable_toSet

/-- A finite measure on the time axis has no atom at almost every time
with respect to Lebesgue measure. -/
theorem ae_no_atom (L : FiniteMeasure ℝ) : ∀ᵐ t : ℝ, (L : Measure ℝ) {t} = 0 := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := (L : Measure ℝ))
    (As := fun t : ℝ => {t}) (fun _ => measurableSet_singleton _)
    (fun _ _ hne => disjoint_singleton.mpr hne)
  filter_upwards [h.ae_notMem volume] with t ht
  exact nonpos_iff_eq_zero.mp (not_lt.mp ht)

/-- Use one index for the change measure and a countable family of
indices for the distinct cut points. Normalize on the compact time
interval, keeping track of the masses separately, including zero mass.
The same subsequence works for all indices. The structure of exact
jumps is a separate good-time condition. -/
theorem weak_subsequence {ι : Type*} [Countable ι] {τ : ℝ} {B : NNReal}
    (Λ : ℕ → ι → FiniteMeasure (Icc τ (τ+1))) (events : ℕ → Finset ℝ)
    (cap : ∀ n i, (Λ n i).mass ≤ B) :
    ∃ (σ : ℕ → ℕ) (L : ι → FiniteMeasure ℝ), StrictMono σ ∧
      (∀ i, Tendsto (fun n => (Λ (σ n) i).map Subtype.val) atTop (𝓝 (L i))) ∧
      ∀ᵐ t : ℝ, (∀ i, (L i : Measure ℝ) {t} = 0) ∧ ∀ n, t ∉ events n := by
  let K := Icc τ (τ+1)
  have : Nonempty K := ⟨⟨τ, le_rfl, by linarith⟩⟩
  let X := Icc (0 : NNReal) B
  let data (n : ℕ) (i : ι) : X × ProbabilityMeasure K :=
    (⟨(Λ n i).mass, bot_le, cap n i⟩, (Λ n i).normalize)
  obtain ⟨u, σ, hσ, hu⟩ := CompactSpace.tendsto_subseq data
  let combine (x : X × ProbabilityMeasure K) : FiniteMeasure K :=
    x.1.val • x.2.toFiniteMeasure
  have cont : Continuous combine := (continuous_subtypeVal.comp continuous_fst).smul
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd)
  refine ⟨σ, fun i => (combine (u i)).map Subtype.val, hσ, ?_, ?_⟩
  · intro i
    have lim := (cont.tendsto (u i)).comp (tendsto_pi_nhds.mp hu i)
    have hlim : Tendsto (fun n => Λ (σ n) i) atTop (𝓝 (combine (u i))) := by
      refine lim.congr' (Eventually.of_forall fun n => ?_)
      exact (Λ (σ n) i).self_eq_mass_smul_normalize.symm
    exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_subtypeVal
  · exact (ae_all_iff.mpr (fun i => ae_no_atom _)).and
      (ae_all_iff.mpr fun n => (events n).countable_toSet.ae_notMem volume)

/-- The exceptional points of a periodic BV profile are null. Use
continuity of its monotone variation function in each open period. -/
theorem ae_continuous {u : Profile} (hu : PeriodBV u) :
    ∀ᵐ x : ℝ, ContinuousAt u x := by
  have each (i : ℤ) : ∀ᵐ x : ℝ, x ∈ Ioo (i : ℝ) (i+1) → ContinuousAt u x := by
    have hv : BoundedVariationOn u (Icc (i : ℝ) (i+1)) := by
      have shift := eVariationOn.comp_eq_of_monotoneOn u (OrderIso.addRight (i : ℝ))
        ((OrderIso.addRight (i : ℝ)).monotone.monotoneOn (Icc 0 1))
      have eq : u ∘ OrderIso.addRight (i : ℝ) = u := by
        ext1 x
        simpa using hu.1.zsmul i x
      rw [eq, OrderIso.image_Icc, OrderIso.addRight_apply, OrderIso.addRight_apply, zero_add,
        add_comm 1] at shift
      unfold BoundedVariationOn
      rw [← shift]
      exact hu.2.2
    have hi : (i : ℝ) ∈ Icc (i : ℝ) (i+1) := ⟨le_rfl, by linarith⟩
    have hmono := variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn hi
    filter_upwards [hmono.countable_not_continuousWithinAt.ae_notMem volume] with x hx
    intro hx'
    have hx'' := Ioo_subset_Icc_self hx'
    have cont := (hv.continuousWithinAt_variationOnFromTo_iff hi hx'').mp
      (by_contra fun hn => hx ⟨hx'', hn⟩)
    exact cont.continuousAt (Icc_mem_nhds hx'.1 hx'.2)
  filter_upwards [ae_all_iff.mpr each,
    (countable_range (fun i : ℤ => (i : ℝ))).ae_notMem volume] with x hx hi
  exact hx ⌊x⌋ ⟨lt_of_le_of_ne (Int.floor_le _) (fun h => hi ⟨⌊x⌋, h⟩),
    Int.lt_floor_add_one _⟩

/-- For a fixed good time, pass to a further subsequence with convergence
on a full-measure dense set avoiding all cuts and all run fronts. -/
theorem good_points {u : Profile} {U : ℕ → Profile} (hu : PeriodBV u)
    (hp : ∀ᶠ n in atTop, Function.Periodic (U n) 1)
    (hU : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) U atTop u)
    (s : ℕ → Frozen) (fronts : ℕ → Set ℝ) (hF : ∀ n, (fronts n).Countable) :
    ∃ (σ : ℕ → ℕ) (g : Set ℝ), StrictMono σ ∧ Dense g ∧ (∀ᵐ x : ℝ, x ∈ g) ∧
      ∀ x ∈ g, Tendsto (fun n => U (σ n) x) atTop (𝓝 (u x)) ∧ ContinuousAt u x ∧
        (∀ j, x ∉ (s j).cuts) ∧ ∀ n, x ∉ fronts n := by
  obtain ⟨σ, hσ, ha⟩ := hU.exists_seq_tendsto_ae
  have hall := ae_tendsto_of_periodic_Icc (F := fun n => U (σ n))
    (hσ.tendsto_atTop.eventually hp) hu.1 ha
  have ok : ∀ᵐ x : ℝ, Tendsto (fun n => U (σ n) x) atTop (𝓝 (u x)) ∧ ContinuousAt u x ∧
      (∀ j, x ∉ (s j).cuts) ∧ ∀ n, x ∉ fronts n :=
    hall.and ((ae_continuous hu).and ((ae_all_iff.mpr fun j =>
      (s j).cuts.countable_toSet.ae_notMem volume).and
        (ae_all_iff.mpr fun n => (hF n).ae_notMem volume)))
  exact ⟨σ, _, hσ, Measure.dense_of_ae ok, ok, fun _ h => h⟩

end Limits
end PeriodicEuler
end
end
