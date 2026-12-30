-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CompressionLink

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace MoveEndpoints

set_option autoImplicit false

/-! Moving the test intervals in Theorem 4.1. We use the same positive
displacement at all ends, on every sheet of the covering line. At a full
closed period the two ends represent the same point. We keep its left copy
and treat the right copy as open. -/

variable {i j : Arc} {μ : WaveMass} {B δ : ℝ} {J : Finset Arc}

private theorem lower {x : ℝ} (h : x ∈ j.lift) :
    sInf j.lift ≤ x :=
  csInf_le ⟨x - 1, fun y hy => by linarith only [j.short x h y hy]⟩ h

private theorem upper {x : ℝ} (h : x ∈ j.lift) : x ≤ sSup j.lift :=
  le_csSup ⟨x + 1, fun y hy => by linarith only [j.short y hy x h]⟩ h

private theorem inside (hj : j.lift.Nonempty) :
    Ioo (sInf j.lift) (sSup j.lift) ⊆ j.lift := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨l, hl, hlx⟩ := exists_lt_of_csInf_lt hj hx
  obtain ⟨r, hr, hxr⟩ := exists_lt_of_lt_csSup hj hx'
  exact j.connected.out hl hr ⟨hlx.le, hxr.le⟩

private theorem ends_le (hj : j.lift.Nonempty) : sInf j.lift ≤ sSup j.lift := by
  obtain ⟨x, hx⟩ := hj
  exact (lower hx).trans (upper hx)

private theorem span (hj : j.lift.Nonempty) : sSup j.lift ≤ sInf j.lift + 1 := by
  refine csSup_le hj fun x hx => ?_
  have h : x - 1 ≤ sInf j.lift :=
    le_csInf hj fun y hy => by linarith only [j.short x hx y hy]
  linarith only [h]

private theorem len (hj : j.lift.Nonempty) :
    j.length = sSup j.lift - sInf j.lift := by
  have h : j.lift ⊆ Icc (sInf j.lift) (sSup j.lift) := fun _ hx => ⟨lower hx, upper hx⟩
  unfold Arc.length
  exact le_antisymm ((measureReal_mono h).trans_eq (Real.volume_real_Icc_of_le (ends_le hj)))
    ((Real.volume_real_Ioo_of_le (ends_le hj)).symm.trans_le
      (measureReal_mono (inside hj) (measure_ne_top_of_subset h (by finiteness))))

private theorem nonempty (h : 0 < WaveMass.amount μ j) : j.lift.Nonempty := by
  by_contra! he
  simp [WaveMass.amount, Arc.carrier, he] at h

private theorem coe_shift (y : ℝ) (k : ℤ) : ((y + k : ℝ) : Circle) = (y : Circle) := by
  symm
  apply QuotientAddGroup.eq.mpr
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩

private theorem shift_of_eq {x y : ℝ} (h : (x : Circle) = (y : Circle)) :
    ∃ k : ℤ, x = y + k := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h.symm)
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, by linarith only [hk]⟩

/-- The translates with strict separation have a uniform positive gap. -/
private theorem gap (x y : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : ℤ, x < y + k → x + r < y + k - r := by
  have ht : 0 < ((⌊x-y⌋ : ℝ) + 1 - (x-y)) / 2 := by
    linarith only [Int.lt_floor_add_one (x-y)]
  filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hr
  intro k hk
  have h : ⌊x-y⌋ + 1 ≤ k := Int.add_one_le_iff.mpr
    (Int.floor_lt.mpr (by linarith only [hk]))
  have h' : (⌊x-y⌋ : ℝ) + 1 ≤ k := by exact_mod_cast h
  linarith only [hr, h']

open scoped Classical in
def left (j : Arc) (r : ℝ) :=
  if sInf j.lift ∈ j.lift then sInf j.lift - r else sInf j.lift + r

def keepRight (j : Arc) : Prop :=
  sSup j.lift ∈ j.lift ∧ (sSup j.lift < sInf j.lift + 1 ∨ sInf j.lift ∉ j.lift)

open scoped Classical in
def right (j : Arc) (r : ℝ) :=
  if keepRight j then sSup j.lift + r else sSup j.lift - r

private theorem bounds (j : Arc) {r : ℝ} (hr : 0 < r) :
    (sInf j.lift - r ≤ left j r ∧ left j r ≤ sInf j.lift + r) ∧
    (sSup j.lift - r ≤ right j r ∧ right j r ≤ sSup j.lift + r) := by
  constructor
  · unfold left
    split <;> constructor <;> linarith only [hr]
  · unfold right
    split <;> constructor <;> linarith only [hr]

private theorem valid (hj : j.lift.Nonempty) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), left j r < right j r ∧ right j r ≤ left j r + 1 := by
  filter_upwards [self_mem_nhdsWithin, gap (sInf j.lift) (sSup j.lift),
    gap (sSup j.lift) (sInf j.lift)] with r (hr : 0 < r) h₁ h₂
  obtain ⟨⟨hla, hlb⟩, ⟨hra, hrb⟩⟩ := bounds j hr
  constructor
  · rcases (ends_le hj).eq_or_lt with he | h
    · obtain ⟨x, hx⟩ := hj
      have ha : sInf j.lift ∈ j.lift := (show x = sInf j.lift by
        linarith only [lower hx, upper hx, he]) ▸ hx
      have hb : keepRight j := ⟨he ▸ ha, Or.inl (by linarith only [he])⟩
      rw [left, ite_eq_left ha, right, ite_eq_left hb]
      linarith only [he, hr]
    · apply hlb.trans_lt
      apply lt_of_lt_of_le _ hra
      simpa using h₁ 0 (by simpa)
  · rcases (span hj).eq_or_lt with he | h
    · by_cases ha : sInf j.lift ∈ j.lift
      · have hn : ¬keepRight j := fun hk => hk.2.elim he.not_lt (fun h' => h' ha)
        rw [right, ite_eq_right hn]
        linarith only [hla, he]
      · rw [left, ite_eq_right ha]
        linarith only [hrb, he]
    · have ht : sSup j.lift + r < sInf j.lift + 1 - r := by
        simpa using h₂ 1 (by simpa)
      linarith only [ht, hrb, hla]

private def halfOpen (a b : ℝ) (h : b ≤ a + 1) : Arc where
  lift := Ico a b
  connected := ordConnected_Ico
  short := fun _ hx _ hy => by linarith only [hx.2, hy.1, h]
  measurable := by
    let rep : Circle → ℝ := fun x => AddCircle.equivIco (1 : ℝ) a x
    have hm : Measurable rep :=
      measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) a).measurable
    have he : (fun x : ℝ => (x : Circle)) '' Ico a b = rep ⁻¹' Ico a b := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change rep (y : Circle) ∈ Ico a b
        have hy' : y ∈ Ico a (a + 1) := ⟨hy.1, hy.2.trans_le h⟩
        rwa [show rep (y : Circle) = y from AddCircle.equivIco_coe_of_mem hy']
      · intro hx
        exact ⟨rep x, hx, AddCircle.coe_equivIco⟩
    rw [he]
    exact hm measurableSet_Ico

private def shifted (j : Arc) (r : ℝ) : Arc :=
  if h : right j r ≤ left j r + 1 then halfOpen (left j r) (right j r) h else j

private theorem lift_eq {r : ℝ} (h : right j r ≤ left j r + 1) :
    (shifted j r).lift = Ico (left j r) (right j r) := by
  rw [shifted, dite_eq_left h]
  rfl


private theorem representative {z : Circle} (hz : z ∈ j.carrier) :
    ∃ x ∈ j.lift, (x : Circle) = z ∧ (x = sSup j.lift → keepRight j) := by
  obtain ⟨x, hx, rfl⟩ := hz
  by_cases hk : x = sSup j.lift → keepRight j
  · exact ⟨x, hx, rfl, hk⟩
  push Not at hk
  have hj : j.lift.Nonempty := ⟨x, hx⟩
  have h : ¬ (sSup j.lift < sInf j.lift + 1 ∨ sInf j.lift ∉ j.lift) :=
    fun hh => hk.2 ⟨hk.1 ▸ hx, hh⟩
  push Not at h
  have he := le_antisymm (span hj) h.1
  exact ⟨sInf j.lift, h.2, by rw [hk.1, he]; exact (AddCircle.coe_add_period 1 _).symm,
    fun he' => False.elim (by linarith only [he, he'])⟩

/-- Membership stabilizes even at a point of positive mass. Integer
translates are tested simultaneously, including both sides of a seam. -/
private theorem membership (hj : j.lift.Nonempty) (z : Circle) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), z ∈ (shifted j r).carrier ↔ z ∈ j.carrier := by
  by_cases hz : z ∈ j.carrier
  · obtain ⟨x, hx, rfl, hk⟩ := representative hz
    filter_upwards [valid hj, self_mem_nhdsWithin, gap (sInf j.lift) x,
      gap x (sSup j.lift)] with r hv (hr : 0 < r) hl hu
    refine iff_of_true ⟨x, ?_, rfl⟩ hz
    rw [lift_eq hv.2]
    constructor
    · rcases (lower hx).eq_or_lt with he | he
      · rw [left, ite_eq_left (show sInf j.lift ∈ j.lift from he.symm ▸ hx)]
        linarith only [hr, he]
      · have h : sInf j.lift + r < x - r := by simpa using hl 0 (by simpa)
        linarith only [h, hr, (bounds j hr).1.2]
    · rcases (upper hx).eq_or_lt with he | he
      · rw [right, ite_eq_left (hk he)]
        linarith only [he, hr]
      · have h : x + r < sSup j.lift - r := by simpa using hu 0 (by simpa)
        linarith only [h, hr, (bounds j hr).2.1]
  · obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico z
    filter_upwards [valid hj, self_mem_nhdsWithin, gap x (sInf j.lift),
      gap (sSup j.lift) x] with r hv (hr : 0 < r) hl hu
    refine iff_of_false ?_ hz
    rintro ⟨y, hy, he⟩
    obtain ⟨k, rfl⟩ := shift_of_eq he
    rw [lift_eq hv.2] at hy
    apply hz
    refine ⟨x + k, ?_, he⟩
    have ha : sInf j.lift ≤ x + k := by
      by_contra! h
      have ht := hl (-k) (by push_cast; linarith only [h])
      push_cast at ht
      linarith only [ht, (bounds j hr).1.1, hy.1, hr]
    have hb : x + k ≤ sSup j.lift := by
      by_contra! h
      linarith only [hu k h, (bounds j hr).2.2, hy.2, hr]
    rcases ha.eq_or_lt with ha | ha
    · by_contra hn
      have h : sInf j.lift ∉ j.lift := by rwa [ha]
      rw [left, ite_eq_right h] at hy
      linarith only [hy.1, ha, hr]
    rcases hb.eq_or_lt with hb | hb
    · by_contra hn
      have h : ¬keepRight j := fun hk => hn (hb.symm ▸ hk.1)
      rw [right, ite_eq_right h] at hy
      linarith only [hy.2, hb, hr]
    exact inside hj ⟨ha, hb⟩

private theorem amount_limit (μ : WaveMass) (hj : j.lift.Nonempty) :
    Tendsto (fun r => WaveMass.amount μ (shifted j r)) (𝓝[>] 0)
      (𝓝 (WaveMass.amount μ j)) := by
  have ht := tendsto_measure_of_tendsto_indicator (μ := (μ : Measure Circle))
    (A := j.carrier) (As := fun r => (shifted j r).carrier) (𝓝[>] (0 : ℝ))
    (fun r => (shifted j r).measurable) MeasurableSet.univ (measure_ne_top _ _)
    (Eventually.of_forall fun _ => subset_univ _) (membership hj)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

private theorem length_limit (hj : j.lift.Nonempty) :
    Tendsto (fun r => (shifted j r).length) (𝓝[>] 0) (𝓝 j.length) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (left j) (𝓝[>] 0) (𝓝 (sInf j.lift)) := by
    unfold left
    by_cases h : sInf j.lift ∈ j.lift
    · simpa [h] using (tendsto_const_nhds (x := sInf j.lift)).sub hr
    · simpa [h] using (tendsto_const_nhds (x := sInf j.lift)).add hr
  have hu : Tendsto (right j) (𝓝[>] 0) (𝓝 (sSup j.lift)) := by
    unfold right
    by_cases h : keepRight j
    · simpa [h] using (tendsto_const_nhds (x := sSup j.lift)).add hr
    · simpa [h] using (tendsto_const_nhds (x := sSup j.lift)).sub hr
  rw [len hj]
  apply (hu.sub hl).congr'
  filter_upwards [valid hj] with r hv
  change right j r - left j r = volume.real (shifted j r).lift
  rw [lift_eq hv.2, Real.volume_real_Ico_of_le hv.1.le]


/-- Order on the covering line, before making the perturbation. -/
private theorem order_cases (hi : i.lift.Nonempty) (hj : j.lift.Nonempty)
    (hd : Disjoint i.carrier j.carrier) (k : ℤ) :
    sSup i.lift ≤ sInf j.lift + k ∨ sSup j.lift ≤ sInf i.lift + ↑(-k) := by
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup hi h.1
  obtain ⟨y, hy, hy'⟩ := exists_lt_of_csInf_lt hj
    (show sInf j.lift < x - k by linarith only [hx'])
  obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup hj h.2
  obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt hi
    (show sInf i.lift < v + k by push_cast at hv'; linarith only [hv'])
  rcases le_total u (y + k) with hle | hle
  · have ha : y + k ∈ i.lift := i.connected.out hu hx ⟨hle, by linarith only [hy']⟩
    exact Set.disjoint_left.mp hd ⟨y + k, ha, coe_shift y k⟩ ⟨y, hy, rfl⟩
  · have hb : u + ↑(-k) ∈ j.lift :=
      j.connected.out hy hv ⟨by push_cast; linarith only [hle], by push_cast; linarith only [hu']⟩
    exact Set.disjoint_left.mp hd ⟨u, hu, rfl⟩ ⟨u + ↑(-k), hb, coe_shift u (-k)⟩

/-- At a common end the closed side, if present, determines both shifts. -/
private theorem order_limit (hd : Disjoint i.carrier j.carrier) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : ℤ,
      sSup i.lift ≤ sInf j.lift + k → right i r ≤ left j r + k := by
  filter_upwards [gap (sSup i.lift) (sInf j.lift), self_mem_nhdsWithin]
    with r hg (hr : 0 < r)
  intro k h
  rcases h.eq_or_lt with he | ht
  · by_cases hk : keepRight i
    · have ha : sInf j.lift ∉ j.lift := by
        intro hx
        refine Set.disjoint_left.mp hd (show (↑(sInf j.lift) : Circle) ∈ i.carrier from ?_) ?_
        · refine ⟨sSup i.lift, hk.1, ?_⟩
          rw [he]
          exact coe_shift _ k
        · exact ⟨_, hx, rfl⟩
      rw [left, ite_eq_right ha]
      linarith only [he, (bounds i hr).2.2]
    · rw [right, ite_eq_right hk]
      linarith only [he, (bounds j hr).1.1]
  · linarith only [hg k ht, (bounds i hr).2.2, (bounds j hr).1.1]

private theorem disjoint_of_order {r : ℝ} (hi : i.lift.Nonempty) (hj : j.lift.Nonempty)
    (hd : Disjoint i.carrier j.carrier)
    (h₁ : ∀ k : ℤ, sSup i.lift ≤ sInf j.lift + k → right i r ≤ left j r + k)
    (h₂ : ∀ k : ℤ, sSup j.lift ≤ sInf i.lift + k → right j r ≤ left i r + k)
    (vi : right i r ≤ left i r + 1) (vj : right j r ≤ left j r + 1) :
    Disjoint (shifted i r).carrier (shifted j r).carrier := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨k, rfl⟩ := shift_of_eq he.symm
  rw [lift_eq vi] at hx
  rw [lift_eq vj] at hy
  rcases order_cases hi hj hd k with h | h
  · linarith only [hx.2, hy.1, h₁ k h]
  · have ht := h₂ (-k) h
    push_cast at ht
    linarith only [hy.2, hx.1, ht]


variable {bad : Set Circle}

/-- Points excluded by the sampling data or charged by the original measure. -/
def excluded (μ : WaveMass) (bad : Set Circle) :=
  bad ∪ {z | 0 < (μ : Measure Circle) {z}}

theorem excluded_countable (μ : WaveMass) (hbad : bad.Countable) :
    (excluded μ bad).Countable :=
  hbad.union (Measure.countable_meas_level_set_pos (μ := (μ : Measure Circle))
    (measurable_id : Measurable (id : Circle → Circle)))

private theorem lifted_countable (hbad : bad.Countable) :
    {x : ℝ | (x : Circle) ∈ bad}.Countable := by
  let rep : Circle → ℝ := fun z => AddCircle.equivIco (1 : ℝ) 0 z
  have h : (⋃ z ∈ bad, range (fun k : ℤ => rep z + k)).Countable :=
    hbad.biUnion fun _ _ => countable_range _
  apply h.mono
  intro x hx
  obtain ⟨k, hk⟩ := shift_of_eq
    (show (x : Circle) = (↑(rep x) : Circle) from AddCircle.coe_equivIco.symm)
  exact mem_iUnion₂.mpr ⟨x, hx, k, hk.symm⟩

private theorem avoid (J : Finset Arc) (hbad : bad.Countable) {P : ℝ → Prop}
    (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r) :
    ∃ r : ℝ, 0 < r ∧ P r ∧ ∀ j ∈ J,
      (↑(left j r) : Circle) ∉ bad ∧ (↑(right j r) : Circle) ∉ bad := by
  let S (j : Arc) : Set ℝ := {r | (↑(left j r) : Circle) ∈ bad} ∪
    {r | (↑(right j r) : Circle) ∈ bad}
  have hc := lifted_countable hbad
  have hc' : (⋃ j ∈ (J : Set Arc), S j).Countable := by
    apply J.finite_toSet.countable.biUnion
    intro j _
    apply Countable.union
    · apply hc.preimage (f := left j)
      intro x y h
      unfold left at h
      split at h <;> linarith only [h]
    · apply hc.preimage (f := right j)
      intro x y h
      unfold right at h
      split at h <;> linarith only [h]
  obtain ⟨u, hu, hs⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hP
  have hn : ¬ Ioo 0 u ⊆ ⋃ j ∈ (J : Set Arc), S j := by
    intro h
    exact ((Measure.measure_Ioo_pos volume).mpr hu).ne' ((hc'.mono h).measure_zero volume)
  obtain ⟨r, hr, hnr⟩ := Set.not_subset.mp hn
  refine ⟨r, hr.1, hs hr, fun j hj => ?_⟩
  have h : r ∉ S j := fun h => hnr (mem_iUnion₂.mpr ⟨j, hj, h⟩)
  exact ⟨fun hl => h (Or.inl hl), fun hu => h (Or.inr hu)⟩

private theorem estimates (hq : 0 < WaveMass.amount μ j)
    (hd : B * j.length ≤ WaveMass.amount μ j) (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |WaveMass.amount μ (shifted j r) - WaveMass.amount μ j| < δ ∧
      |(shifted j r).length - j.length| < δ ∧
      0 < WaveMass.amount μ (shifted j r) ∧
      B / 2 * (shifted j r).length ≤ WaveMass.amount μ (shifted j r) := by
  have h := amount_limit μ (nonempty hq)
  have hl := length_limit (nonempty hq)
  have hlt : B / 2 * j.length < WaveMass.amount μ j := by linarith only [hq, hd]
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ, Metric.tendsto_nhds.mp hl δ hδ,
    h.eventually (lt_mem_nhds hq),
    (hl.const_mul (B / 2)).eventually_lt h hlt] with r h₁ h₂ h₃ h₄
  rw [Real.dist_eq] at h₁ h₂
  exact ⟨h₁, h₂, h₃, h₄.le⟩


/-- All endpoints of positive entries move by the same distance. The
inequality in `ordered` applies on every sheet, even at a shared cut.
Zero entries are represented by empty lifts to keep the original domain
for `CompressionLink.Forward`. -/
structure Movement (μ : WaveMass) (J : Finset Arc) (bad : Set Circle) (B δ : ℝ) where
  moved : Arc → Arc
  offset : ℝ
  small : 0 < offset ∧ offset < δ
  moved_disjoint : (J : Set Arc).PairwiseDisjoint (fun j => (moved j).carrier)
  removed : ∀ j ∈ J, WaveMass.amount μ j = 0 → (moved j).lift = ∅
  lift : ∀ j ∈ J, 0 < WaveMass.amount μ j →
    (moved j).lift = Ico (left j offset) (right j offset)
  width : ∀ j ∈ J, 0 < WaveMass.amount μ j →
    left j offset < right j offset ∧ right j offset ≤ left j offset + 1
  ordered : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
    0 < WaveMass.amount μ i → 0 < WaveMass.amount μ j → ∀ k : ℤ,
    sSup i.lift ≤ sInf j.lift + k → right i offset ≤ left j offset + k
  good : ∀ j ∈ J, 0 < WaveMass.amount μ j →
    (↑(sInf (moved j).lift) : Circle) ∉ excluded μ bad ∧
    (↑(sSup (moved j).lift) : Circle) ∉ excluded μ bad
  positive : ∀ j ∈ J, 0 < WaveMass.amount μ j → 0 < WaveMass.amount μ (moved j)
  length_close : ∀ j ∈ J, 0 < WaveMass.amount μ j → |(moved j).length - j.length| < δ
  mass_close : ∀ j ∈ J, |WaveMass.amount μ (moved j) - WaveMass.amount μ j| < δ
  half_density : ∀ j ∈ J, B / 2 * (moved j).length ≤ WaveMass.amount μ (moved j)

private def moveAt (μ : WaveMass) (r : ℝ) (j : Arc) : Arc :=
  if 0 < WaveMass.amount μ j then shifted j r else halfOpen 0 0 (by norm_num)

private theorem removedAt {r : ℝ} (h : ¬ 0 < WaveMass.amount μ j) :
    (moveAt μ r j).lift = ∅ := by
  rw [moveAt, ite_eq_right h]
  change Ico (0 : ℝ) 0 = ∅
  simp

private theorem keptAt {r : ℝ} (h : 0 < WaveMass.amount μ j) :
    moveAt μ r j = shifted j r := by
  rw [moveAt, ite_eq_left h]

/-- Simultaneous movement for the full finite test family. No diffuseness
of μ is assumed, and the family may be empty. -/
theorem exists_movement (hbad : bad.Countable)
    (hJ : (J : Set Arc).PairwiseDisjoint Arc.carrier)
    (hd : ∀ j ∈ J, B * j.length ≤ WaveMass.amount μ j) (hδ : 0 < δ) :
    Nonempty (Movement μ J bad B δ) := by
  have hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j ∈ (J : Set Arc), 0 < WaveMass.amount μ j →
      (left j r < right j r ∧ right j r ≤ left j r + 1) ∧
      |WaveMass.amount μ (shifted j r) - WaveMass.amount μ j| < δ ∧
      |(shifted j r).length - j.length| < δ ∧
      0 < WaveMass.amount μ (shifted j r) ∧
      B / 2 * (shifted j r).length ≤ WaveMass.amount μ (shifted j r) := by
    refine J.finite_toSet.eventually_all.mpr fun j hj => ?_
    by_cases hq : 0 < WaveMass.amount μ j
    · filter_upwards [valid (nonempty hq), estimates hq (hd j hj) hδ] with r h₁ h₂
      exact fun _ => ⟨h₁, h₂⟩
    · exact Eventually.of_forall fun _ h => (hq h).elim
  have ho : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ (J : Set Arc), ∀ j ∈ (J : Set Arc), i ≠ j →
      ∀ k : ℤ, sSup i.lift ≤ sInf j.lift + k → right i r ≤ left j r + k := by
    refine J.finite_toSet.eventually_all.mpr fun i hi =>
      J.finite_toSet.eventually_all.mpr fun j hj => ?_
    by_cases hn : i ≠ j
    · exact (order_limit (hJ hi hj hn)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, ⟨hs', hv', ho'⟩, hg⟩ :=
    avoid J (excluded_countable μ hbad) (hs.and (hv.and ho))
  refine ⟨{
    moved := moveAt μ r
    offset := r
    small := ⟨hr, hs'⟩
    moved_disjoint := ?_
    removed := fun _ _ h => removedAt h.not_gt
    lift := fun j hj hq => by rw [keptAt hq, lift_eq (hv' j hj hq).1.2]
    width := fun j hj hq => (hv' j hj hq).1
    ordered := fun i hi j hj hn _ _ => ho' i hi j hj hn
    good := ?_
    positive := ?_
    length_close := ?_
    mass_close := ?_
    half_density := ?_
  }⟩
  · intro i hi j hj hn
    change Disjoint (moveAt μ r i).carrier (moveAt μ r j).carrier
    by_cases h₁ : 0 < WaveMass.amount μ i
    · by_cases h₂ : 0 < WaveMass.amount μ j
      · rw [keptAt h₁, keptAt h₂]
        exact disjoint_of_order (nonempty h₁) (nonempty h₂) (hJ hi hj hn)
          (ho' i hi j hj hn) (ho' j hj i hi hn.symm) (hv' i hi h₁).1.2 (hv' j hj h₂).1.2
      · simp [Arc.carrier, removedAt h₂]
    · simp [Arc.carrier, removedAt h₁]
  · intro j hj hq
    obtain ⟨hlt, hle⟩ := (hv' j hj hq).1
    rw [keptAt hq, lift_eq hle, csInf_Ico hlt, csSup_Ico hlt]
    exact hg j hj
  · intro j hj hq
    rw [keptAt hq]
    exact (hv' j hj hq).2.2.2.1
  · intro j hj hq
    rw [keptAt hq]
    exact (hv' j hj hq).2.2.1
  · intro j hj
    by_cases hq : 0 < WaveMass.amount μ j
    · rw [keptAt hq]
      exact (hv' j hj hq).2.1
    · have he := le_antisymm (not_lt.mp hq) (show 0 ≤ WaveMass.amount μ j from measureReal_nonneg)
      rw [he]
      simpa [WaveMass.amount, Arc.carrier, removedAt hq] using hδ
  · intro j hj
    by_cases hq : 0 < WaveMass.amount μ j
    · rw [keptAt hq]
      exact (hv' j hj hq).2.2.2.2
    · simp [Arc.length, removedAt hq]
      exact measureReal_nonneg


/-- The actual intervals needed by the strip construction. -/
def positiveFamily (μ : WaveMass) (J : Finset Arc) :=
  J.filter fun j => 0 < WaveMass.amount μ j

theorem sum_positiveFamily (μ : WaveMass) (J : Finset Arc) :
    ∑ j ∈ positiveFamily μ J, WaveMass.amount μ j ^ 3 =
      ∑ j ∈ J, WaveMass.amount μ j ^ 3 := by
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j hj hn
  have h : ¬0 < WaveMass.amount μ j := fun hp => hn (Finset.mem_filter.mpr ⟨hj, hp⟩)
  rw [le_antisymm (not_lt.mp h) (show 0 ≤ WaveMass.amount μ j from measureReal_nonneg)]
  norm_num

namespace Movement

variable (m : Movement μ J bad B δ)

/-- A direct form of the good endpoint condition for the sampling lemma. -/
theorem endpoints (hj : j ∈ positiveFamily μ J) :
    let a : Circle := ↑(sInf (m.moved j).lift)
    let b : Circle := ↑(sSup (m.moved j).lift)
    a ∉ bad ∧ b ∉ bad ∧ (μ : Measure Circle) {a} = 0 ∧ (μ : Measure Circle) {b} = 0 := by
  obtain ⟨hj, hq⟩ := Finset.mem_filter.mp hj
  obtain ⟨ha, hb⟩ := m.good j hj hq
  exact ⟨fun h => ha (Or.inl h), fun h => hb (Or.inl h),
    nonpos_iff_eq_zero.mp (not_lt.mp fun h => ha (Or.inr h)),
    nonpos_iff_eq_zero.mp (not_lt.mp fun h => hb (Or.inr h))⟩

theorem length_error (hB : 0 < B) (hd : ∀ j ∈ J, B * j.length ≤ WaveMass.amount μ j)
    (hj : j ∈ J) : |(m.moved j).length - j.length| < δ := by
  rcases (show 0 ≤ WaveMass.amount μ j from measureReal_nonneg).eq_or_lt with h | h
  · have he : j.length = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right ((hd j hj).trans_eq h.symm) hB) measureReal_nonneg
    rw [he]
    simpa [Arc.length, m.removed j hj h.symm] using m.small.1.trans m.small.2
  · exact m.length_close j hj h

open Compression (Initial Scale)

variable {ι : Type*} {p : Scale} {ν : WaveMass}

/-- Insert the exact moved lengths and masses into the initial strip data,
leaving the index and geometry fields to the strip construction. -/
def initial (ν : WaveMass) (base : Arc → Initial ι) (j : Arc) : Initial ι :=
  { base j with
    len := (m.moved j).length
    q := WaveMass.amount μ (m.moved j)
    plus := WaveMass.amount ν (m.moved j) }

/-- The `move` field of `CompressionLink.Forward`. -/
theorem move (ν : WaveMass) (base : Arc → Initial ι) :
    ∀ j ∈ J, WaveMass.amount μ j ≤ (m.initial ν base j).q + δ := by
  intro j hj
  change WaveMass.amount μ j ≤ WaveMass.amount μ (m.moved j) + δ
  linarith only [(abs_lt.mp (m.mass_close j hj)).1]

/-- The `dense` field of `CompressionLink.Forward`. For `initial` the
`moved_length` and `moved_plus` fields hold by definition. -/
theorem dense (ν : WaveMass) (base : Arc → Initial ι) (hp : p.B = B) :
    ∀ j ∈ J, Initial.Dense p (m.initial ν base j) := by
  intro j hj
  refine ⟨measureReal_nonneg, measureReal_nonneg, measureReal_nonneg, ?_⟩
  rw [hp]
  exact m.half_density j hj

/-- The exact initial total is bounded by the full variation. -/
theorem total (ν : WaveMass) (base : Arc → Initial ι) :
    ∑ j ∈ J, (m.initial ν base j).q ≤ WaveMass.size μ :=
  sum_measureReal_le_measureReal_univ (fun j _ => (m.moved j).measurable) m.moved_disjoint


/-- Only intervals with good endpoints can require middle blocks. -/
theorem retained_subset (p : Scale) (ν : WaveMass) (base : Arc → Initial ι) :
    Compression.retained p J (m.initial ν base) ⊆ positiveFamily μ J := by
  intro j hj
  obtain ⟨hj', hc⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
  refine Finset.mem_filter.mpr ⟨hj', ?_⟩
  by_contra hn
  have hq := le_antisymm (not_lt.mp hn) (show 0 ≤ WaveMass.amount μ j from measureReal_nonneg)
  apply hc
  simp [initial, WaveMass.amount, Arc.carrier, m.removed j hj' hq]

/-- The carrier is unchanged by choosing another lift. -/
theorem lifted_carrier (hj : j ∈ positiveFamily μ J) (k : ℤ) :
    (fun x : ℝ => (x : Circle)) '' Ico (left j m.offset + k) (right j m.offset + k) =
      (m.moved j).carrier := by
  obtain ⟨hj, hq⟩ := Finset.mem_filter.mp hj
  rw [Arc.carrier, m.lift j hj hq]
  ext z
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨x + ↑(-k), ⟨by push_cast; linarith only [hl], by push_cast; linarith only [hr]⟩,
      coe_shift x (-k)⟩
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨x + k, ⟨add_le_add_left hl _, add_lt_add_left hr _⟩, coe_shift x k⟩

/-- Sorting any representatives by their left ends orders the entire lifts. -/
theorem ordered_lifts (hi : i ∈ positiveFamily μ J) (hj : j ∈ positiveFamily μ J)
    (hn : i ≠ j) (k l : ℤ)
    (h : left i m.offset + k ≤ left j m.offset + l) :
    right i m.offset + k ≤ left j m.offset + l := by
  obtain ⟨hi', _⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj', hq⟩ := Finset.mem_filter.mp hj
  have hd : Disjoint (m.moved i).carrier (m.moved j).carrier :=
    m.moved_disjoint hi' hj' hn
  rw [← m.lifted_carrier hi k, ← m.lifted_carrier hj l] at hd
  by_contra! ht
  have hp : left j m.offset + l < right j m.offset + l :=
    add_lt_add_left (m.width j hj' hq).1 _
  exact Set.disjoint_left.mp hd ⟨_, ⟨h, ht⟩, rfl⟩ ⟨_, ⟨le_rfl, hp⟩, rfl⟩

/-- Choose all lifts in one common period. Cutting at a moved left endpoint
works even if there is no gap between successive intervals. -/
theorem one_period :
    ∃ (a : ℝ) (k : Arc → ℤ), ∀ j ∈ positiveFamily μ J,
      a ≤ left j m.offset + k j ∧ right j m.offset + k j ≤ a + 1 := by
  by_cases h : (positiveFamily μ J).Nonempty
  · obtain ⟨i, hi⟩ := h
    let a := left i m.offset
    let k (j : Arc) := ⌈a - left j m.offset⌉
    refine ⟨a, k, fun j hj => ?_⟩
    have hl : a - left j m.offset ≤ k j := Int.le_ceil _
    have hu : (k j : ℝ) < a - left j m.offset + 1 := Int.ceil_lt_add_one _
    refine ⟨by linarith only [hl], ?_⟩
    by_cases hn : j = i
    · subst j
      obtain ⟨hi', hq⟩ := Finset.mem_filter.mp hi
      have hzero : k i = 0 := by simp [k, a]
      rw [hzero, Int.cast_zero, add_zero]
      exact (m.width i hi' hq).2
    · apply (m.ordered_lifts hj hi hn (k j) 1 (by
        rw [Int.cast_one]
        change left j m.offset + k j ≤ a + 1
        linarith only [hu])).trans
      rw [Int.cast_one]
  · exact ⟨0, fun _ => 0, fun j hj => (h ⟨j, hj⟩).elim⟩

end Movement
end MoveEndpoints
end PeriodicEuler
end
end
