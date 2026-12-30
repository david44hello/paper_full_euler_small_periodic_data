-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CompressionLink
public import PeriodicEuler.Jump
public import PeriodicEuler.Limits

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace CompressionLink

set_option autoImplicit false

/-! Lemma 4.6. Discard a small open neighborhood of the two projected
ends of the lift. The remaining compact set on the line can be enclosed
by good endpoints strictly inside the lift. This works across the seam,
including when both ends project to the same point. -/

/-- Closed, nondegenerate lifts of less than a period with good endpoints. -/
def GoodEnds (g : Set ℝ) (i : Arc) : Prop :=
  ∃ a ∈ g, ∃ b ∈ g, a < b ∧ b - a < 1 ∧ i.lift = Icc a b

variable {ν : WaveMass} {g : Set ℝ}

private theorem small_open_pair (hν : NoAtoms (ν : Measure Circle)) (x y : Circle)
    {r : ℝ} (hr : 0 < r) :
    ∃ U : Set Circle, x ∈ U ∧ y ∈ U ∧ IsOpen U ∧ (ν : Measure Circle).real U < r := by
  have : NullSingletonClass (ν : Measure Circle) :=
    ⟨fun z => nonpos_iff_eq_zero.mp (not_lt.mp fun hp =>
      hν.not_isAtom {z} (Measure.isAtom_singleton_iff.mpr hp))⟩
  have hzero : (ν : Measure Circle) {x, y} = 0 :=
    (finite_singleton y |>.insert x).measure_zero _
  obtain ⟨U, hs, ho, hU⟩ := Set.exists_isOpen_lt_of_lt {x, y} (ENNReal.ofReal r)
    (hzero.trans_lt (ENNReal.ofReal_pos.mpr hr))
  refine ⟨U, hs (by simp), hs (by simp), ho, ?_⟩
  rwa [← ENNReal.ofReal_lt_ofReal_iff hr, ofReal_measureReal]

/-- Choose either endpoint convention for the output interval. The open
interval alone covers the part of the original lift outside the discarded set. -/
theorem exists_shortening_of_intervals (hν : NoAtoms (ν : Measure Circle)) (hg : Dense g)
    {good : Arc → Prop}
    (make : ∀ a ∈ g, ∀ b ∈ g, a < b → b - a < 1 →
      ∃ i : Arc, good i ∧ Ioo a b ⊆ i.lift ∧ i.lift ⊆ Icc a b)
    (j : Arc) (hj : 0 < WaveMass.amount ν j) {e : ℝ} (he : 0 < e) :
    ∃ i : Arc, good i ∧ i.lift ⊆ interior j.lift ∧ i.carrier ⊆ j.carrier ∧
      i.length ≤ j.length ∧ 0 < WaveMass.amount ν i ∧
      WaveMass.amount ν j < WaveMass.amount ν i + e := by
  let q : ℝ → Circle := fun x => x
  have hq : Continuous q := AddCircle.continuous_mk' (1 : ℝ)
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := nonempty_of_measureReal_ne_zero hj.ne'
  have hl : BddBelow j.lift := ⟨z - 1, fun x hx => by linarith only [j.short z hz x hx]⟩
  have hu : BddAbove j.lift := ⟨z + 1, fun x hx => by linarith only [j.short x hx z hz]⟩
  let l := sInf j.lift
  let u := sSup j.lift
  have hsub : j.lift ⊆ Icc l u := subset_Icc_csInf_csSup hl hu
  have hc : IsConnected j.lift := ⟨⟨z, hz⟩, j.connected.isPreconnected⟩
  have hin : Ioo l u ⊆ j.lift := hc.Ioo_csInf_csSup_subset hl hu
  obtain ⟨U, hleft, hright, ho, hU⟩ :=
    small_open_pair hν (q l) (q u) (lt_min he hj)
  obtain ⟨hUe, hUj⟩ := lt_min_iff.mp hU
  let K := Icc l u \ (q ⁻¹' U)
  have hK : IsCompact K := isCompact_Icc.diff (ho.preimage hq)
  have hne : K.Nonempty := by
    by_contra hn
    apply hUj.not_ge
    refine measureReal_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact by_contra fun h => hn ⟨x, hsub hx, h⟩
  obtain ⟨x, hx⟩ := hK.exists_isLeast hne
  obtain ⟨y, hy⟩ := hK.exists_isGreatest hne
  have hlx : l < x := hx.1.1.1.lt_of_ne fun h => hx.1.2 (h ▸ hleft)
  have hyu : y < u := hy.1.1.2.lt_of_ne fun h => hy.1.2 (h.symm ▸ hright)
  obtain ⟨a, ha, hla, hax⟩ := hg.exists_between hlx
  obtain ⟨b, hb, hyb, hbu⟩ := hg.exists_between hyu
  have hab := (hax.trans_le (hx.2 hy.1)).trans hyb
  have hinside : Icc a b ⊆ interior j.lift :=
    (Icc_subset_Ioo hla hbu).trans (interior_maximal hin isOpen_Ioo)
  have hspan : b - a < 1 := by
    obtain ⟨w, hw, hwa⟩ := exists_lt_of_csInf_lt hc.nonempty hla
    have hb' := hin ⟨hla.trans hab, hbu⟩
    exact (sub_lt_sub_left hwa b).trans_le (j.short b hb' w hw)
  obtain ⟨i, hi, hinner, houter⟩ := make a ha b hb hab hspan
  have his : i.lift ⊆ j.lift := houter.trans (hinside.trans interior_subset)
  have hlen : i.length ≤ j.length :=
    measureReal_mono his ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
  have hcover : j.carrier ⊆ i.carrier ∪ U := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases htU : q t ∈ U
    · exact Or.inr htU
    have htK : t ∈ K := ⟨hsub ht, htU⟩
    exact Or.inl ⟨t, hinner ⟨hax.trans_le (hx.2 htK), (hy.2 htK).trans_lt hyb⟩, rfl⟩
  have hmass : WaveMass.amount ν j ≤ WaveMass.amount ν i + (ν : Measure Circle).real U :=
    (measureReal_mono hcover).trans (measureReal_union_le _ _)
  exact ⟨i, hi, houter.trans hinside, image_mono his, hlen,
    by linarith only [hmass, hUj], hmass.trans_lt (add_lt_add_right hUe _)⟩

/-- A positive-mass arc can be shortened to a closed lift with positive mass
retained, even when the requested tolerance exceeds the original mass. -/
theorem exists_shortening (hν : NoAtoms (ν : Measure Circle)) (hg : Dense g)
    (j : Arc) (hj : 0 < WaveMass.amount ν j) {e : ℝ} (he : 0 < e) :
    ∃ i : Arc, GoodEnds g i ∧ i.lift ⊆ interior j.lift ∧ i.carrier ⊆ j.carrier ∧
      i.length ≤ j.length ∧ 0 < WaveMass.amount ν i ∧
      WaveMass.amount ν j < WaveMass.amount ν i + e := by
  refine exists_shortening_of_intervals hν hg ?_ j hj he
  intro a ha b hb hab hspan
  exact ⟨closedArc a b hspan.le, ⟨a, ha, b, hb, hab, hspan, rfl⟩,
    Ioo_subset_Icc_self, Subset.rfl⟩

/-- Supply the shortening field for any predicate admitting positive-mass
closed arcs with endpoints in the dense set. -/
theorem Shortening.of_dense_of_good (hν : NoAtoms (ν : Measure Circle)) (hg : Dense g)
    {good : Arc → Prop} (hgood : ∀ i, GoodEnds g i → 0 < WaveMass.amount ν i → good i) :
    Shortening ν good := by
  intro j hj e he
  obtain ⟨i, hi, _, hs, hl, hp, hm⟩ := exists_shortening hν hg j hj he
  exact ⟨i, hgood i hi hp, hs, hl, hm.le⟩

/-- Use with `AtTime.good := GoodEnds g`. -/
theorem Shortening.of_dense (hν : NoAtoms (ν : Measure Circle)) (hg : Dense g) :
    Shortening ν (GoodEnds g) :=
  Shortening.of_dense_of_good hν hg fun _ hi _ => hi

/-- The half-open convention used for comparisons on the line in Lemma 3.4. -/
theorem Shortening.of_dense_Ioc (hν : NoAtoms (ν : Measure Circle)) (hg : Dense g) :
    Shortening ν (fun i => Limits.Good g i.lift) := by
  have make (a : ℝ) (ha : a ∈ g) (b : ℝ) (hb : b ∈ g) (hab : a < b) (h : b - a < 1) :
      ∃ i : Arc, Limits.Good g i.lift ∧ Ioo a b ⊆ i.lift ∧ i.lift ⊆ Icc a b := by
    have hop : IsOpenMap (fun x : ℝ => (x : Circle)) := QuotientAddGroup.isOpenMap_coe
    let i : Arc := {
      lift := Ioc a b
      connected := ordConnected_Ioc
      short := fun _ hx _ hy => (sub_le_sub hx.2 hy.1.le).trans h.le
      measurable := by
        rw [← insert_right_Ioo hab, image_insert_eq]
        exact (hop _ isOpen_Ioo).measurableSet.insert _ }
    exact ⟨i, ⟨a, ha, b, hb, h.le, rfl⟩, Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
  intro j hj e he
  obtain ⟨i, hi, _, hs, hl, _, hm⟩ := exists_shortening_of_intervals hν hg
    (good := fun i => Limits.Good g i.lift) make j hj he
  exact ⟨i, hi, hs, hl, hm.le⟩

end CompressionLink
end PeriodicEuler
end
end
