-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Waves

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace ShockMesh

set_option autoImplicit false

/-! The final partition in the proof of Theorem 4.1. We charge both length
and variation to the same measure. Stop just beyond the first quarter-mesh
of charge, allowing the atom at the crossing to have arbitrary mass. -/

section Line

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {good : ℝ → Prop} {a b ζ : ℝ}

/-- Choose one cell. The point x is only a candidate for distinction.
Even when the crossing is the right endpoint b, there is a candidate
inside the cell, since in that case the entire cell is small. -/
private theorem step (hd : ∀ l r : ℝ, l < r → ∃ d ∈ Ioo l r, good d)
    (hz : 0 < ζ) (hab : a < b) (hb : good b) :
    ∃ d ∈ Ioc a b, good d ∧ (d = b ∨ ζ / 4 ≤ ν.real (Ico a d)) ∧
      ∃ x ∈ Ico a d, ν.real (Ico a d) ≤ ζ / 2 + ν.real {x} := by
  let s := {y ∈ Icc a b | ν.real (Ico a y) ≤ ζ / 4}
  have ha : a ∈ s := ⟨⟨le_rfl, hab.le⟩, by simp; positivity⟩
  have hbd : b ∈ upperBounds s := fun _ hy => hy.1.2
  let c := sSup s
  have hac : a ≤ c := le_csSup ⟨b, hbd⟩ ha
  have hcb : c ≤ b := csSup_le ⟨a, ha⟩ hbd
  obtain ⟨U, hu, ho, _, hsmall⟩ := (measurableSet_singleton c).exists_isOpen_sdiff_lt
    (measure_ne_top ν _) (ENNReal.ofReal_pos.mpr (show 0 < ζ / 4 by positivity)).ne'
  have hu' : ν.real (U \ {c}) < ζ / 4 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ζ / 4)]
      using (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr hsmall
  obtain ⟨l, r, ⟨hl, hr⟩, hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hu (mem_singleton c)))
  obtain ⟨y, hy, hly⟩ := exists_lt_of_lt_csSup (show s.Nonempty from ⟨a, ha⟩) hl
  have small (d : ℝ) (hdr : d ≤ r) : ν.real (Ico a d \ {c}) ≤ ζ / 2 := by
    have sub : Ico a d \ {c} ⊆ Ico a y ∪ (U \ {c}) := by
      rintro z ⟨⟨haz, hzd⟩, hne⟩
      rcases lt_or_ge z y with h | h
      · exact Or.inl ⟨haz, h⟩
      · exact Or.inr ⟨hU ⟨hly.trans_le h, hzd.trans_le hdr⟩, hne⟩
    have hh := (measureReal_mono (μ := ν) sub).trans (measureReal_union_le _ _)
    linarith only [hh, hy.2, hu']
  rcases hcb.eq_or_lt with he | hlt
  · refine ⟨b, ⟨hab, le_rfl⟩, hb, Or.inl rfl, a, ⟨le_rfl, hab⟩, ?_⟩
    have hs := small b (he ▸ hr.le)
    rw [sdiff_singleton_eq_self (by simp [he])] at hs
    exact hs.trans (le_add_of_nonneg_right measureReal_nonneg)
  · obtain ⟨d, ⟨hcd, hdr⟩, hd'⟩ := hd c (min r b) (lt_min hr hlt)
    obtain ⟨hdr', hdb⟩ := lt_min_iff.mp hdr
    have had := hac.trans_lt hcd
    refine ⟨d, ⟨had, hdb.le⟩, hd', Or.inr ?_, c, ⟨hac, hcd⟩, ?_⟩
    · exact le_of_not_gt fun h => hcd.not_ge
        (le_csSup ⟨b, hbd⟩ (show d ∈ s from ⟨⟨had.le, hdb.le⟩, h.le⟩))
    · have hs := small d hdr'.le
      rw [measureReal_sdiff (μ := ν) (s₁ := Ico a d)
        (singleton_subset_iff.mpr ⟨hac, hcd⟩) (measurableSet_singleton c)] at hs
      linarith only [hs]

/-- The budget decreases on every nonterminal step. -/
private theorem line_aux (hd : ∀ l r : ℝ, l < r → ∃ d ∈ Ioo l r, good d)
    (hz : 0 < ζ) (hb : good b) (k : ℕ) (hab : a < b)
    (hcost : ν.real (Ico a b) < k * (ζ / 4)) :
    ∃ (n : ℕ) (u : ℕ → ℝ), u 0 = a ∧ u n = b ∧
      n * ζ ≤ ζ + 4 * ν.real (Ico a b) ∧
      ∀ i < n, u i < u (i+1) ∧ good (u (i+1)) ∧
        ∃ x ∈ Ico (u i) (u (i+1)), ν.real (Ico (u i) (u (i+1))) ≤ ζ / 2 + ν.real {x} := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hcost
    exact (not_lt_of_ge measureReal_nonneg hcost).elim
  | succ k ih =>
    obtain ⟨d, ⟨had, hdb⟩, hgood, hpay, hcell⟩ := step (ν := ν) hd hz hab hb
    by_cases he : d = b
    · subst d
      refine ⟨1, fun i => if i = 0 then a else b, rfl, rfl, ?_, ?_⟩
      · rw [Nat.cast_one, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · intro i hi
        have : i = 0 := by omega
        subst i
        exact ⟨had, hgood, hcell⟩
    · have hpay := hpay.resolve_left he
      have hsplit : ν.real (Ico a b) = ν.real (Ico a d) + ν.real (Ico d b) := by
        rw [← Ico_union_Ico_eq_Ico had.le hdb,
          measureReal_union (μ := ν) (s₁ := Ico a d) (s₂ := Ico d b)
            (disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1) measurableSet_Ico]
      rw [Nat.cast_succ] at hcost
      obtain ⟨n, u, hu, hub, hcount, hcells⟩ := ih (lt_of_le_of_ne hdb he)
        (by linarith only [hcost, hsplit, hpay])
      let v : ℕ → ℝ := fun i => Nat.casesOn i a u
      refine ⟨n+1, v, rfl, hub, ?_, ?_⟩
      · rw [Nat.cast_succ]
        linarith only [hcount, hsplit, hpay]
      · rintro (_ | i) hi
        · have hv : v (0+1) = d := hu
          rw [hv]
          exact ⟨had, hgood, hcell⟩
        · exact hcells i (Nat.lt_of_succ_lt_succ hi)

end Line

private def rep (a : ℝ) (x : Circle) : ℝ := AddCircle.equivIco (1 : ℝ) a x

private theorem rep_meas (a : ℝ) : Measurable (rep a) :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) a).measurable

private theorem rep_image {a : ℝ} {s : Set ℝ} (hs : s ⊆ Ico a (a+1)) :
    rep a ⁻¹' s = (fun y : ℝ => (y : Circle)) '' s := by
  ext x
  constructor
  · intro hx
    exact ⟨rep a x, hx, AddCircle.coe_equivIco⟩
  · rintro ⟨y, hy, rfl⟩
    change rep a (y : Circle) ∈ s
    rwa [show rep a (y : Circle) = y from AddCircle.equivIco_coe_of_mem (hs hy)]

private theorem dense_good {bad : Set Circle} (h : volume bad = 0)
    (l r : ℝ) (hl : l < r) : ∃ d ∈ Ioo l r, (d : Circle) ∉ bad := by
  have he : ∀ᵐ x : Circle, x ∉ bad := ae_iff.mpr (by simpa using h)
  have hg := (AddCircle.measurePreserving_mk 1 l).quasiMeasurePreserving.ae he
  have hf : ∃ᵐ d ∂volume.restrict (Ioc l (l+1)), d ∈ Ioo l (min r (l+1)) := by
    apply frequently_ae_mem_iff.mpr
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr
      (show Ioo l (min r (l+1)) ⊆ Ioc l (l+1) from
        fun _ hx => ⟨hx.1, hx.2.le.trans (min_le_right _ _)⟩)]
    exact ((Measure.measure_Ioo_pos volume).mpr (lt_min hl (by linarith))).ne'
  obtain ⟨d, ⟨hld, hdr⟩, hd⟩ := (hf.and_eventually hg).exists
  exact ⟨d, ⟨hld, hdr.trans_le (min_le_left _ _)⟩, hd⟩

variable {μ : Measure Circle} {bad : Set Circle} {ζ : ℝ}

/-- A full lifted period with good endpoints. The indices of the cells
are 0 through n-1. The candidate point only gets marked above ζ/2. -/
structure Mesh (μ : Measure Circle) (bad : Set Circle) (ζ : ℝ) where
  n : ℕ
  cut : ℕ → ℝ
  point : ℕ → Circle
  positive : 0 < ζ
  period : cut n = cut 0 + 1
  ordered : ∀ i < n, cut i < cut (i+1)
  good : ∀ i ≤ n, (cut i : Circle) ∉ bad
  diffuse : ∀ i ≤ n, μ {(cut i : Circle)} = 0
  cost : (n : ℝ) * ζ ≤ ζ + 4 * (μ.real univ + 1)
  candidate : ∀ i < n, point i ∈ (fun y : ℝ => (y : Circle)) '' Ico (cut i) (cut (i+1)) ∧
    μ.real ((fun y : ℝ => (y : Circle)) '' Ico (cut i) (cut (i+1))) +
      (cut (i+1) - cut i) ≤ ζ / 2 + μ.real {point i}

private theorem ordered_le {u : ℕ → ℝ} {n i j : ℕ}
    (h : ∀ k < n, u k < u (k+1)) (hij : i ≤ j) (hj : j ≤ n) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h k hj).le

/-- The forbidden set can be any Lebesgue null set. We also exclude all
atoms automatically, including at the seam. -/
theorem exists_mesh (μ : Measure Circle) [IsFiniteMeasure μ]
    (hbad : volume bad = 0) (hz : 0 < ζ) : Nonempty (Mesh μ bad ζ) := by
  let exc := bad ∪ {x : Circle | 0 < μ {x}}
  have hat : {x : Circle | 0 < μ {x}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (As := fun y : Circle => {y})
      (fun y => measurableSet_singleton y) (fun _ _ h => disjoint_singleton.mpr h)
  have he : volume exc = 0 := measure_union_null hbad (hat.measure_zero volume)
  obtain ⟨a, _, ha⟩ := dense_good he 0 1 zero_lt_one
  have hb : ((a+1 : ℝ) : Circle) ∉ exc := by rwa [AddCircle.coe_add_period]
  let I := Ico a (a+1)
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  let ν := μ.map (rep a) + volume.restrict I
  have charge (s : Set ℝ) (hs : MeasurableSet s) (hI : s ⊆ I) :
      ν.real s = μ.real ((fun y : ℝ => (y : Circle)) '' s) + volume.real s := by
    unfold ν
    rw [measureReal_add_apply, measureReal_restrict_apply hs, inter_eq_left.mpr hI,
      measureReal_def, Measure.map_apply (rep_meas a) hs, rep_image hI]
    rfl
  obtain ⟨k, hk⟩ := exists_nat_gt (ν.real I / (ζ / 4))
  obtain ⟨n, u, hu, hv, hc, cells⟩ := line_aux (ν := ν) (good := fun x => (x : Circle) ∉ exc)
    (dense_good he) hz hb k (show a < a + 1 by linarith)
    ((div_lt_iff₀ (by positivity : 0 < ζ / 4)).mp hk)
  have hm (i) (hi : i < n) := (cells i hi).1
  have hg (i) (hi : i ≤ n) : (u i : Circle) ∉ exc := by
    cases i with
    | zero => rwa [hu]
    | succ j => exact (cells j hi).2.1
  choose! x hx hx' using fun i hi => (cells i hi).2.2
  refine ⟨⟨n, u, fun i => (x i : Circle), hz, by rw [hu, hv], hm,
    fun i hi h => hg i hi (Or.inl h), fun i hi => nonpos_iff_eq_zero.mp
      (le_of_not_gt fun h => hg i hi (Or.inr h)), ?_, ?_⟩⟩
  · have hI : ν.real I ≤ μ.real univ + 1 := by
      rw [charge I measurableSet_Ico Subset.rfl, Real.volume_real_Ico_of_le (by linarith),
        add_sub_cancel_left]
      exact add_le_add (measureReal_mono (subset_univ _)) le_rfl
    exact hc.trans (by linarith only [hI])
  · intro i hi
    refine ⟨⟨x i, hx i hi, rfl⟩, ?_⟩
    have sub : Ico (u i) (u (i+1)) ⊆ I :=
      Ico_subset_Ico (hu ▸ ordered_le hm (Nat.zero_le i) hi.le : a ≤ u i)
        ((ordered_le hm hi le_rfl).trans_eq hv)
    have h := hx' i hi
    rw [charge _ measurableSet_Ico sub, Real.volume_real_Ico_of_le (hm i hi).le,
      charge _ (measurableSet_singleton _) (singleton_subset_iff.mpr (sub (hx i hi))),
      image_singleton] at h
    simpa [measureReal_def] using h

theorem exists_mesh_countable (μ : Measure Circle) [IsFiniteMeasure μ]
    (hbad : bad.Countable) (hz : 0 < ζ) : Nonempty (Mesh μ bad ζ) :=
  exists_mesh μ (hbad.measure_zero volume) hz

namespace Mesh

variable (m : Mesh μ bad ζ) {i j : ℕ}

def I := Finset.range m.n

@[simp] theorem mem_I : i ∈ m.I ↔ i < m.n := Finset.mem_range

def lift (i : ℕ) := Ico (m.cut i) (m.cut (i+1))
def cell (i : ℕ) := (fun y : ℝ => (y : Circle)) '' m.lift i

theorem length_pos (hi : i ∈ m.I) : 0 < m.cut (i+1) - m.cut i :=
  sub_pos.mpr (m.ordered i (m.mem_I.mp hi))

theorem lift_subset (hi : i ∈ m.I) : m.lift i ⊆ Ico (m.cut 0) (m.cut 0 + 1) := by
  have hi' := m.mem_I.mp hi
  exact Ico_subset_Ico (ordered_le m.ordered (Nat.zero_le i) hi'.le)
    ((ordered_le m.ordered hi' le_rfl).trans_eq m.period)

theorem ordered_cells (hi : i < j) (hj : j ∈ m.I) :
    m.cut (i+1) ≤ m.cut j := ordered_le m.ordered hi (m.mem_I.mp hj).le

theorem cover_lift : (⋃ i ∈ m.I, m.lift i) = Ico (m.cut 0) (m.cut 0 + 1) := by
  have initial_union (k : ℕ) (hk : k ≤ m.n) :
      (⋃ i ∈ Finset.range k, m.lift i) = Ico (m.cut 0) (m.cut k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one]
      change (⋃ i ∈ (↑(insert k (Finset.range k)) : Set ℕ), m.lift i) = _
      rw [Finset.coe_insert, biUnion_insert, union_comm]
      have h := ih (by omega)
      change (⋃ i ∈ (↑(Finset.range k) : Set ℕ), m.lift i) = _ at h
      rw [h]
      exact Ico_union_Ico_eq_Ico (ordered_le m.ordered (Nat.zero_le k) (by omega))
        (m.ordered k hk).le
  exact (initial_union m.n le_rfl).trans (by rw [m.period])

theorem cover : (⋃ i ∈ m.I, m.cell i) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : rep (m.cut 0) x ∈ Ico (m.cut 0) (m.cut 0 + 1) :=
    (AddCircle.equivIco _ _ x).property
  rw [← m.cover_lift] at hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i, hi, rep (m.cut 0) x, hxi, AddCircle.coe_equivIco⟩

private theorem cell_eq (hi : i ∈ m.I) : m.cell i = rep (m.cut 0) ⁻¹' m.lift i :=
  (rep_image (m.lift_subset hi)).symm

theorem measurable (hi : i ∈ m.I) : MeasurableSet (m.cell i) := by
  rw [m.cell_eq hi]
  exact rep_meas _ measurableSet_Ico

theorem disjoint : (m.I : Set ℕ).PairwiseDisjoint m.cell := by
  have aux (k l : ℕ) (hk : k ∈ m.I) (hl : l ∈ m.I) (h : k < l) :
      Disjoint (m.cell k) (m.cell l) := by
    rw [m.cell_eq hk, m.cell_eq hl]
    exact disjoint_left.mpr fun _ hx hy =>
      hx.2.not_ge ((m.ordered_cells h hl).trans hy.1)
  intro k hk l hl hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux k l hk hl h
  · exact (aux l k hl hk h).symm

/-- Each cell also gives an arc in the convention of Waves. -/
def arc (i : ℕ) (hi : i ∈ m.I) : Arc where
  lift := m.lift i
  connected := ordConnected_Ico
  short := by
    intro x hx y hy
    have hx' := (m.lift_subset hi hx).2
    have hy' := (m.lift_subset hi hy).1
    linarith only [hx', hy']
  measurable := m.measurable hi

@[simp] theorem carrier_arc (hi : i ∈ m.I) : (m.arc i hi).carrier = m.cell i := rfl

theorem length_eq (hi : i ∈ m.I) : (m.arc i hi).length = m.cut (i+1) - m.cut i :=
  Real.volume_real_Ico_of_le (m.ordered _ (m.mem_I.mp hi)).le

theorem point_mem (hi : i ∈ m.I) : m.point i ∈ m.cell i :=
  (m.candidate _ (m.mem_I.mp hi)).1

theorem point_inj : InjOn m.point (m.I : Set ℕ) := by
  intro k hk l hl he
  by_contra h
  have hx := m.point_mem hk
  rw [he] at hx
  exact disjoint_left.mp (m.disjoint hk hl h) hx (m.point_mem hl)

/-- Keep precisely the atoms larger than half the mesh. -/
def σ (i : ℕ) := if ζ / 2 < μ.real {m.point i} then μ.real {m.point i} else 0
def mark (i : ℕ) : Set Circle := if ζ / 2 < μ.real {m.point i} then {m.point i} else ∅

theorem mark_subset (hi : i ∈ m.I) : m.mark i ⊆ m.cell i := by
  unfold mark
  split
  · exact singleton_subset_iff.mpr (m.point_mem hi)
  · exact empty_subset _

theorem mark_measurable (i : ℕ) : MeasurableSet (m.mark i) := by
  unfold mark
  split <;> measurability

theorem mark_mass (i : ℕ) : μ.real (m.mark i) = m.σ i := by
  unfold mark σ
  split <;> simp

theorem shock (i : ℕ) : 0 ≤ m.σ i := (m.mark_mass i) ▸ measureReal_nonneg

theorem σ_le (i : ℕ) : m.σ i ≤ μ.real {m.point i} := by
  unfold σ
  split
  · exact le_rfl
  · exact measureReal_nonneg

/-- Simultaneous control of length and absolute mass at the terminal end.
This lets the width estimate use one copy of ζ when the time lag is ≤ 1. -/
theorem combined (hi : i ∈ m.I) :
    μ.real (m.cell i) + (m.arc i hi).length ≤ m.σ i + ζ := by
  rw [m.length_eq hi]
  have h : μ.real (m.cell i) + (m.cut (i+1) - m.cut i) ≤ ζ / 2 + μ.real {m.point i} :=
    (m.candidate i (m.mem_I.mp hi)).2
  unfold σ
  split
  · linarith only [h, m.positive]
  · next hn => linarith only [h, hn]

theorem absolute (hi : i ∈ m.I) : μ.real (m.cell i) ≤ m.σ i + ζ := by
  have h := m.combined hi
  rw [m.length_eq hi] at h
  linarith only [h, m.length_pos hi]

/-- The cardinality input of Compression.Run, with M uniform in time. -/
theorem count {M : ℝ} (hz : ζ ≤ 1) (hM : μ.real univ ≤ M) :
    (m.I.card : ℝ) * ζ ≤ 5 + 4 * M := by
  rw [I, Finset.card_range]
  linarith only [m.cost, hz, hM]

variable [IsFiniteMeasure μ]

theorem other (hi : i ∈ m.I) :
    μ.real (m.cell i \ {m.point i}) + (m.cut (i+1) - m.cut i) ≤ ζ / 2 := by
  rw [measureReal_sdiff (singleton_subset_iff.mpr (m.point_mem hi)) (measurableSet_singleton _)]
  have h : μ.real (m.cell i) + (m.cut (i+1) - m.cut i) ≤ ζ / 2 + μ.real {m.point i} :=
    (m.candidate i (m.mem_I.mp hi)).2
  linarith only [h]

theorem length (hi : i ∈ m.I) : (m.arc i hi).length ≤ ζ := by
  rw [m.length_eq hi]
  have h : 0 ≤ μ.real (m.cell i \ {m.point i}) := measureReal_nonneg
  linarith only [m.other hi, h, m.positive]

/-- All heavy atoms are marked and no cell has two of them. -/
theorem mem_mark_iff (hi : i ∈ m.I) (x : Circle) :
    x ∈ m.mark i ↔ x ∈ m.cell i ∧ ζ / 2 < μ.real {x} := by
  constructor
  · intro hx
    refine ⟨m.mark_subset hi hx, ?_⟩
    unfold mark at hx
    split at hx
    · rwa [mem_singleton_iff.mp hx]
    · exact (notMem_empty _ hx).elim
  · rintro ⟨hx, hbig⟩
    have he : x = m.point i := by
      by_contra hn
      have sub : {x} ⊆ m.cell i \ {m.point i} := singleton_subset_iff.mpr ⟨hx, hn⟩
      linarith only [measureReal_mono (μ := μ) sub, m.other hi, m.length_pos hi, hbig]
    subst x
    simp [mark, hbig]

theorem residual (hi : i ∈ m.I) : μ.real (m.cell i \ m.mark i) ≤ ζ := by
  rw [measureReal_sdiff (m.mark_subset hi) (m.mark_measurable i), m.mark_mass]
  linarith only [m.absolute hi]

theorem sum_σ : ∑ i ∈ m.I, m.σ i ≤ μ.real univ := by
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_measureReal_le_measureReal_univ
    (μ := μ) (fun i hi => m.measurable hi) m.disjoint)
  rw [← m.mark_mass]
  exact measureReal_mono (m.mark_subset hi)

def marked := m.I.filter fun i => ζ / 2 < μ.real {m.point i}

theorem marked_count : (m.marked.card : ℝ) * ζ ≤ 2 * μ.real univ := by
  have lower : ∑ _i ∈ m.marked, ζ / 2 ≤ ∑ i ∈ m.marked, m.σ i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := (Finset.mem_filter.mp hi).2
    simpa [σ, h] using h.le
  have upper : ∑ i ∈ m.marked, m.σ i ≤ μ.real univ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => m.shock i)).trans m.sum_σ
  rw [Finset.sum_const, nsmul_eq_mul] at lower
  linarith only [lower, upper]

theorem marked_image : m.point '' (m.marked : Set ℕ) = {x | ζ / 2 < μ.real {x}} := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (m.cover.symm ▸ mem_univ x :
      x ∈ ⋃ i ∈ m.I, m.cell i)
    have hm := (m.mem_mark_iff hi x).mpr ⟨hxi, hx⟩
    unfold mark at hm
    split at hm
    · next h => exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩, (mem_singleton_iff.mp hm).symm⟩
    · exact (notMem_empty _ hm).elim

omit [IsFiniteMeasure μ] in
/-- Payment by any summable shock list with distinct labels for distinct
positions. The comparison of wave atoms with physical shocks is local. -/
theorem shocks {ι : Type*} {F : Budget.Shocks ι} {r : ℝ} {label : Circle → ι}
    (hinj : Function.Injective label)
    (hsize : ∀ x, μ.real {x} ≤ |F.strength r (label x)|)
    (hs : Summable (fun k => |F.strength r k| ^ 3)) :
    ∑ i ∈ m.I, m.σ i ^ 3 ≤ F.cubes r := by
  classical
  let f := label ∘ m.point
  have hi : InjOn f (m.I : Set ℕ) := fun _ hx _ hy he => m.point_inj hx hy (hinj he)
  have h := hs.sum_le_tsum (m.I.image f) (fun _ _ => pow_nonneg (abs_nonneg _) _)
  rw [Finset.sum_image hi] at h
  exact (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (m.shock i) ((m.σ_le i).trans (hsize _)) 3).trans h

theorem atom_cubes :
    ∑ i ∈ m.I, m.σ i ^ 3 ≤ ∑' x : Circle, μ.real {x} ^ 3 := by
  classical
  have hs : Summable (fun x : Circle => μ.real {x} ^ 3) := by
    refine summable_of_sum_le (c := μ.real univ ^ 3)
      (fun _ => pow_nonneg measureReal_nonneg _) fun s => ?_
    refine (Compression.sum_cubes_le_cube (fun _ _ => measureReal_nonneg)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => measureReal_nonneg) ?_ 3)
    exact sum_measureReal_le_measureReal_univ (fun x _ => measurableSet_singleton x)
      (fun _ _ _ _ h => disjoint_singleton.mpr h)
  have h := hs.sum_le_tsum (m.I.image m.point) (fun _ _ => pow_nonneg measureReal_nonneg _)
  rw [Finset.sum_image m.point_inj] at h
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (m.shock i) (m.σ_le i) 3).trans h

end Mesh

/-- Canonical shock position for Budget.Shocks.ofFlow. This is independent
of the seam chosen to make both terminal endpoints good. -/
def position : Circle ≃ Ico (0 : ℝ) 1 :=
  (AddCircle.equivIco (1 : ℝ) 0).trans (Equiv.subtypeEquivRight (fun x => by simp))

theorem position_coe (x : Circle) : ((position x : ℝ) : Circle) = x :=
  AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x)

theorem atom_mass (ω : SignedMeasure Circle) (x : Circle) :
    ω.totalVariation.real {x} = |ω {x}| := by
  rw [measureReal_def, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_apply_singleton]
  simp

namespace Mesh

variable {ω : SignedMeasure Circle} (m : Mesh ω.totalVariation bad ζ)

/-- The distinguished atom contributes exactly its unsigned size to net
compression, by the sign of shocks in this family. -/
theorem approx (hsign : ∀ x, ω {x} ≤ 0) {i : ℕ} (hi : i ∈ m.I) :
    |-ω (m.cell i) - m.σ i| ≤ ζ := by
  have he : m.σ i = -ω (m.mark i) := by
    unfold σ mark
    split
    · rw [atom_mass, abs_of_nonpos (hsign _)]
    · simp
  have h := ω.of_add_of_sdiff (m.mark_measurable i) (m.measurable hi) (m.mark_subset hi)
  have cancel (a b : ℝ) : -(a + b) - -a = -b := by ring
  rw [he, ← h, cancel, abs_neg]
  exact (ω.norm_le_totalVariation _).trans (m.residual hi)

/-- For the physical budget the only pointwise comparison needed is
that the velocity drop dominates the compression in this one family.
For instance this follows by adding the two nonpositive wave atoms. -/
theorem shocks_ofFlow {U : Flow} {speed : ScalarField} {r : ℝ}
    (hsign : ∀ x, ω {x} ≤ 0)
    (hjump : ∀ x ∈ Ico (0 : ℝ) 1, field U velocity r x -
      Function.leftLim (field U velocity r) x ≤ ω {(x : Circle)})
    (hs : Summable (fun k => |(Budget.Shocks.ofFlow U speed).strength r k| ^ 3)) :
    ∑ i ∈ m.I, m.σ i ^ 3 ≤ (Budget.Shocks.ofFlow U speed).cubes r := by
  refine m.shocks position.injective (fun x => ?_) hs
  have h := hjump (position x) (position x).property
  rw [position_coe] at h
  rw [atom_mass, abs_of_nonpos (hsign x)]
  exact le_trans (by linarith only [h] :
    -ω {x} ≤ Function.leftLim (field U velocity r) (position x) -
      field U velocity r (position x)) ((le_max_left _ 0).trans (le_abs_self _))

/-- Replace the true terminal length and variation in the width estimate. -/
theorem width {τ : ℝ} (hshort : τ ≤ 1) {i : ℕ} (hi : i ∈ m.I) :
    (m.arc i hi).length + τ * ω.totalVariation.real (m.cell i) ≤ ζ + τ * m.σ i := by
  have h : m.σ i ≤ ω.totalVariation.real (m.cell i) := by
    rw [← m.mark_mass]
    exact measureReal_mono (m.mark_subset hi)
  linarith only [m.combined hi, mul_le_mul_of_nonneg_right hshort (sub_nonneg.mpr h)]

end Mesh

/-- Choose the final time before choosing the mesh. At almost every time
in the budget interval the same conclusion works for every admissible
family, forbidden set and precision. The two pointwise hypotheses say
that wave atoms are compressive and bounded by the velocity drop. -/
theorem ae_partition {U : Flow} {speed : ScalarField} {c s t : ℝ}
    (h : (Budget.Shocks.ofFlow U speed).OnInterval c s t) :
    ∀ᵐ r ∂volume.restrict (Icc s t), ∀ (ω : SignedMeasure Circle) (M : ℝ),
      ω.totalVariation.real univ ≤ M → (∀ x, ω {x} ≤ 0) →
      (∀ x ∈ Ico (0 : ℝ) 1, field U velocity r x -
        Function.leftLim (field U velocity r) x ≤ ω {(x : Circle)}) →
      ∀ bad : Set Circle, volume bad = 0 → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
      ∃ m : Mesh ω.totalVariation bad ζ,
        (∀ i ∈ m.I, |-ω (m.cell i) - m.σ i| ≤ ζ) ∧
        (∑ i ∈ m.I, m.σ i ^ 3 ≤ (Budget.Shocks.ofFlow U speed).cubes r) ∧
        (m.I.card : ℝ) * ζ ≤ 5 + 4 * M := by
  filter_upwards [h.sum_le] with r hr
  intro ω M hM hsign hjump bad hbad ζ hz hsmall
  obtain ⟨m⟩ := exists_mesh ω.totalVariation hbad hz
  exact ⟨m, fun _ hi => m.approx hsign hi, m.shocks_ofFlow hsign hjump hr.1, m.count hsmall hM⟩

section Compression
open Compression

variable {ω : SignedMeasure Circle} {p : Scale} (m : Mesh ω.totalVariation bad p.ζ)

/-- The hypotheses on the remaining strip estimates use the length
and total variation of the actual terminal arc. -/
theorem Mesh.geometry (hsign : ∀ x, ω {x} ≤ 0) {i : ℕ} (hi : i ∈ m.I)
    {v : Strip} (hT : v.T = -ω (m.cell i)) (hσ : v.σ = m.σ i)
    (hS : 0 ≤ v.S) (hplus : 0 ≤ v.plus)
    (hnet : v.minus - v.plus ≤ v.T + p.A * v.S + p.ε)
    (hwidth : v.D ≤ p.C * ((m.arc i hi).length + p.τ * ω.totalVariation.real (m.cell i) +
      p.τ * v.S) + p.ε)
    (hlen : v.len ≤ p.C * v.D + p.ε) : Strip.Geometry p v := by
  refine ⟨hσ.symm ▸ m.shock i, hS, hplus, ?_, hnet, ?_, hlen⟩
  · rw [hT, hσ]
    exact m.approx hsign hi
  · rw [hσ]
    exact hwidth.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (m.width p.short hi) le_rfl) p.Cpos.le) le_rfl)

/-- Direct forms of the two global mesh fields of Compression.Run. -/
theorem Mesh.run_bounds {ι : Type*} {F : Budget.Shocks ι} {r M : ℝ}
    {label : Circle → ι} {X : ℕ → Strip}
    (hM : ω.totalVariation.real univ ≤ M)
    (hσ : ∀ i ∈ m.I, (X i).σ = m.σ i)
    (hinj : Function.Injective label)
    (hsize : ∀ x, |ω {x}| ≤ |F.strength r (label x)|)
    (hs : Summable (fun k => |F.strength r k| ^ 3)) :
    (∑ i ∈ m.I, (X i).σ ^ 3 ≤ F.cubes r) ∧ (m.I.card : ℝ) * p.ζ ≤ 5 + 4 * M := by
  have hz : p.ζ ≤ 1 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (p.mesh.trans p.short) 2
    rwa [Real.sq_sqrt p.hζ, one_pow] at h
  refine ⟨?_, m.count hz hM⟩
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun x : ℝ => x ^ 3) (hσ i hi))]
  exact m.shocks hinj (fun x => (atom_mass ω x).trans_le (hsize x)) hs

end Compression

end ShockMesh
end PeriodicEuler
end
end
