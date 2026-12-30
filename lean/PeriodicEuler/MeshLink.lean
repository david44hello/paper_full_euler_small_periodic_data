-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MirrorBudget
public import PeriodicEuler.CompressionLink
public import PeriodicEuler.Sampling
public import PeriodicEuler.WaveMeasure
public import PeriodicEuler.MoveEndpoints
public import PeriodicEuler.Composite

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace MeshLink

set_option autoImplicit false

/-! The two partitions of Theorem 4.1. The terminal one is a ShockMesh.Mesh.
The initial one permits repeated cuts. All end pieces below are projected
*after* cutting on the line, including when the two labels coincide. -/

def proj (x : ℝ) : Circle := x

private theorem proj_shift (x : ℝ) (k : ℤ) : proj (x + k) = proj x := by
  symm
  apply QuotientAddGroup.eq.mpr
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩

theorem proj_meas {s : Set ℝ} {a : ℝ} (hs : MeasurableSet s)
    (h : s ⊆ Ico a (a+1)) : MeasurableSet (proj '' s) := by
  let rep : Circle → ℝ := fun x => AddCircle.equivIco (1 : ℝ) a x
  have hm : Measurable rep :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) a).measurable
  have he : proj '' s = rep ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change rep (y : Circle) ∈ s
      rwa [show rep (y : Circle) = y from AddCircle.equivIco_coe_of_mem (h hy)]
    · intro hx
      exact ⟨rep x, hx, AddCircle.coe_equivIco⟩
  rw [he]
  exact hm hs

/-- The adjusted initial endpoints of the n strips, in terminal order. -/
structure Division (n : ℕ) where
  cut : ℕ → ℝ
  period : cut n = cut 0 + 1
  ordered : ∀ i < n, cut i ≤ cut (i+1)

namespace Division
variable {n : ℕ} (d : Division n) {i j : ℕ}

theorem mono (h : i ≤ j) (hj : j ≤ n) : d.cut i ≤ d.cut j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (d.ordered k hj)

theorem within (hi : i < n) : Ico (d.cut i) (d.cut (i+1)) ⊆ Ico (d.cut 0) (d.cut 0+1) :=
  Ico_subset_Ico (d.mono (Nat.zero_le _) hi.le) ((d.mono hi le_rfl).trans_eq d.period)

def cell (i : ℕ) : Arc where
  lift := Ico (d.cut (min i n)) (d.cut (min (i+1) n))
  connected := ordConnected_Ico
  short := by
    intro x hx y hy
    have h := (d.mono (min_le_right (i+1) n) le_rfl).trans_eq d.period
    linarith only [hx.2, hy.1, h, d.mono (Nat.zero_le _) (min_le_right i n)]
  measurable := proj_meas measurableSet_Ico (Ico_subset_Ico
    (d.mono (Nat.zero_le _) (min_le_right i n))
    ((d.mono (min_le_right (i+1) n) le_rfl).trans_eq d.period))

theorem lift_eq (hi : i < n) : (d.cell i).lift = Ico (d.cut i) (d.cut (i+1)) := by
  simp only [cell, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]

theorem disjoint :
    (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => (d.cell i).carrier) := by
  intro i hi j hj hne
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  rw [d.lift_eq hi'] at hx
  rw [d.lift_eq hj'] at hy
  have hxy : y = x := by
    let rep : Circle → ℝ := fun z => AddCircle.equivIco (1 : ℝ) (d.cut 0) z
    exact (show rep (y : Circle) = y from AddCircle.equivIco_coe_of_mem
      (d.within hj' hy)).symm.trans ((congrArg rep he).trans
        (AddCircle.equivIco_coe_of_mem (d.within hi' hx)))
  subst y
  rcases lt_or_gt_of_ne hne with h | h
  · exact hx.2.not_ge ((d.mono h hj'.le).trans hy.1)
  · exact hy.2.not_ge ((d.mono h hi'.le).trans hx.1)

/-- A particular translate of a strip. -/
structure Sheet (n : ℕ) where
  idx : ℕ
  valid : idx < n
  shift : ℤ

def lo (f : Sheet n) := d.cut f.idx + f.shift
def hi (f : Sheet n) := d.cut (f.idx+1) + f.shift

theorem span (f : Sheet n) : d.hi f ≤ d.lo f + 1 := by
  unfold lo hi
  linarith only [(d.mono f.valid le_rfl).trans_eq d.period,
    d.mono (Nat.zero_le _) f.valid.le]

theorem sheet_sub (f : Sheet n) :
    proj '' Ico (d.lo f) (d.hi f) ⊆ (d.cell f.idx).carrier := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x - f.shift, ?_, ?_⟩
  · rw [d.lift_eq f.valid]
    exact ⟨le_sub_iff_add_le.mpr hx.1, sub_lt_iff_lt_add.mpr hx.2⟩
  · change proj (x - f.shift) = proj x
    simpa only [sub_add_cancel] using (proj_shift (x - f.shift) f.shift).symm

/-- Locate a point on the line, using either convention at the cuts. -/
theorem locate (x : ℝ) (right : Prop) :
    ∃ f : Sheet n, (right → x ∈ Ico (d.lo f) (d.hi f)) ∧
      (¬ right → x ∈ Ioc (d.lo f) (d.hi f)) := by
  classical
  by_cases h : right
  · let k := ⌊x - d.cut 0⌋
    have h0 : d.cut 0 + k ≤ x := by linarith only [Int.floor_le (x - d.cut 0)]
    have hn : x < d.cut n + k := by
      rw [d.period]
      linarith only [Int.lt_floor_add_one (x - d.cut 0)]
    have ex : ∃ j : ℕ, x < d.cut j + k := ⟨n, hn⟩
    have hm := Nat.find_spec ex
    have hu := Nat.find_min' ex hn
    cases he : Nat.find ex with
    | zero => rw [he] at hm; exact (hm.not_ge h0).elim
    | succ i =>
      rw [he] at hm hu
      have hl := not_lt.mp (Nat.find_min ex (show i < Nat.find ex by omega))
      exact ⟨⟨i, hu, k⟩, fun _ => ⟨hl, hm⟩, fun hn => (hn h).elim⟩
  · let k := ⌈x - d.cut 0⌉ - 1
    have h0 : d.cut 0 + k < x := by
      unfold k
      push_cast
      linarith only [Int.ceil_lt_add_one (x - d.cut 0)]
    have hn : x ≤ d.cut n + k := by
      rw [d.period]
      unfold k
      push_cast
      linarith only [Int.le_ceil (x - d.cut 0)]
    have ex : ∃ j : ℕ, x ≤ d.cut j + k := ⟨n, hn⟩
    have hm := Nat.find_spec ex
    have hu := Nat.find_min' ex hn
    cases he : Nat.find ex with
    | zero => rw [he] at hm; exact (h0.not_ge hm).elim
    | succ i =>
      rw [he] at hm hu
      have hl := not_le.mp (Nat.find_min ex (show i < Nat.find ex by omega))
      exact ⟨⟨i, hu, k⟩, fun hp => (h hp).elim, fun _ => ⟨hl, hm⟩⟩

theorem cover : (⋃ i ∈ Finset.range n, (d.cell i).carrier) = univ := by
  apply eq_univ_of_forall
  intro z
  let x : ℝ := AddCircle.equivIco (1 : ℝ) 0 z
  obtain ⟨f, h, _⟩ := d.locate x True
  exact mem_iUnion₂.mpr ⟨f.idx, Finset.mem_range.mpr f.valid,
    d.sheet_sub f ⟨x, h trivial, AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := z)⟩⟩

/-- The cells carry exactly one period of every finite measure. -/
theorem mass (ν : Measure Circle) [IsFiniteMeasure ν] :
    ∑ i ∈ Finset.range n, ν.real (d.cell i).carrier = ν.real univ := by
  rw [← measureReal_biUnion_finset d.disjoint (fun i _ => (d.cell i).measurable), d.cover]

theorem cut_outside (f : Sheet n) {i : ℕ} (hi : i ≤ n) (k : ℤ) :
    d.cut i + k ≤ d.lo f ∨ d.hi f ≤ d.cut i + k := by
  unfold lo Division.hi
  rcases lt_trichotomy k f.shift with h | rfl | h
  · have he : (k : ℝ) + 1 ≤ f.shift := by exact_mod_cast Int.add_one_le_iff.mpr h
    left
    linarith only [he, (d.mono hi le_rfl).trans_eq d.period,
      d.mono (Nat.zero_le _) f.valid.le]
  · rcases le_or_gt i f.idx with h | h
    · exact Or.inl (add_le_add (d.mono h f.valid.le) le_rfl)
    · exact Or.inr (add_le_add (d.mono h hi) le_rfl)
  · have he : (f.shift : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr h
    right
    linarith only [he, (d.mono f.valid le_rfl).trans_eq d.period,
      d.mono (Nat.zero_le _) hi]

/-- The first and last lifted cells. The middle is the gap between them,
and its closed hull still lies in the test interval whenever nonempty. -/
structure Ends (d : Division n) (j : Arc) where
  first : Sheet n
  last : Sheet n
  bounds : j.lift ⊆ Ico (d.lo first) (d.hi last)
  inside : Icc (d.hi first) (d.lo last) ⊆ j.lift

theorem exists_ends (j : Arc) : Nonempty (d.Ends j) := by
  rcases j.lift.eq_empty_or_nonempty with hempty | ⟨y, hy⟩
  · obtain ⟨f, h, _⟩ := d.locate 0 True
    have hh := (h trivial).1.trans_lt (h trivial).2
    exact ⟨⟨f, f, by rw [hempty]; exact empty_subset _,
      by rw [Icc_eq_empty_of_lt hh]; exact empty_subset _⟩⟩
  have hl : BddBelow j.lift := ⟨y - 1, fun x hx => by linarith only [j.short y hy x hx]⟩
  have hu : BddAbove j.lift := ⟨y + 1, fun x hx => by linarith only [j.short x hx y hy]⟩
  obtain ⟨f, hf, _⟩ := d.locate (sInf j.lift) True
  obtain ⟨g, hg, hg'⟩ := d.locate (sSup j.lift) (sSup j.lift ∈ j.lift)
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · intro x hx
    refine ⟨(hf trivial).1.trans (csInf_le hl hx), ?_⟩
    by_cases hb : sSup j.lift ∈ j.lift
    · exact (le_csSup hu hx).trans_lt (hg hb).2
    · exact (lt_of_le_of_ne (le_csSup hu hx) (fun e => hb (e ▸ hx))).trans_le (hg' hb).2
  · intro x hx
    obtain ⟨l, hl', hlx⟩ := exists_lt_of_csInf_lt (show j.lift.Nonempty from ⟨y, hy⟩)
      ((hf trivial).2.trans_le hx.1)
    by_cases hb : sSup j.lift ∈ j.lift
    · exact j.connected.out hl' hb ⟨hlx.le, hx.2.trans (hg hb).1⟩
    obtain ⟨r, hr', hxr⟩ := exists_lt_of_lt_csSup (show j.lift.Nonempty from ⟨y, hy⟩)
      (hx.2.trans_lt (hg' hb).1)
    exact j.connected.out hl' hr' ⟨hlx.le, hxr.le⟩

def ends (j : Arc) : d.Ends j := (d.exists_ends j).some

namespace Ends
variable {d : Division n} {j : Arc} (e : d.Ends j)

def left := proj '' (j.lift ∩ Ico (d.lo e.first) (d.hi e.first))
def right := proj '' (j.lift ∩ Ico (d.lo e.last) (d.hi e.last) ∩ Ici (d.hi e.first))
def middle := proj '' Ico (d.hi e.first) (d.lo e.last)

theorem left_meas : MeasurableSet e.left :=
  proj_meas (j.connected.measurableSet.inter measurableSet_Ico)
    (inter_subset_right.trans (Ico_subset_Ico le_rfl (d.span e.first)))

theorem right_meas : MeasurableSet e.right :=
  proj_meas ((j.connected.measurableSet.inter measurableSet_Ico).inter measurableSet_Ici)
    (inter_subset_left.trans (inter_subset_right.trans (Ico_subset_Ico le_rfl (d.span e.last))))

theorem left_cell : e.left ⊆ (d.cell e.first.idx).carrier :=
  (image_mono inter_subset_right).trans (d.sheet_sub e.first)

theorem right_cell : e.right ⊆ (d.cell e.last.idx).carrier :=
  (image_mono (inter_subset_left.trans inter_subset_right)).trans (d.sheet_sub e.last)

theorem middle_sub : e.middle ⊆ j.carrier := image_mono (Ico_subset_Icc_self.trans e.inside)

theorem remainder : j.carrier \ e.middle ⊆ e.left ∪ e.right := by
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
  rcases lt_or_ge x (d.hi e.first) with h | h
  · exact Or.inl ⟨x, ⟨hx, (e.bounds hx).1, h⟩, rfl⟩
  have hl := le_of_not_gt (fun h' => hn ⟨x, ⟨h, h'⟩, rfl⟩)
  exact Or.inr ⟨x, ⟨⟨hx, hl, (e.bounds hx).2⟩, h⟩, rfl⟩

open scoped Classical

/-- All intervening labels, including collapsed cells in a nonempty gap. -/
def block := (Finset.range n).filter fun i => d.hi e.first < d.lo e.last ∧
  ∃ k : ℤ, d.hi e.first ≤ d.cut i + k ∧ d.cut (i+1) + k ≤ d.lo e.last

theorem middle_eq : e.middle = ⋃ i ∈ e.block, (d.cell i).carrier := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hl, hr⟩, rfl⟩
    obtain ⟨f, h, _⟩ := d.locate x True
    obtain ⟨ha, hb⟩ := h trivial
    have h₁ : d.hi e.first ≤ d.lo f :=
      (d.cut_outside f e.first.valid e.first.shift).resolve_right (hl.trans_lt hb).not_ge
    have h₂ : d.hi f ≤ d.lo e.last :=
      (d.cut_outside f e.last.valid.le e.last.shift).resolve_left (ha.trans_lt hr).not_ge
    exact mem_iUnion₂.mpr ⟨f.idx, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr f.valid, hl.trans_lt hr, f.shift, h₁, h₂⟩,
      d.sheet_sub f ⟨x, h trivial, rfl⟩⟩
  · intro z hz
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_iUnion₂.mp hz
    obtain ⟨hi, _, k, hl, hr⟩ := Finset.mem_filter.mp hi
    rw [d.lift_eq (Finset.mem_range.mp hi)] at hx
    exact ⟨x + k, ⟨hl.trans (add_le_add hx.1 le_rfl),
      (add_lt_add_left hx.2 _).trans_le hr⟩, proj_shift x k⟩

theorem middle_meas : MeasurableSet e.middle := by
  rw [e.middle_eq]
  exact e.block.finite_toSet.measurableSet_biUnion fun i _ => (d.cell i).measurable

theorem mass (ν : Measure Circle) [IsFiniteMeasure ν] :
    ν.real e.middle = ∑ i ∈ e.block, ν.real (d.cell i).carrier := by
  rw [e.middle_eq]
  exact measureReal_biUnion_finset (d.disjoint.subset (Finset.filter_subset _ _))
    (fun i _ => (d.cell i).measurable)

theorem cut_mem (h : i ∈ e.block) : proj (d.cut i) ∈ j.carrier := by
  obtain ⟨hi, _, k, hl, hr⟩ := Finset.mem_filter.mp h
  exact ⟨_, e.inside ⟨hl, (add_le_add (d.ordered _ (Finset.mem_range.mp hi)) le_rfl).trans hr⟩,
    proj_shift _ _⟩

theorem block_disjoint {j' : Arc} (e' : d.Ends j') (h : Disjoint j.carrier j'.carrier) :
    Disjoint e.block e'.block :=
  Finset.disjoint_left.mpr fun _ hi hi' => disjoint_left.mp h (e.cut_mem hi) (e'.cut_mem hi')

def length := volume.real (Ico (d.hi e.first) (d.lo e.last))

theorem length_le : e.length ≤ j.length := by
  exact measureReal_mono (Ico_subset_Icc_self.trans e.inside)
    (measure_ne_top_of_subset e.bounds (by finiteness))

end Ends
end Division


open Compression (Initial Strip Scale retained assigned collected)
open CompressionLink (Steps Constants Forward)
open Sampling (Part)

variable {n : ℕ} {p : Scale} {J : Finset Arc} {μ ω : SignedMeasure Circle}
  {bad : Set Circle} {c : Constants} {κ G V : ℝ}

/-- The net traces use the signed wave convention of (L1)–(L3).
D is the maximal width and S the composite source. -/
structure Trace where
  S : ℝ
  D : ℝ
  d₀ : ℝ
  n₀ : ℝ
  d₁ : ℝ
  n₁ : ℝ

/-- There is one composite strip for each terminal cell and one for
the intervening block of each retained test interval. Unused entries
(in particular empty blocks) can be set to zero. -/
structure Data (n : ℕ) where
  moved : Arc → Arc
  div : Division n
  sample : SignedMeasure Circle
  Y : Arc → Trace
  X : ℕ → Trace

namespace Data
variable (d : Data n)

def ends (j : Arc) := d.div.ends (d.moved j)

abbrev minus := d.sample.toJordanDecomposition.negPart
abbrev plus := d.sample.toJordanDecomposition.posPart

def initial (μ : SignedMeasure Circle) (j : Arc) : Initial ℕ where
  len := (d.moved j).length
  q := μ.totalVariation.real (d.moved j).carrier
  plus := μ.toJordanDecomposition.posPart.real (d.moved j).carrier
  first := (d.ends j).first.idx
  last := (d.ends j).last.idx
  left := d.minus.real (d.ends j).left
  right := d.minus.real (d.ends j).right
  middle := -d.sample (d.ends j).middle
  S := (d.Y j).S
  D := (d.Y j).D

theorem net (μ : SignedMeasure Circle) (j : Arc) :
    (d.initial μ j).net = -μ (d.moved j).carrier := by
  rw [μ.apply_eq_posPart_real_sub_negPart_real
    (show MeasurableSet (d.moved j).carrier from (d.moved j).measurable)]
  simp only [Initial.net, initial]
  rw [SignedMeasure.totalVariation, measureReal_add_apply]
  ring

/-- The consequence of endpoint movement needed here. -/
structure Moved (μ : SignedMeasure Circle) (J : Finset Arc) (p : Scale) : Prop where
  disjoint : (J : Set Arc).PairwiseDisjoint (fun j => (d.moved j).carrier)
  loss : ∀ j ∈ J, μ.totalVariation.real j.carrier ≤ μ.totalVariation.real (d.moved j).carrier + p.ζ
  density : ∀ j ∈ J, p.B / 2 * (d.moved j).length ≤ μ.totalVariation.real (d.moved j).carrier

theorem dense (h : d.Moved μ J p) {j : Arc} (hj : j ∈ J) : Initial.Dense p (d.initial μ j) :=
  ⟨measureReal_nonneg, measureReal_nonneg, measureReal_nonneg, h.density j hj⟩

theorem blocks (h : d.Moved μ J p) :
    (J : Set Arc).PairwiseDisjoint (fun j => (d.ends j).block) :=
  fun i hi j hj hne => (d.ends i).block_disjoint (d.ends j) (h.disjoint hi hj hne)

/-- The complement of the middle is paid by the negative Jordan mass
on the two lifted end pieces. -/
theorem ends_bound {j : Arc} {e : ℝ}
    (hc : Sampling.Comparison d.sample μ (d.moved j).carrier e) :
    (d.initial μ j).net ≤ (d.initial μ j).left + (d.initial μ j).right +
      (d.initial μ j).middle + e := by
  let b := d.ends j
  let R := (d.moved j).carrier \ b.middle
  have hR : MeasurableSet R := (d.moved j).measurable.diff b.middle_meas
  have hm : -d.sample R ≤ d.minus.real R := by
    rw [d.sample.apply_eq_posPart_real_sub_negPart_real hR]
    unfold minus
    linarith only [show 0 ≤ d.sample.toJordanDecomposition.posPart.real R from measureReal_nonneg]
  have hh : -d.sample R ≤ d.minus.real b.left + d.minus.real b.right :=
    hm.trans ((measureReal_mono b.remainder).trans (measureReal_union_le _ _))
  have ha : d.sample b.middle + d.sample R = d.sample (d.moved j).carrier :=
    d.sample.of_add_of_sdiff b.middle_meas (d.moved j).measurable b.middle_sub
  rw [d.net]
  change _ ≤ d.minus.real b.left + d.minus.real b.right + -d.sample b.middle + e
  linarith only [ha, hh, (abs_le.mp hc.signed).2]

def piece (j : Arc) :=
  if d.minus.real (d.ends j).left ≤ d.minus.real (d.ends j).right then
    (d.ends j).right else (d.ends j).left

theorem piece_sub (j : Arc) : d.piece j ⊆ (d.moved j).carrier := by
  unfold piece
  split
  · exact image_mono (inter_subset_left.trans inter_subset_left)
  · exact image_mono inter_subset_left

/-- Each assigned interval contributes only its chosen lift, even when the
first and last indices agree. The assignment itself need not be injective. -/
theorem cover (h : d.Moved μ J p) (i : ℕ) :
    collected p J (d.initial μ) i ≤ d.minus.real (d.div.cell i).carrier := by
  have sub : assigned p J (d.initial μ) ⊆ J :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  apply Compression.collected_le_measure (piece := d.piece)
    (cell := fun k => (d.div.cell k).carrier)
  · exact fun j hj k hk hne =>
      (h.disjoint (sub hj) (sub hk) hne).mono (d.piece_sub j) (d.piece_sub k)
  · intro j _
    unfold piece
    split
    · exact (d.ends j).right_meas
    · exact (d.ends j).left_meas
  · intro j _
    unfold Initial.pick piece
    change (if d.minus.real (d.ends j).left ≤ d.minus.real (d.ends j).right then
      (d.ends j).right else (d.ends j).left) ⊆ (d.div.cell
        (if d.minus.real (d.ends j).left ≤ d.minus.real (d.ends j).right then
          (d.ends j).last.idx else (d.ends j).first.idx)).carrier
    split
    · exact (d.ends j).right_cell
    · exact (d.ends j).left_cell
  · intro j _
    simp only [Initial.part, initial, piece]
    split
    · next h => exact (max_eq_right h).le
    · next h => exact (max_eq_left (le_of_not_ge h)).le

end Data

variable (m : ShockMesh.Mesh ω.totalVariation bad p.ζ)

def strip (d : Data m.n) (i : ℕ) : Strip where
  len := (d.div.cell i).length
  minus := d.minus.real (d.div.cell i).carrier
  plus := d.plus.real (d.div.cell i).carrier
  T := -ω (m.cell i)
  σ := m.σ i
  S := (d.X i).S
  D := (d.X i).D

/-- A single enlarged constant H in the primitive inequalities, a single
error e after the final partition has been fixed, and duration a. -/
structure Parameters (p : Scale) where
  H : ℝ
  e : ℝ
  a : ℝ
  one : 1 ≤ H
  nonneg : 0 ≤ e
  lower : p.τ ≤ a
  upper : a ≤ 2 * p.τ
  short : a ≤ 1
  width : 4 * H ^ 2 ≤ p.C
  oscillation : 2 * H ≤ p.A
  fine : 4 * H * e ≤ p.τ * p.ε

/-- Upper (XP), signed trace comparison, and left-end (L2), (L3).
The length and sampled net refer to the actual intervening block. -/
structure Left (b : Parameters p) (t : Trace) (len net : ℝ) : Prop where
  xp : t.d₀ ≤ b.H * len + b.e
  trace : |t.n₀ - net| ≤ b.e
  width : t.D ≤ b.H * (t.d₀ + b.a * |t.n₀| + b.a * t.S) + b.e
  decay : b.a * (-t.n₀) ≤ b.H * (t.d₀ + b.a * t.S) + b.e

/-- Lower (XP), (L1), final trace comparison and terminal (L2).
The incoming trace may differ from the exact net by a source term. -/
structure Right (b : Parameters p) (t : Trace) (len net finalLen finalNet : ℝ) : Prop where
  xp : len ≤ b.H * t.d₀ + b.e
  start : t.d₀ ≤ t.D
  trace : |t.n₀ - net| ≤ b.e
  osc : |t.n₀ - t.n₁| ≤ b.H * t.S + b.e
  terminal : |t.n₁ - finalNet| ≤ b.H * t.S + b.e
  finish : t.d₁ ≤ b.H * finalLen + b.e
  width : t.D ≤ b.H * (t.d₁ + b.a * |t.n₁| + b.a * t.S) + b.e


namespace Parameters
variable (b : Parameters p)

theorem Hpos : 0 < b.H := zero_lt_one.trans_le b.one
theorem time : 0 < b.a := p.hτ.trans_le b.lower
theorem sq : b.H ≤ b.H ^ 2 := by
  nlinarith only [b.one]
theorem coeff : b.H ≤ p.C := by linarith only [b.sq, b.width, b.one]
theorem error : 4 * b.H * b.e ≤ p.ε :=
  b.fine.trans (mul_le_of_le_one_left p.hε p.short)
theorem small : 3 * b.e ≤ p.ε := by
  linarith only [b.error, b.nonneg, mul_le_mul_of_nonneg_right b.one b.nonneg]
theorem le : b.e ≤ p.ε := by linarith only [b.small, b.nonneg]

end Parameters

variable {b : Parameters p} {t : Trace} {l r q x y : ℝ}

/-- At a retained interval the density and Bτ ≥ 32C control the length
by its exact net compression. -/
theorem length_le_net {u : Initial ℕ} (h : Initial.Dense p u)
    (hr : ¬u.q / 4 ≤ u.plus) : u.len ≤ u.net := by
  have hb : 2 * 2 ≤ p.B := by
    apply le_of_mul_le_mul_right _ p.hτ
    linarith only [p.short, p.hC, p.hB]
  linarith only [mul_le_mul_of_nonneg_right hb h.length, h.dense, Initial.twice_net hr]

/-- Divide the left (L3) estimate by the actual duration. -/
theorem Left.middle (h : Left b t l r) (hs : 0 ≤ t.S) (hl : 0 ≤ x) (hle : l ≤ x) :
    -r ≤ p.C / p.τ * x + p.C * t.S + p.ε := by
  have hp := b.Hpos.le
  have hc : b.H ^ 2 ≤ p.C := by linarith only [b.width, sq_nonneg b.H]
  have ht : p.C * x ≤ b.a * (p.C / p.τ * x) := by
    have hd := mul_le_mul_of_nonneg_right b.lower
      (mul_nonneg (div_nonneg p.Cpos.le p.hτ.le) hl)
    rwa [← mul_assoc, mul_div_cancel₀ _ p.hτ.ne'] at hd
  have he : b.H * b.e + b.e + b.a * b.e ≤ b.a * p.ε := by
    linarith only [b.fine, mul_le_mul_of_nonneg_right b.lower p.hε,
      mul_le_mul_of_nonneg_right b.one b.nonneg,
      mul_le_mul_of_nonneg_right b.short b.nonneg, b.nonneg]
  apply le_of_mul_le_mul_left _ b.time
  linarith only [h.decay, mul_le_mul_of_nonneg_left (abs_le.mp h.trace).2 b.time.le,
    mul_le_mul_of_nonneg_left (h.xp.trans (add_le_add
      (mul_le_mul_of_nonneg_left hle hp) le_rfl)) hp,
    mul_le_mul_of_nonneg_right hc hl, ht, he,
    mul_le_mul_of_nonneg_right b.coeff (mul_nonneg b.time.le hs)]

theorem Left.max_width (h : Left b t l r) (hs : 0 ≤ t.S) (hx : 0 ≤ x)
    (hl : l ≤ x) (hr : |r| ≤ 2 * x + b.e) :
    t.D ≤ p.C * (x + t.S) + p.ε := by
  have hn : b.a * |t.n₀| ≤ 2 * x + 2 * b.e := by
    have hh := abs_sub_abs_le_abs_sub t.n₀ r
    linarith only [hh, h.trace, hr, mul_le_of_le_one_left (abs_nonneg t.n₀) b.short]
  have hi : t.d₀ + b.a * |t.n₀| + b.a * t.S ≤
      (b.H + 2) * x + t.S + 3 * b.e := by
    linarith only [hn, h.xp, mul_le_mul_of_nonneg_left hl b.Hpos.le,
      mul_le_of_le_one_left hs b.short]
  have hc : b.H * (b.H + 2) ≤ p.C := by linarith only [b.width, b.sq, b.one]
  linarith only [h.width, mul_le_mul_of_nonneg_left hi b.Hpos.le,
    mul_le_mul_of_nonneg_right hc hx, mul_le_mul_of_nonneg_right b.coeff hs,
    b.error, mul_le_mul_of_nonneg_right b.one b.nonneg]

theorem Right.net (h : Right b t l r x y) (hs : 0 ≤ t.S) :
    -r ≤ -y + p.A * t.S + p.ε := by
  linarith only [(abs_le.mp h.trace).2, (abs_le.mp h.osc).1, (abs_le.mp h.terminal).1,
    mul_le_mul_of_nonneg_right b.oscillation hs, b.small]

theorem Right.length (h : Right b t l r x y) (hd : 0 ≤ t.D) :
    l ≤ p.C * t.D + p.ε :=
  h.xp.trans (add_le_add ((mul_le_mul_of_nonneg_left h.start b.Hpos.le).trans
    (mul_le_mul_of_nonneg_right b.coeff hd)) b.le)

/-- Keep the lag multiplying both variation and sources until after the
terminal trace comparison. -/
theorem Right.max_width (h : Right b t l r x y) (hs : 0 ≤ t.S) (hx : 0 ≤ x)
    (hy : |y| ≤ q) :
    t.D ≤ p.C * (x + p.τ * q + p.τ * t.S) + p.ε := by
  have hn : |t.n₁| ≤ q + b.H * t.S + b.e := by
    linarith only [abs_sub_abs_le_abs_sub t.n₁ y, h.terminal, hy]
  have hq := (abs_nonneg y).trans hy
  have hi : t.d₁ + b.a * |t.n₁| + b.a * t.S ≤
      b.H * x + 2 * p.τ * q + 2 * (b.H + 1) * p.τ * t.S + 2 * b.e := by
    linarith only [h.finish, mul_le_mul_of_nonneg_left hn b.time.le,
      mul_le_mul_of_nonneg_right b.upper hq, mul_le_mul_of_nonneg_right b.upper hs,
      mul_le_mul_of_nonneg_right b.upper (mul_nonneg b.Hpos.le hs),
      mul_le_of_le_one_left b.nonneg b.short]
  have hc : 2 * b.H * (b.H + 1) ≤ p.C := by linarith only [b.width, b.sq]
  have hc' : 2 * b.H ≤ p.C := by linarith only [b.width, b.sq, b.one]
  have hc'' : b.H ^ 2 ≤ p.C := by linarith only [b.width, b.sq, b.one]
  linarith only [h.width, mul_le_mul_of_nonneg_left hi b.Hpos.le,
    mul_le_mul_of_nonneg_right hc'' hx, mul_le_mul_of_nonneg_right hc' (mul_nonneg p.hτ.le hq),
    mul_le_mul_of_nonneg_right hc (mul_nonneg p.hτ.le hs), b.error,
    mul_le_mul_of_nonneg_right b.one b.nonneg, b.nonneg]


section Composite

open Composite (Runs)

variable {R : Runs} {A k ρ η lo C : ℝ}

/-- Read both one-sided traces and the source directly from a composite
strip. This also fixes the convention for the maximum width. -/
def Trace.ofRuns (R : Runs) (A : ℝ) : Trace where
  S := R.sbar A
  D := R.star
  d₀ := R.D 0 (R.T 0)
  n₀ := R.n 0 (R.T 0)
  d₁ := R.D (R.M-1) (R.T R.M)
  n₁ := R.n (R.M-1) (R.T R.M)

/-- Numerical conditions to use Composite.Runs.Estimates in place of
the per-strip (L1)–(L3) hypotheses. The factor M in the error accounts
for all intermediate restarts. -/
structure Compatible (b : Parameters p) (R : Runs) (k ρ η lo C : ℝ) : Prop where
  duration : R.duration = b.a
  small : R.M * k ≤ Composite.Runs.threshold ρ lo C
  width : 2 * (1 + C) ^ 2 ≤ b.H
  decay : (4 / lo + 3) * (1 + C) ≤ b.H
  fine : b.H * (R.M * η) ≤ b.e

namespace Compatible

variable (h : R.Estimates A k ρ η lo C) (g : Compatible b R k ρ η lo C)
include h g

theorem mesh : η ≤ R.M * η ∧ R.M * η ≤ b.e := by
  have hm : (1 : ℝ) ≤ R.M := by exact_mod_cast R.pos
  exact ⟨le_mul_of_one_le_left h.mesh hm,
    (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h.mesh) b.one).trans g.fine⟩

private theorem error :
    R.error A η C ≤ C * b.a * R.sbar A + (1 + C) * (R.M * η) := by
  rw [Composite.Runs.error, g.duration]
  have ha := (mul_le_of_le_one_left h.mesh b.short).trans (g.mesh h).1
  linarith only [mul_le_mul_of_nonneg_left ha h.C_nonneg]

private theorem l2 {d z : ℝ} (hd : 0 ≤ d)
    (hw : R.star ≤ 2 * (d + C * R.duration * (|z| + R.oscillation A η C) + R.error A η C)) :
    R.star ≤ b.H * (d + b.a * |z| + b.a * R.sbar A) + b.e := by
  have hc := h.C_nonneg
  have h₀ : 2 ≤ b.H := by linarith only [g.width, hc, sq_nonneg C]
  have h₁ : 2 * C ≤ b.H := by linarith only [g.width, hc, sq_nonneg C]
  have h₂ : 2 * C * (2 + C) ≤ b.H := by linarith only [g.width]
  have h₃ : 2 * (1 + 2*C) ≤ b.H := by linarith only [g.width, sq_nonneg C]
  have he := mul_nonneg (Nat.cast_nonneg R.M (α := ℝ)) h.mesh
  rw [g.duration, Composite.Runs.oscillation] at hw
  linarith only [hw, g.error h, mul_le_mul_of_nonneg_right h₀ hd,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg b.time.le (abs_nonneg z)),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg b.time.le h.sbar_nonneg),
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he b.short) hc,
    mul_le_mul_of_nonneg_right h₃ he, g.fine]

/-- (XP) at the adjusted start suffices for the middle block. -/
theorem left (xp : R.D 0 (R.T 0) ≤ b.H * l + b.e) (trace : |R.n 0 (R.T 0) - r| ≤ b.e) :
    Left b (Trace.ofRuns R A) l r := by
  have hd := h.nonneg 0 R.pos _ (R.start R.pos)
  obtain ⟨hw, hr⟩ := h.left g.small
  refine ⟨xp, trace, g.l2 h hd hw, ?_⟩
  have hc := h.C_nonneg
  have h₄ : 0 ≤ 4 / lo := div_nonneg (by norm_num) h.c_pos.le
  have h₀ : 4 / lo ≤ b.H := by linarith only [g.decay, hc, mul_nonneg h₄ hc]
  have h₁ : 4 / lo * C + 3 * (1 + C) ≤ b.H := by linarith only [g.decay, h₄]
  have h₂ : 4 / lo * (1 + C) + 3 ≤ b.H := by linarith only [g.decay, hc]
  have he := mul_nonneg (Nat.cast_nonneg R.M (α := ℝ)) h.mesh
  rw [g.duration, Composite.Runs.oscillation] at hr
  simp only [Trace.ofRuns]
  linarith only [hr, mul_le_mul_of_nonneg_left (g.error h) h₄,
    mul_le_mul_of_nonneg_right h₀ hd,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg b.time.le h.sbar_nonneg),
    mul_le_of_le_one_left he b.short, mul_le_mul_of_nonneg_right h₂ he, g.fine]

/-- Proposition 3.5(iii) only charges the last incoming variation.
That term already occurs in the composite source. -/
theorem right (xp : l ≤ b.H * R.D 0 (R.T 0) + b.e) (trace : |R.n 0 (R.T 0) - r| ≤ b.e)
    (terminal : |R.n (R.M-1) (R.T R.M) - y| ≤ C * A ^ 2 * R.V₁ (R.M-1) + η)
    (finish : R.D (R.M-1) (R.T R.M) ≤ b.H * x + b.e) :
    Right b (Trace.ofRuns R A) l r x y := by
  have hm : R.M - 1 < R.M := Nat.sub_lt R.pos zero_lt_one
  have ht : R.T R.M ∈ R.cell (R.M-1) := by
    simpa only [Nat.sub_add_cancel R.pos] using R.finish hm
  have hC : 1 + C ≤ b.H := by linarith only [g.width, h.C_nonneg, sq_nonneg C]
  refine ⟨xp, ?_, trace, ?_, terminal.trans ?_, finish, g.l2 h (h.nonneg _ hm _ ht)
    (h.right g.small).1⟩
  · have hw := (R.sup h.continuous).1
      (show R.width (R.T 0) ∈ R.width '' R.domain from
        ⟨_, left_mem_Icc.mpr R.time, rfl⟩)
    rw [Composite.Runs.width, R.index_first] at hw
    exact hw
  · exact (h.osc_traces R.pos hm (R.start R.pos) ht).trans
      (add_le_add (mul_le_mul_of_nonneg_right hC h.sbar_nonneg) (g.mesh h).2)
  · have hv : A ^ 2 * R.V₁ (R.M-1) ≤ R.sbar A := by
      have hs : R.charge A (R.M-1) ≤ R.sbar A :=
        Finset.single_le_sum (fun _ hi => h.charge_nonneg (Finset.mem_range.mp hi))
          (Finset.mem_range.mpr hm)
      exact (le_add_of_nonneg_left (add_nonneg (h.source_nonneg hm)
        (mul_nonneg (sq_nonneg _) (h.variation _ hm).1))).trans hs
    rw [mul_assoc]
    exact add_le_add ((mul_le_mul_of_nonneg_left hv h.C_nonneg).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC] : C ≤ b.H) h.sbar_nonneg))
      ((g.mesh h).1.trans (g.mesh h).2)

end Compatible
end Composite

/-- The sampling hypotheses are local to each sampling cell. In particular
there is no restart inequality in this input. -/
structure Sample (d : Data n) (μ : SignedMeasure Circle) (b : Parameters p) (V : ℝ) where
  grid : Sampling.Mesh Circle
  W : WaveMass
  C : ℝ
  ε : ℝ
  bound : grid.Sample d.sample μ W C ε
  coeff : 0 ≤ C
  nonneg : 0 ≤ ε
  cap : μ.totalVariation.real univ + C * ε * W.size ≤ V
  fine : (C * W.size + 4) * ε ≤ min b.e p.ζ

namespace Sample
variable {d : Data n} (s : Sample d μ b V)

def loss := (s.C * s.W.size + 4) * s.ε

theorem compare (j : Arc) : Sampling.Comparison d.sample μ j.carrier s.loss :=
  s.bound.arc s.coeff s.nonneg j

include s

theorem exact_cap : μ.totalVariation.real univ ≤ V := by
  have hw : 0 ≤ s.W.size := measureReal_nonneg
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg s.coeff s.nonneg) hw)).trans s.cap

theorem sampled_cap : d.sample.totalVariation.real univ ≤ V :=
  s.bound.period.variation.trans s.cap

theorem restart (j : Arc) :
    d.plus.real j.carrier ≤ WaveMass.amount (Part.positive.mass μ) j + p.ζ :=
  (s.compare j).positive.trans (add_le_add le_rfl (s.fine.trans (min_le_right _ _)))

/-- The absolute net of the middle is bounded via *variation* on the
whole moved arc. No convergence on a varying middle interval is needed. -/
theorem middle_mass (j : Arc) (hr : ¬(d.initial μ j).q / 4 ≤ (d.initial μ j).plus) :
    |d.sample (d.ends j).middle| ≤ 2 * (d.initial μ j).net + b.e := by
  refine (d.sample.norm_le_totalVariation _).trans ?_
  exact (measureReal_mono (d.ends j).middle_sub).trans ((s.compare (d.moved j)).variation.trans
    (add_le_add (Initial.twice_net hr) (s.fine.trans (min_le_left _ _))))

theorem middle (h : d.Moved μ J p) {j : Arc} (hj : j ∈ retained p J (d.initial μ))
    (hs : 0 ≤ (d.Y j).S)
    (hy : Left b (d.Y j) (d.ends j).length (d.sample (d.ends j).middle)) :
    Initial.Geometry p (Finset.range n) (d.initial μ j) := by
  obtain ⟨hc, hn⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj', hr⟩ := Finset.mem_filter.mp hc
  have hd := d.dense h hj'
  have he := (s.fine.trans (min_le_left _ _)).trans b.le
  exact ⟨Finset.mem_range.mpr (d.ends j).first.valid, Finset.mem_range.mpr (d.ends j).last.valid,
    hs, (d.ends_bound (s.compare (d.moved j))).trans (add_le_add le_rfl he),
    hy.middle hs hd.length (d.ends j).length_le,
    hy.max_width hs ((Real.sqrt_nonneg _).trans hn)
      ((d.ends j).length_le.trans (length_le_net hd hr)) (s.middle_mass j hr)⟩

end Sample

/-- Step 2 from the actual initial and terminal slices. -/
theorem geometry (d : Data m.n) (hsign : ∀ z, ω {z} ≤ 0) {i : ℕ} (hi : i ∈ m.I)
    (hs : 0 ≤ (d.X i).S) (hd : 0 ≤ (d.X i).D)
    (hx : Right b (d.X i) (d.div.cell i).length (d.sample (d.div.cell i).carrier)
      (m.arc i hi).length (ω (m.cell i))) :
    Strip.Geometry p (strip m d i) := by
  refine m.geometry hsign hi rfl rfl hs measureReal_nonneg ?_
    (hx.max_width hs measureReal_nonneg (ω.norm_le_totalVariation _)) (hx.length hd)
  have hn := hx.net hs
  rw [d.sample.apply_eq_posPart_real_sub_negPart_real
    (show MeasurableSet (d.div.cell i).carrier from (d.div.cell i).measurable), neg_sub] at hn
  exact hn

/-- The two disjoint families of composite strips. Steps supplies source
nonnegativity as well as the short-strip tests for the eventual budgets. -/
structure Strips (m : ShockMesh.Mesh ω.totalVariation bad p.ζ) (d : Data m.n)
    (μ : SignedMeasure Circle) (J : Finset Arc) (b : Parameters p)
    (c : Constants) (κ G : ℝ) where
  middle : ∀ j ∈ retained p J (d.initial μ),
    Left b (d.Y j) (d.ends j).length (d.sample (d.ends j).middle)
  cells : ∀ i, ∀ hi : i ∈ m.I,
    Right b (d.X i) (d.div.cell i).length (d.sample (d.div.cell i).carrier)
      (m.arc i hi).length (ω (m.cell i))
  middleSteps : Steps c (retained p J (d.initial μ))
    (fun j => (d.Y j).D) (fun j => (d.Y j).S) κ G p.ζ
  cellSteps : Steps c m.I (fun i => (d.X i).D) (fun i => (d.X i).S) κ G p.ζ

/-- The only shock comparison is on individual atoms. The label may
include reflection of the spatial coordinate for the other family. -/
theorem forward {ι : Type*} {F : Budget.Shocks ι} {label : Circle → ι}
    {r M : ℝ} (d : Data m.n) (h : d.Moved μ J p)
    (s : Sample d μ b V) (u : Strips m d μ J b c κ G)
    (small : c.Small p.B κ) (widthTest : c.threshold * κ ≤ p.ρ)
    (cellTest : 8 * c.H ≤ p.density / 2)
    (hM : ω.totalVariation.real univ ≤ M) (hsign : ∀ z, ω {z} ≤ 0)
    (hinj : Function.Injective label) (hsize : ∀ z, |ω {z}| ≤ |F.strength r (label z)|)
    (hsum : Summable (fun i => |F.strength r i| ^ 3)) :
    Nonempty (Forward ℕ c (Part.variation.mass μ) (Part.positive.mass μ) J
      p.B p.K p.A (F.cubes r) κ G V (5 + 4 * M) p.ζ) := by
  obtain ⟨hshock, hcount⟩ := m.run_bounds (X := strip m d) hM (fun _ _ => rfl) hinj hsize hsum
  have tot : d.plus.real univ + d.minus.real univ ≤ V := by
    have ht := s.sampled_cap
    rwa [SignedMeasure.totalVariation, measureReal_add_apply] at ht
  have mass (ν : Measure Circle) [IsFiniteMeasure ν] :
      ∑ i ∈ m.I, ν.real (d.div.cell i).carrier ≤ ν.real univ :=
    (d.div.mass ν).le
  exact ⟨{
    p := p
    I := m.I
    U := d.initial μ
    X := strip m d
    moved := d.moved
    cell := d.div.cell
    threshold := rfl
    factorY := rfl
    factorX := rfl
    precision := rfl
    widthTest := widthTest
    cellTest := cellTest
    moved_disjoint := h.disjoint
    cell_disjoint := d.div.disjoint
    moved_length := fun _ _ => rfl
    moved_plus := fun _ _ => rfl
    cell_length := fun _ _ => rfl
    move := h.loss
    dense := fun _ hj => d.dense h hj
    mid := fun j hj => s.middle h hj (u.middleSteps.nonneg small j hj) (u.middle j hj)
    geom := fun i hi => geometry m d hsign hi (u.cellSteps.nonneg small i hi)
      (u.cellSteps.width i hi) (u.cells i hi)
    cover := fun i _ => d.cover h i
    total := (sum_measureReal_le_measureReal_univ
      (fun j _ => (d.moved j).measurable) h.disjoint).trans s.exact_cap
    minus := (mass d.minus).trans ((le_add_of_nonneg_left measureReal_nonneg).trans tot)
    plus := (mass d.plus).trans ((le_add_of_nonneg_right measureReal_nonneg).trans tot)
    shocks := hshock
    count := hcount
    restart := fun i _ => s.restart (d.div.cell i)
    middleSteps := u.middleSteps
    cellSteps := u.cellSteps }⟩


variable {U : Flow} {M : ℝ}

/-- At a periodic BV slice the physical shock series is summable,
independently of the terminal mesh. -/
theorem summable_shocks (bv : PeriodBV (U r)) (speed : ScalarField) :
    Summable (fun k => |(Budget.Shocks.ofFlow U speed).strength r k| ^ 3) := by
  let ν := (Acoustic.du bv).totalVariation
  have inj : Function.Injective (fun k : Ico (0 : ℝ) 1 => ((k : ℝ) : Circle)) := by
    intro k l h
    apply Subtype.ext
    have hk : (k : ℝ) ∈ Ico (0 : ℝ) (0+1) := by simp
    have hl : (l : ℝ) ∈ Ico (0 : ℝ) (0+1) := by simp
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hk hl).mp h
  refine summable_of_sum_le (c := ν.real univ ^ 3)
    (fun _ => pow_nonneg (abs_nonneg _) _) fun I => ?_
  refine (Compression.sum_cubes_le_cube (fun _ _ => abs_nonneg _)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ 3)
  have hsum : ∑ k ∈ I, ν.real {((k : ℝ) : Circle)} ≤ ν.real univ :=
    sum_measureReal_le_measureReal_univ (fun k _ => measurableSet_singleton _)
      (fun _ _ _ _ hn => disjoint_singleton.mpr (inj.ne hn))
  refine (Finset.sum_le_sum fun k _ => ?_).trans hsum
  rw [show ν.real {((k : ℝ) : Circle)} = |Acoustic.du bv {((k : ℝ) : Circle)}| from
    ShockMesh.atom_mass _ _, Acoustic.du, Acoustic.derivative_singleton]
  change |max (Function.leftLim (field U velocity r) k - field U velocity r k) 0| ≤
    |field U velocity r k - Function.leftLim (field U velocity r) k|
  rw [abs_of_nonneg (le_max_right _ _), abs_sub_comm]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- At an ordinary slice both acoustic atoms are nonpositive. Their sum
is the velocity jump, so either family is paid by the same shock list. -/
theorem atom_bounds (S : Acoustic.Slice (U r))
    (hw : ∀ z, S.β z ≤ 0) (hz : ∀ z, S.α z ≤ 0) (h : ω = S.μw ∨ ω = S.μz) (z : Circle) :
    ω {z} ≤ 0 ∧ Acoustic.du S.bv {z} ≤ ω {z} := by
  rw [← S.balance_point]
  rcases h with rfl | rfl
  · rw [S.μw_singleton]
    exact ⟨hw z, add_le_of_nonpos_right (hz z)⟩
  · rw [S.μz_singleton]
    exact ⟨hz z, add_le_of_nonpos_left (hw z)⟩

/-- Physical version. The pointwise comparison needs only the sign of
the two atoms, with no global hypothesis on the shock series. -/
theorem forward_ofFlow (d : Data m.n) (h : d.Moved μ J p)
    (s : Sample d μ b V) (u : Strips m d μ J b c κ G)
    (small : c.Small p.B κ) (widthTest : c.threshold * κ ≤ p.ρ)
    (cellTest : 8 * c.H ≤ p.density / 2)
    (hM : ω.totalVariation.real univ ≤ M) (bv : PeriodBV (U r))
    (label : Circle ≃ Circle)
    (hat : ∀ z, ω {z} ≤ 0 ∧ Acoustic.du bv {label z} ≤ ω {z}) (speed : ScalarField) :
    Nonempty (Forward ℕ c (Part.variation.mass μ) (Part.positive.mass μ) J
      p.B p.K p.A ((Budget.Shocks.ofFlow U speed).cubes r) κ G V (5 + 4 * M) p.ζ) := by
  exact forward m d h s u small widthTest cellTest hM (fun z => (hat z).1)
    (label.trans ShockMesh.position).injective (shock_atom_mapped label bv hat speed)
    (summable_shocks bv speed)

/-- Only ζ and the local accuracy change with the requested mesh size.
The other scale parameters, including the density test, are fixed. -/
def scale (p : Scale) (δ : ℝ) (hδ : δ ∈ Ioc 0 (p.τ ^ 2)) : Scale :=
  { p with
    ζ := δ
    ε := p.τ * Real.sqrt δ / 24
    hζ := hδ.1.le
    mesh := (Real.sqrt_le_iff).mpr ⟨p.hτ.le, hδ.2⟩
    hε := div_nonneg (mul_nonneg p.hτ.le (Real.sqrt_nonneg δ)) (by norm_num)
    netErr := by linarith only [mul_le_of_le_one_left (Real.sqrt_nonneg δ) p.short]
    widthErr := by linarith only [mul_nonneg p.hτ.le (Real.sqrt_nonneg δ)] }

def accuracy (b : Parameters p) (δ : ℝ) (hδ : δ ∈ Ioc 0 (p.τ ^ 2)) :
    Parameters (scale p δ hδ) where
  H := b.H
  e := p.τ * (scale p δ hδ).ε / (4 * b.H)
  a := b.a
  one := b.one
  nonneg := div_nonneg (mul_nonneg p.hτ.le (scale p δ hδ).hε)
    (mul_nonneg (by norm_num) b.Hpos.le)
  lower := b.lower
  upper := b.upper
  short := b.short
  width := b.width
  oscillation := b.oscillation
  fine := (mul_div_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 4) b.Hpos).ne').le

theorem accuracy_pos (b : Parameters p) (δ : ℝ) (hδ : δ ∈ Ioc 0 (p.τ ^ 2)) :
    0 < (accuracy b δ hδ).e := by
  have ht := p.hτ
  have hh := b.Hpos
  have hd := hδ.1
  simp only [accuracy, scale]
  positivity

/-- The remaining run construction after fixing the two times. The two
exceptional sets may depend on the family and mesh size. After moving
the test endpoints and choosing the terminal mesh, one needs the
sampled data, adjusted cuts, traces and short-run estimates. -/
def Available (μ ω : SignedMeasure Circle) (J : Finset Arc) (b : Parameters p)
    (c : Constants) (κ G V : ℝ) : Prop :=
  ∃ avoid bad : Set Circle, avoid.Countable ∧ volume bad = 0 ∧
    ∀ v : MoveEndpoints.Movement (Part.variation.mass μ) J avoid p.B p.ζ,
    ∀ m : ShockMesh.Mesh ω.totalVariation bad p.ζ,
    ∃ d : Data m.n, d.moved = v.moved ∧ Nonempty (Sample d μ b V) ∧
      Nonempty (Strips m d μ J b c κ G)

/-- At one positive mesh size the two partitions are chosen here. -/
theorem forward_exists (hz : 0 < p.ζ) (hd : (J : Set Arc).PairwiseDisjoint Arc.carrier)
    (hq : ∀ j ∈ J, p.B * j.length ≤ WaveMass.amount (Part.variation.mass μ) j)
    (runs : Available μ ω J b c κ G V)
    (small : c.Small p.B κ) (widthTest : c.threshold * κ ≤ p.ρ)
    (cellTest : 8 * c.H ≤ p.density / 2)
    (hM : ω.totalVariation.real univ ≤ M) (bv : PeriodBV (U r))
    (label : Circle ≃ Circle)
    (hat : ∀ z, ω {z} ≤ 0 ∧ Acoustic.du bv {label z} ≤ ω {z}) (speed : ScalarField) :
    Nonempty (Forward ℕ c (Part.variation.mass μ) (Part.positive.mass μ) J
      p.B p.K p.A ((Budget.Shocks.ofFlow U speed).cubes r) κ G V (5 + 4 * M) p.ζ) := by
  obtain ⟨avoid, bad, hc, hb, run⟩ := runs
  obtain ⟨v⟩ := MoveEndpoints.exists_movement hc hd hq hz
  obtain ⟨m⟩ := ShockMesh.exists_mesh ω.totalVariation hb hz
  obtain ⟨d, hv, ⟨s⟩, ⟨u⟩⟩ := run v m
  have hm : d.Moved μ J p := by
    constructor
    · rw [hv]
      exact v.moved_disjoint
    · intro j hj
      rw [hv]
      have h := (abs_lt.mp (v.mass_close j hj)).1
      change -p.ζ < μ.totalVariation.real (v.moved j).carrier - μ.totalVariation.real j.carrier at h
      linarith only [h]
    · rw [hv]
      exact v.half_density
  exact forward_ofFlow m d hm s u small widthTest cellTest hM bv label hat speed

/-- The forward field for a whole family of runs, in the order required
by CompressionLink.AtTime.hasRuns and Direction.forward. -/
theorem forward_family (b : Parameters p) (small : c.Small p.B κ)
    (widthTest : c.threshold * κ ≤ p.ρ) (cellTest : 8 * c.H ≤ p.density / 2)
    (hM : ω.totalVariation.real univ ≤ M) (bv : PeriodBV (U r))
    (label : Circle ≃ Circle)
    (hat : ∀ z, ω {z} ≤ 0 ∧ Acoustic.du bv {label z} ≤ ω {z}) (speed : ScalarField)
    (runs : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
      (∀ j ∈ J, p.B * j.length ≤ WaveMass.amount (Part.variation.mass μ) j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : δ ∈ Ioc 0 (p.τ ^ 2),
        Available μ ω J (accuracy b δ hδ) c κ G V) :
    ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
      (∀ j ∈ J, p.B * j.length ≤ WaveMass.amount (Part.variation.mass μ) j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        Nonempty (CompressionLink.Forward ℕ c (Part.variation.mass μ) (Part.positive.mass μ) J
          p.B p.K p.A ((Budget.Shocks.ofFlow U speed).cubes r) κ G V (5 + 4 * M) δ) := by
  intro J hd hq
  have ht : 0 < p.τ ^ 2 := pow_pos p.hτ _
  filter_upwards [runs J hd hq, self_mem_nhdsWithin,
    (eventually_le_nhds ht).filter_mono nhdsWithin_le_nhds] with δ run hδ hu
  exact forward_exists (p := scale p δ ⟨hδ, hu⟩) hδ hd hq (run ⟨hδ, hu⟩)
    small widthTest cellTest hM bv label hat speed

end MeshLink
end PeriodicEuler
end
end
