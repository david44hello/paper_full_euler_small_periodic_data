-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.EntropyStep
public import PeriodicEuler.Backward

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace AssignedStrips

open Backward

set_option autoImplicit false

/-! Lemma 4.8. Number the free-motion slabs backwards from r. A point
at level i is on the incoming (upper) edge of slab i. Work with actual
integer translates on the split line, choosing representatives in [0,1)
only for the finite sets of fronts and terminal points.

* `compare_lifts` and `nested_or_disjoint` use only the order of traces.
  `maxima_disjoint` applies to any finite set of candidates.
* `Segment.terminal` follows actual fronts. `unique_maximal` and `packet`
  use the local interaction rule `Joins`. For diagrams with overlapping
  windows, `Padded.joins` and `window_partition` give the finite-slab version.
* `Estimates.family` builds the entropy family from the selected strips.
  `assignment` sums the computed interaction lists for both families. -/

def lo (x : ℝ) : Cut := ⟨x, False⟩
def hi (x : ℝ) : Cut := ⟨x, True⟩
def shift (p : Cut) (k : ℤ) : Cut := ⟨p.x + k, p.right⟩

variable {p q r : Cut} {x t : ℝ}

theorem before_trans (h : p.Before q) (g : q.Before r) : p.Before r := by
  refine ⟨h.1.trans g.1, fun he hp => ?_⟩
  have e := le_antisymm h.1 (he ▸ g.1 : q.x ≤ p.x)
  exact g.2 (e.symm.trans he) (h.2 e hp)

theorem before_refl (p : Cut) : p.Before p := ⟨le_rfl, fun _ => id⟩

theorem passed_iff : p.passed x ↔ (hi x).Before p := by
  simp only [Cut.Before, Cut.passed, hi, true_implies]
  rcases lt_trichotomy x p.x with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

theorem not_passed_iff : ¬p.passed x ↔ p.Before (lo x) := by
  simp only [Cut.Before, Cut.passed, lo]
  rcases lt_trichotomy x p.x with h | h | h
  · simp [h, h.not_ge]
  · simp [h]
  · simp [h.not_gt, h.le, h.ne, h.ne']

theorem inside_iff : Inside p q x ↔ p.Before (lo x) ∧ (hi x).Before q :=
  and_congr not_passed_iff passed_iff

theorem inside_point (x : ℝ) : Inside (lo x) (hi x) x :=
  inside_iff.mpr ⟨before_refl _, before_refl _⟩

theorem inside_mono {p' q' : Cut} (hl : p'.Before p) (hr : q.Before q')
    (h : Inside p q x) : Inside p' q' x :=
  ⟨fun hp => h.1 (hl.passed hp), hr.passed h.2⟩

theorem separate {a b : Cut} (h : q.Before a) (u : Inside p q x) (v : Inside a b x) :
    False := v.1 (h.passed u.2)

theorem shift_before {k l : ℤ} (h : p.Before q) (hz : k ≤ l) :
    (shift p k).Before (shift q l) := by
  have hk : (k : ℝ) ≤ l := by exact_mod_cast hz
  refine ⟨add_le_add h.1 hk, fun he => h.2 ?_⟩
  change p.x + (k : ℝ) = q.x + l at he
  linarith only [h.1, hk, he]

@[simp] theorem shift_zero (p : Cut) : shift p 0 = p := by simp [shift]

theorem shift_add (p : Cut) (m n : ℤ) :
    shift (shift p m) n = shift p (m + n) := by simp [shift, add_assoc]

theorem shift_inside (p q : Cut) (x : ℝ) (k : ℤ) :
    Inside (shift p k) (shift q k) (x + k) ↔ Inside p q x := by
  simp [Inside, Cut.passed, shift]

/-- Only the matching of traces across the seam is needed from the
overlapping finite diagrams. Both side flags matter here. -/
structure Chart where
  slab : Slab
  seam : ∀ p : Cut, p.x = 0 → ∀ t ∈ Icc (0 : ℝ) slab.T,
    slab.back p.next t = (slab.back p t).next

namespace Chart

def ofWindow {d : Slab} {L U M : ℝ} (h : Window d L U M)
    (hl : L ≤ 1 - M * d.T) (hu : 1 + M * d.T ≤ U) : Chart where
  slab := d
  seam := by
    intro p hp t ht
    have hm := mul_le_mul_of_nonneg_left ht.2 ((abs_nonneg _).trans h.speed.1)
    apply h.shift ht
    · simp only [Cut.next, hp, zero_add]
      linarith only [hm, hl]
    · simp only [Cut.next, hp, zero_add]
      linarith only [hm, hu]

variable (d : Chart)

/-- Periodic extension of the single-slab backward construction. -/
def move (t : ℝ) (p : Cut) : Cut :=
  shift (d.slab.back ⟨Int.fract p.x, p.right⟩ t) ⌊p.x⌋

theorem move_unit (t : ℝ) (hp : p.x ∈ Ico (0 : ℝ) 1) :
    d.move t p = d.slab.back p t := by
  have hf : ⌊p.x⌋ = 0 := Int.floor_eq_zero_iff.mpr hp
  simp [move, Int.fract, hf]

theorem move_shift (t : ℝ) (p : Cut) (k : ℤ) :
    d.move t (shift p k) = shift (d.move t p) k := by
  simp only [move, shift, Int.fract_add_intCast, Int.floor_add_intCast,
    Int.cast_add, add_assoc]

theorem move_order (ht : t ∈ Icc 0 d.slab.T) (h : p.Before q) :
    (d.move t p).Before (d.move t q) := by
  have hf := Int.floor_mono h.1
  unfold move
  rcases hf.eq_or_lt with he | hl
  · apply shift_before _ he.le
    apply d.slab.back_order
    simp only [Int.fract, he, Cut.Before, sub_le_sub_iff_right, sub_left_inj]
    exact h
  · have u : (Cut.mk (Int.fract p.x) p.right).Before (lo 0).next := by
      have hlt := Int.fract_lt_one p.x
      exact ⟨by simpa [lo, Cut.next] using hlt.le, fun e => by
        simp [lo, Cut.next, hlt.ne] at e⟩
    have v : (lo 0).Before ⟨Int.fract q.x, q.right⟩ :=
      ⟨Int.fract_nonneg _, fun _ hfalse => hfalse.elim⟩
    refine before_trans (shift_before (d.slab.back_order u t) le_rfl) ?_
    rw [d.seam (lo 0) rfl _ ht]
    have e (a : Cut) (z : ℤ) : shift a.next z = shift a (z + 1) := by
      simp [Cut.next, shift, add_assoc, add_comm (1 : ℝ)]
    rw [e]
    exact shift_before (d.slab.back_order v t) hl

/-- The two extremal side tests at f.x suffice even for cuts many periods
away. No infinite diagram or global noncrossing hypothesis is used. -/
theorem move_side {f : Front} (hf : f ∈ d.slab.fs) (hw : f.W)
    (hx : f.x ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc 0 d.slab.T)
    (hu : ∀ a ∈ d.slab.fs, a.W → a.pos t = f.pos t → a = f) (p : Cut) :
    (d.move t p).passed (f.pos t) ↔ p.passed f.x := by
  constructor
  · intro h
    by_contra hn
    have hm := (d.move_order ht (not_passed_iff.mp hn)).passed h
    rw [d.move_unit t (p := lo f.x) hx, d.slab.side _ hf hw ht hu] at hm
    exact (inside_point _).1 hm
  · intro h
    apply (d.move_order ht (passed_iff.mp h)).passed
    rw [d.move_unit t (p := hi f.x) hx, d.slab.side _ hf hw ht hu]
    exact (inside_point _).2

end Chart

abbrev Run := List Chart

variable {D : Run} {i j n : ℕ}

def advance (D : Run) (i : ℕ) (p : Cut) : Cut :=
  match D[i]? with
  | none => p
  | some d => d.move d.slab.T p

theorem advance_order (D : Run) (i : ℕ) (h : p.Before q) :
    (advance D i p).Before (advance D i q) := by
  unfold advance
  split
  · exact h
  · next d _ => exact d.move_order (right_mem_Icc.mpr d.slab.duration.le) h

theorem advance_shift (D : Run) (i : ℕ) (p : Cut) (k : ℤ) :
    advance D i (shift p k) = shift (advance D i p) k := by
  unfold advance
  split
  · rfl
  · exact Chart.move_shift _ _ _ _

/-- The incoming cut at each break. Only levels from i to D.length count. -/
def carry (D : Run) (i : ℕ) (p : Cut) : ℕ → Cut
  | 0 => p
  | j + 1 => if i ≤ j then advance D j (carry D i p j) else p

theorem carry_start (D : Run) (i : ℕ) (p : Cut) : carry D i p i = p := by
  cases i <;> simp [carry]

theorem carry_step (h : i ≤ j) :
    carry D i p (j + 1) = advance D j (carry D i p j) := by rw [carry, ite_eq_left h]

theorem carry_shift (D : Run) (i : ℕ) (p : Cut) (k : ℤ) (j : ℕ) :
    carry D i (shift p k) j = shift (carry D i p j) k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [carry, ih, advance_shift]
    split <;> rfl

theorem carry_order {m : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : (carry D i p n).Before (carry D j q n)) (hm : n ≤ m) :
    (carry D i p m).Before (carry D j q m) := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    rw [carry_step (hi.trans hm), carry_step (hj.trans hm)]
    exact advance_order _ _ ih

/-- A point of the circle at a break, with its canonical lift. -/
@[ext] structure Point where
  level : ℕ
  x : ℝ
  unit : x ∈ Ico (0 : ℝ) 1

/-- Both the terminal point and the integer translate are retained. -/
abbrev Lift := Point × ℤ

namespace Lift

def pos (a : Lift) : ℝ := a.1.x + a.2
def left (D : Run) (a : Lift) : ℕ → Cut := carry D a.1.level (lo a.pos)
def right (D : Run) (a : Lift) : ℕ → Cut := carry D a.1.level (hi a.pos)
def add (a : Lift) (z : ℤ) : Lift := (a.1, a.2 + z)

@[simp] theorem pos_zero (a : Point) : pos (a, 0) = a.x := by simp [pos]

@[simp] theorem left_start (D : Run) (a : Lift) :
    left D a a.1.level = lo a.pos := carry_start _ _ _

@[simp] theorem right_start (D : Run) (a : Lift) :
    right D a a.1.level = hi a.pos := carry_start _ _ _

theorem left_add (D : Run) (a : Lift) (z : ℤ) (j : ℕ) :
    left D (a.add z) j = shift (left D a j) z := by
  unfold left
  rw [← carry_shift]
  simp [pos, add, lo, shift, add_assoc]

theorem right_add (D : Run) (a : Lift) (z : ℤ) (j : ℕ) :
    right D (a.add z) j = shift (right D a j) z := by
  unfold right
  rw [← carry_shift]
  simp [pos, add, hi, shift, add_assoc]

theorem eq_of_pos {a b : Lift} (h : a.1.level = b.1.level) (e : a.pos = b.pos) : a = b := by
  have z : a.2 = b.2 := by
    have hf := congrArg (fun x : ℝ => ⌊x⌋) e
    simpa [pos, Int.floor_eq_zero_iff.mpr a.1.unit, Int.floor_eq_zero_iff.mpr b.1.unit] using hf
  simp only [pos, z, add_left_inj] at e
  exact Prod.ext (Point.ext h e) z

end Lift

open Lift

variable {a b c : Lift}

/-- Test the earlier point against the sides of the later strip. -/
def Covers (D : Run) (a b : Lift) : Prop :=
  a.1.level ≤ b.1.level ∧ Inside (left D a b.1.level) (right D a b.1.level) b.pos

/-- Separation of the sides throughout the common part of the run. -/
def LeftOf (D : Run) (a b : Lift) : Prop :=
  ∀ ⦃j⦄, a.1.level ≤ j → b.1.level ≤ j → (right D a j).Before (left D b j)

def Apart (D : Run) (a b : Lift) : Prop := LeftOf D a b ∨ LeftOf D b a

theorem Covers.refl (D : Run) (a : Lift) : Covers D a a := by
  exact ⟨le_rfl, by rw [left_start, right_start]; exact inside_point _⟩

theorem Covers.bounds (h : Covers D a b) (hj : b.1.level ≤ j) :
    (left D a j).Before (left D b j) ∧ (right D b j).Before (right D a j) := by
  obtain ⟨u, v⟩ := inside_iff.mp h.2
  constructor
  · apply carry_order h.1 le_rfl _ hj
    simpa only [left, carry_start] using u
  · apply carry_order le_rfl h.1 _ hj
    simpa only [right, carry_start] using v

theorem Covers.trans (h : Covers D a b) (g : Covers D b c) : Covers D a c :=
  ⟨h.1.trans g.1, inside_mono (h.bounds g.1).1 (h.bounds g.1).2 g.2⟩

theorem Covers.add (h : Covers D a b) (z : ℤ) : Covers D (a.add z) (b.add z) := by
  refine ⟨h.1, ?_⟩
  have e : (b.add z).pos = b.pos + z := by simp [pos, Lift.add, add_assoc]
  rw [left_add, right_add, e, shift_inside]
  exact h.2

theorem Covers.eq_of_level (h : Covers D a b) (he : a.1.level = b.1.level) : a = b := by
  apply Lift.eq_of_pos he
  have u := h.2
  rw [← he, left_start, right_start] at u
  exact le_antisymm (Cut.le_of_not_passed u.1) (Cut.le_of_passed u.2)

/-- The two cuts immediately flanking b.pos are consecutive in the split
order. Even if a boundary passes through b, it cannot split the arrivals.
The resulting order persists backwards through all earlier slabs. -/
theorem compare_lifts (D : Run) (a b : Lift) (hab : a.1.level ≤ b.1.level) :
    Covers D a b ∨ Apart D a b := by
  by_cases hl : (left D a b.1.level).passed b.pos
  · right
    right
    intro j hj _
    apply carry_order le_rfl hab _ hj
    simpa only [left, carry_start] using passed_iff.mp hl
  by_cases hr : (right D a b.1.level).passed b.pos
  · exact Or.inl ⟨hab, hl, hr⟩
  right
  left
  intro j _ hj
  apply carry_order hab le_rfl _ hj
  simpa only [right, carry_start] using not_passed_iff.mp hr

theorem Apart.exclude (h : Apart D a b) (u : Covers D a c) (v : Covers D b c) : False := by
  rcases h with h | h
  · exact separate (h u.1 v.1) u.2 v.2
  · exact separate (h v.1 u.1) v.2 u.2

theorem apart_same_level (D : Run) (h : a.1.level = b.1.level) (hne : a ≠ b) :
    Apart D a b :=
  (compare_lifts D a b h.le).resolve_left fun g => hne (g.eq_of_level h)

theorem apart_self (D : Run) (p : Point) {k l : ℤ} (h : k ≠ l) :
    Apart D (p, k) (p, l) :=
  apart_same_level D rfl (fun e => h (congrArg Prod.snd e))

/-- Actual side tests during a slab. -/
def Slice (D : Run) (a : Lift) (j : ℕ) (d : Chart) (t x : ℝ) : Prop :=
  Inside (d.move t (left D a j)) (d.move t (right D a j)) x

theorem Covers.slice (h : Covers D a b) (hj : b.1.level ≤ j) {d : Chart}
    (ht : t ∈ Icc 0 d.slab.T) (u : Slice D b j d t x) : Slice D a j d t x :=
  inside_mono (d.move_order ht (h.bounds hj).1) (d.move_order ht (h.bounds hj).2) u

theorem Apart.slice (h : Apart D a b) (ha : a.1.level ≤ j) (hb : b.1.level ≤ j)
    {d : Chart} (ht : t ∈ Icc 0 d.slab.T) :
    ¬(Slice D a j d t x ∧ Slice D b j d t x) := by
  rintro ⟨u, v⟩
  rcases h with h | h
  · exact separate (d.move_order ht (h ha hb)) u v
  · exact separate (d.move_order ht (h hb ha)) v u

/-- Endpoint inclusion is equivalent to inclusion in the split order
at every common break. In particular comparison at the earlier endpoint
is enough to compare the whole strips. -/
theorem covers_iff : Covers D a b ↔ a.1.level ≤ b.1.level ∧
    ∀ j, b.1.level ≤ j → (left D a j).Before (left D b j) ∧
      (right D b j).Before (right D a j) := by
  refine ⟨fun h => ⟨h.1, fun _ => h.bounds⟩, ?_⟩
  rintro ⟨ht, he⟩
  refine ⟨ht, inside_iff.mpr ?_⟩
  simpa only [left_start, right_start] using he _ le_rfl

/-- The spatial section of the strip, including both boundary curves.
The stricter side test for fronts is given by Slice. -/
def sectionAt (D : Run) (a : Lift) (j : ℕ) (d : Chart) (t : ℝ) : Set ℝ :=
  Icc (d.move t (left D a j)).x (d.move t (right D a j)).x

theorem Slice.mem {d : Chart} (h : Slice D a j d t x) : x ∈ sectionAt D a j d t :=
  ⟨Cut.le_of_not_passed h.1, Cut.le_of_passed h.2⟩

theorem sectionAt_add (D : Run) (a : Lift) (j : ℕ) (d : Chart) (t x : ℝ) (k : ℤ) :
    x + k ∈ sectionAt D (a.add k) j d t ↔ x ∈ sectionAt D a j d t := by
  rw [sectionAt, left_add, right_add, Chart.move_shift, Chart.move_shift]
  simp [sectionAt, shift]

theorem slice_add (D : Run) (a : Lift) (j : ℕ) (d : Chart) (t x : ℝ) (k : ℤ) :
    Slice D (a.add k) j d t (x + k) ↔ Slice D a j d t x := by
  rw [Slice, left_add, right_add, Chart.move_shift, Chart.move_shift, shift_inside]
  rfl

theorem Covers.subset (h : Covers D a b) (hj : b.1.level ≤ j) {d : Chart}
    (ht : t ∈ Icc 0 d.slab.T) : sectionAt D b j d t ⊆ sectionAt D a j d t :=
  Icc_subset_Icc (d.move_order ht (h.bounds hj).1).1 (d.move_order ht (h.bounds hj).2).1

theorem Apart.interiors (h : Apart D a b) (ha : a.1.level ≤ j) (hb : b.1.level ≤ j)
    {d : Chart} (ht : t ∈ Icc 0 d.slab.T) :
    Disjoint (interior (sectionAt D a j d t)) (interior (sectionAt D b j d t)) := by
  rw [sectionAt, sectionAt, interior_Icc, interior_Icc, Set.disjoint_left]
  intro x u v
  rcases h with h | h
  · exact (u.2.trans_le (d.move_order ht (h ha hb)).1).not_ge v.1.le
  · exact (v.2.trans_le (d.move_order ht (h hb ha)).1).not_ge u.1.le

variable {A B C : Point} {k l : ℤ}

/-- Inclusion up to an integer translation, with the smaller strip first. -/
def Below (D : Run) (A B : Point) : Prop := ∃ k : ℤ, Covers D (B, k) (A, 0)

theorem Covers.below (h : Covers D (B, k) (A, l)) : Below D A B := by
  exact ⟨k + -l, by simpa only [Lift.add, add_neg_cancel] using h.add (-l)⟩

theorem Below.refl (D : Run) (A : Point) : Below D A A := ⟨0, Covers.refl _ _⟩

theorem Below.trans (h : Below D A B) (g : Below D B C) : Below D A C := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  have hnm : Covers D (C, n + m) (B, m) := by
    simpa only [Lift.add, zero_add] using hn.add m
  exact ⟨_, hnm.trans hm⟩

theorem Below.level (h : Below D A B) : B.level ≤ A.level := h.choose_spec.1

theorem Below.eq_of_level (h : Below D A B) (he : B.level = A.level) : A = B :=
  congrArg Prod.fst (h.choose_spec.eq_of_level he).symm

@[instance_reducible] def stripOrder (D : Run) : PartialOrder Point where
  le := Below D
  le_refl := Below.refl D
  le_trans _ _ _ := Below.trans
  le_antisymm _ _ h g := h.eq_of_level (le_antisymm h.level g.level)

/-- The disjointness required of a family on the circle. -/
def DisjointStrips (D : Run) (A B : Point) : Prop :=
  ∀ k l : ℤ, Apart D (A, k) (B, l)

theorem nested_or_disjoint (D : Run) (A B : Point) :
    Below D A B ∨ Below D B A ∨ DisjointStrips D A B := by
  by_cases h : Below D A B
  · exact Or.inl h
  by_cases g : Below D B A
  · exact Or.inr (Or.inl g)
  refine Or.inr (Or.inr fun k l => ?_)
  rcases le_total A.level B.level with he | he
  · exact (compare_lifts D (A, k) (B, l) he).resolve_left fun u => g u.below
  · exact Or.symm ((compare_lifts D (B, l) (A, k) he).resolve_left fun u => h u.below)

open scoped Classical

/-- Extract the maximal members of any finite list of candidates after
reducing their endpoints modulo the period. -/
def maxima (D : Run) (T : Finset Point) : Finset Point :=
  T.filter fun A => ∀ B ∈ T, Below D A B → A = B

variable {T : Finset Point}

theorem exists_maximal (D : Run) (h : A ∈ T) :
    ∃ B ∈ maxima D T, Below D A B := by
  let S := T.filter (Below D A)
  have ha : A ∈ S := Finset.mem_filter.mpr ⟨h, Below.refl _ _⟩
  obtain ⟨B, hb, hmin⟩ := Finset.exists_min_image S Point.level ⟨A, ha⟩
  obtain ⟨hb', hu⟩ := Finset.mem_filter.mp hb
  refine ⟨B, Finset.mem_filter.mpr ⟨hb', ?_⟩, hu⟩
  intro C hc hbc
  exact hbc.eq_of_level (le_antisymm hbc.level
    (hmin _ (Finset.mem_filter.mpr ⟨hc, hu.trans hbc⟩)))

theorem maxima_disjoint (D : Run) (T : Finset Point) :
    (↑(maxima D T) : Set Point).Pairwise (DisjointStrips D) := by
  intro A ha B hb hne
  have u := Finset.mem_filter.mp ha
  have v := Finset.mem_filter.mp hb
  exact ((nested_or_disjoint D A B).resolve_left fun h => hne (u.2 _ v.1 h)).resolve_left
    fun h => hne (v.2 _ u.1 h).symm

theorem maxima_apart (ha : a.1 ∈ maxima D T) (hb : b.1 ∈ maxima D T) (hne : a ≠ b) :
    Apart D a b := by
  by_cases h : a.1 = b.1
  · exact apart_same_level D (congrArg Point.level h) hne
  exact maxima_disjoint D T ha hb h _ _

theorem unique_lift (ha : a.1 ∈ maxima D T) (hb : b.1 ∈ maxima D T)
    (u : Covers D a c) (v : Covers D b c) : a = b := by
  by_contra h
  exact (maxima_apart ha hb h).exclude u v

/-- A physical segment is represented by its upper endpoint in [0,1).
It may cross the seam any number of times before reaching that endpoint. -/
structure Segment (D : Run) where
  i : Fin D.length
  f : Front
  mem : f ∈ D[i].slab.fs
  wave : f.W
  unit : f.x ∈ Ico (0 : ℝ) 1

namespace Segment

variable (s : Segment D)

def chart : Chart := D[s.i]
def top : Point := ⟨s.i, s.f.x, s.unit⟩
def start : ℝ := s.f.pos s.chart.slab.T
def foot : Point := ⟨s.i.val + 1, Int.fract s.start, Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem foot_pos : Lift.pos (s.foot, ⌊s.start⌋) = s.start := Int.fract_add_floor _

theorem chart_eq : D[s.i.val]? = some s.chart := List.getElem?_eq_getElem s.i.isLt

theorem advance_eq (p : Cut) :
    advance D s.i.val p = s.chart.move s.chart.slab.T p := by
  unfold advance
  rw [s.chart_eq]

instance : Finite (Segment D) := by
  let (i : Fin D.length) : Finite {f : Front // f ∈ D[i].slab.fs} :=
    (D[i].slab.fs.finite_toSet).to_subtype
  let encode (s : Segment D) : Σ i : Fin D.length, {f : Front // f ∈ D[i].slab.fs} :=
    ⟨s.i, s.f, s.mem⟩
  apply Finite.of_injective encode
  rintro ⟨i, f, h, hw, hu⟩ ⟨j, g, h', hw', hu'⟩ he
  cases he
  rfl

end Segment

/-- There is a front on the incoming side of the point. -/
def Arrival (D : Run) (A : Point) : Prop := ∃ f : Segment D, f.top = A

/-- The local one-outgoing-front rule, only at points with arrivals.
Use the lift at the foot of the outgoing segment. -/
def Joins (D : Run) : Prop :=
  ∀ g : Segment D, Arrival D g.foot →
    ∀ a : Front, g.chart.slab.Out g.start a → a = g.f

/-- The adjacent diagrams have the usual interaction rule and include the
incoming copy at the outgoing segment's foot. -/
theorem joins_of_slabs
    (hj : ∀ f g : Segment D, f.top = g.foot → g.chart.slab.Joins f.chart.slab)
    (hc : ∀ f g : Segment D, f.top = g.foot → ∃ a, f.chart.slab.In g.start a) :
    Joins D := by
  rintro g ⟨f, h⟩ a ha
  obtain ⟨u, hu⟩ := hc f g h
  exact hj f g h hu ha ⟨g.mem, g.wave, rfl⟩

/-- A common window wide enough for one slab of propagation in either
direction from the seam. -/
def Padded (D : Run) : Prop :=
  ∃ L U M : ℝ, ∀ d ∈ D, Window d.slab L U M ∧
    L ≤ 1 - M * d.slab.T ∧ 1 + M * d.slab.T ≤ U

def Adjacent (D : Run) : Prop :=
  ∀ i j : Fin D.length, i.val = j.val + 1 → D[j].slab.Joins D[i].slab

/-- Move a front to any requested copy in the overlap. Of all copies
present, the nearest must already be there, since otherwise the window
supplies a strictly closer neighbor. -/
theorem copy_in_window {d : Slab} {L U M : ℝ} (h : Window d L U M)
    {f : Front} (hf : f ∈ d.fs) (hw : f.W) (hx : x ∈ Icc (L - 1) U)
    (hz : ∃ k : ℤ, f.x = x + k) :
    ∃ g ∈ d.fs, g.W ∧ g.x = x ∧ ∃ k : ℤ, ∀ t, f.pos t = g.pos t + k := by
  let C := d.fs.toFinset.filter fun g => g.W ∧ ∃ k : ℤ, ∀ t, f.pos t = g.pos t + k
  have hf' : f ∈ C := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf, hw, 0, by simp⟩
  obtain ⟨g, hg, hm⟩ := Finset.exists_min_image C (fun g => |g.x - x|) ⟨f, hf'⟩
  obtain ⟨hg', hgw, k, hk⟩ := Finset.mem_filter.mp hg
  have hg0 := List.mem_toFinset.mp hg'
  refine ⟨g, hg0, hgw, ?_, k, hk⟩
  obtain ⟨m, hm'⟩ := hz
  have he : g.x - x = ((m - k : ℤ) : ℝ) := by
    have he0 := hk 0
    simp only [Front.pos, mul_zero, sub_zero] at he0
    rw [Int.cast_sub]
    linarith only [hm', he0]
  obtain ⟨mid, low, high, e, e', _, hlo, hhi⟩ := h.cover
  have ht := left_mem_Icc.mpr d.duration.le
  rcases lt_trichotomy (m - k) 0 with hn | hn | hn
  · have hs : g.x - x ≤ -1 := he.le.trans (by exact_mod_cast (show m - k ≤ -1 by omega))
    have hmem : g.next ∈ d.fs.map Front.next := List.mem_map.mpr ⟨g, hg0, rfl⟩
    rw [e', List.mem_append] at hmem
    have hmid : g.next ∈ mid := hmem.resolve_left fun hhigh => by
      have hgt := hhi _ hhigh 0 ht
      simp only [Front.next, Front.pos, mul_zero, sub_zero] at hgt
      linarith only [hs, hgt, hx.2]
    have hc : g.next ∈ C := by
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hgw, k - 1, ?_⟩
      · rw [e]
        exact List.mem_append_left _ hmid
      · intro t
        rw [hk, Front.next_pos, Int.cast_sub, Int.cast_one]
        ring
    have hb := hm _ hc
    change |g.x - x| ≤ |g.x + 1 - x| at hb
    rw [abs_of_nonpos (by linarith only [hs] : g.x - x ≤ 0),
      abs_of_nonpos (by linarith only [hs] : g.x + 1 - x ≤ 0)] at hb
    linarith only [hb]
  · rw [hn, Int.cast_zero] at he
    exact sub_eq_zero.mp he
  · have hs : 1 ≤ g.x - x := le_trans (by exact_mod_cast (show 1 ≤ m - k by omega)) he.ge
    rw [e, List.mem_append] at hg0
    have hmid := hg0.resolve_right fun hlow => by
      have hlt := hlo _ hlow 0 ht
      simp only [Front.pos, mul_zero, sub_zero] at hlt
      linarith only [hs, hlt, hx.1]
    have hmem : g ∈ d.fs.map Front.next := by rw [e']; exact List.mem_append_right _ hmid
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
    have hc : u ∈ C := by
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hgw, k + 1, ?_⟩
      intro t
      rw [hk, Front.next_pos, Int.cast_add, Int.cast_one]
      ring
    have hb := hm _ hc
    change 1 ≤ u.x + 1 - x at hs
    change |u.x + 1 - x| ≤ |u.x - x| at hb
    rw [abs_of_nonneg (by linarith only [hs] : 0 ≤ u.x + 1 - x),
      abs_of_nonneg (by linarith only [hs] : 0 ≤ u.x - x)] at hb
    linarith only [hb]

/-- The two traces from the top of a front bound its displacement. -/
theorem Segment.travel (s : Segment D) {M : ℝ}
    (h : Bounded s.chart.slab.c M s.chart.slab.fs) :
    |s.start - s.f.x| ≤ M * s.chart.slab.T := by
  have ht := right_mem_Icc.mpr s.chart.slab.duration.le
  have hb (p : Cut) := s.chart.slab.diagram.travel h p ht
  have hs (p : Cut) := (s.chart.slab.diagram.noncrossing s.mem s.wave p ht).1
  apply abs_le.mpr
  exact ⟨(abs_le.mp (hb (lo s.f.x))).1.trans
    (sub_le_sub ((hs (lo s.f.x)).2 (inside_point _).1) le_rfl),
    (sub_le_sub ((hs (hi s.f.x)).1 (inside_point _).2) le_rfl).trans
      (abs_le.mp (hb (hi s.f.x))).2⟩

/-- No incidence or coverage premise beyond the window margins and
the single-outgoing rule on consecutive finite diagrams. -/
theorem Padded.joins (hp : Padded D) (hj : Adjacent D) : Joins D := by
  obtain ⟨L, U, M, h⟩ := hp
  apply joins_of_slabs
  · exact fun f g he => hj f.i g.i (congrArg Point.level he)
  intro f g he
  have hf := (h _ (List.getElem_mem f.i.isLt)).1
  obtain ⟨hg, hl, hu⟩ := h _ (List.getElem_mem g.i.isLt)
  have hpos : g.start ∈ Icc (L - 1) U := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (g.travel hg.speed)
    change L ≤ 1 - M * g.chart.slab.T at hl
    change 1 + M * g.chart.slab.T ≤ U at hu
    constructor
    · linarith only [h₁, g.unit.1, hl]
    · linarith only [h₂, g.unit.2, hu]
  have hz : f.f.x = g.start + (-⌊g.start⌋ : ℤ) := by
    have hx : f.f.x = Int.fract g.start := congrArg Point.x he
    rw [hx, Int.fract, Int.cast_neg, sub_eq_add_neg]
  obtain ⟨a, ha, hw, hx, _⟩ := copy_in_window hf f.mem f.wave hpos ⟨_, hz⟩
  exact ⟨a, ha, hw, hx⟩

namespace Segment

variable (s : Segment D)

/-- Membership of the representative segment in a particular lift. -/
def InStrip (a : Lift) : Prop := Covers D a (s.top, 0)

/-- The test at the top agrees with the actual moving front at *every*
interior time, even when a boundary curve runs along the front. -/
theorem inStrip_iff (a : Lift) (ht : t ∈ Ioo 0 s.chart.slab.T) :
    s.InStrip a ↔ a.1.level ≤ s.i.val ∧ Slice D a s.i.val s.chart t (s.f.pos t) := by
  have side := s.chart.move_side s.mem s.wave s.unit (Ioo_subset_Icc_self ht)
    (fun _ hf _ he => s.chart.slab.diagram.unique hf s.mem ht he)
  simp only [InStrip, Covers, pos_zero, Slice, Inside, side]
  rfl

theorem inStrip_add (a : Lift) (z : ℤ) :
    Covers D a (s.top, z) ↔ s.InStrip (a.add (-z)) := by
  constructor
  · intro h
    simpa only [InStrip, Lift.add, add_neg_cancel] using h.add (-z)
  · intro h
    simpa only [Lift.add, neg_add_cancel, add_zero, zero_add, add_assoc] using
      (show Covers D _ _ from h).add z

/-- Across a seam the integer translate changes by the winding of s.
The side test is an equivalence for every later strip. -/
theorem through (h : Joins D) (hs : Arrival D s.foot) (a : Lift)
    (ha : a.1.level ≤ s.i.val) :
    s.InStrip a ↔ Covers D a (s.foot, ⌊s.start⌋) := by
  have side := s.chart.move_side s.mem s.wave s.unit
    (right_mem_Icc.mpr s.chart.slab.duration.le)
    (fun u hu hw he => h s hs u ⟨hu, hw, he⟩)
  have e (p : Cut) : carry D a.1.level p (s.i.val + 1) =
      s.chart.move s.chart.slab.T (carry D a.1.level p s.i.val) := by
    rw [carry_step ha, s.advance_eq]
  simp only [InStrip, Covers, pos_zero, foot_pos]
  change (a.1.level ≤ s.i.val ∧ Inside (left D a s.i.val) (right D a s.i.val) s.f.x) ↔
    (a.1.level ≤ s.i.val + 1 ∧ Inside (left D a (s.i.val + 1))
      (right D a (s.i.val + 1)) (s.f.pos s.chart.slab.T))
  simp only [left, right, e, Inside, side, ha, Nat.le_succ_of_le ha]

theorem foot_below (h : Joins D) (hs : Arrival D s.foot) : Below D s.foot s.top :=
  ((s.through h hs (s.top, 0) le_rfl).mp (Covers.refl _ _)).below

/-- The local rule also gives uniqueness across different possible
windings of outgoing segments. -/
theorem unique_out (h : Joins D) (hs : Arrival D s.foot) {u : Segment D}
    (he : s.foot = u.foot) : s = u := by
  have hu : Arrival D u.foot := he ▸ hs
  have hi : s.i.val = u.i.val := Nat.succ.inj (congrArg Point.level he)
  have v := (s.through h hs (s.top, 0) le_rfl).mp (Covers.refl _ _)
  rw [he] at v
  let z := ⌊u.start⌋ - ⌊s.start⌋
  have v' : Covers D (s.top, z) (u.foot, ⌊u.start⌋) := by
    simpa only [Lift.add, zero_add, show ⌊s.start⌋ + z = ⌊u.start⌋ by unfold z; omega]
      using v.add z
  have eq := Covers.eq_of_level ((u.through h hu (s.top, z) hi.le).mpr v') hi
  have hz : z = 0 := congrArg Prod.snd eq
  have ex : s.start = u.start := by
    have hfloor : ⌊s.start⌋ = ⌊u.start⌋ := (sub_eq_zero.mp hz).symm
    rw [← s.foot_pos, ← u.foot_pos, he, hfloor]
  have hc : s.chart = u.chart := by
    have e := s.chart_eq
    rw [hi, u.chart_eq] at e
    exact (Option.some.inj e).symm
  have ef : u.f = s.f := h s hs _ (by rw [hc, ex]; exact ⟨u.mem, u.wave, rfl⟩)
  have ei : s.i = u.i := Fin.ext hi
  cases s
  cases u
  congr
  exact ef.symm

end Segment

/-- The set X of the proof. At level zero no segment can start going
forward. All other members are extinctions of the family. -/
def terminals (D : Run) : Finset Point :=
  let _ := Fintype.ofFinite (Segment D)
  (Finset.univ.image (Segment.top (D := D))).filter fun A =>
    ¬∃ g : Segment D, g.foot = A

theorem mem_terminals : A ∈ terminals D ↔ Arrival D A ∧ ¬∃ g : Segment D, g.foot = A := by
  simp [terminals, Arrival]

theorem final_terminal (s : Segment D) (h : s.i.val = 0) : s.top ∈ terminals D := by
  refine mem_terminals.mpr ⟨⟨s, rfl⟩, ?_⟩
  rintro ⟨g, he⟩
  exact Nat.succ_ne_zero _ ((congrArg Point.level he).trans h)

/-- A finite forward continuation consisting solely of actual segments. -/
inductive Path (D : Run) : Point → Point → Prop
  | stop {A : Point} (h : A ∈ terminals D) : Path D A A
  | step {B : Point} (g : Segment D) (h : Arrival D g.foot)
      (tail : Path D g.top B) : Path D g.foot B

theorem path_exists (h : Arrival D A) : ∃ B, Path D A B := by
  suffices ∀ n : ℕ, ∀ P : Point, P.level = n → Arrival D P → ∃ B, Path D P B from
    this _ A rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P he hp
    by_cases ho : ∃ g : Segment D, g.foot = P
    · obtain ⟨g, rfl⟩ := ho
      have hlt : g.top.level < n := by rw [← he]; exact Nat.lt_succ_self g.i.val
      obtain ⟨B, hb⟩ := ih _ hlt _ rfl ⟨g, rfl⟩
      exact ⟨B, .step g hp hb⟩
    exact ⟨P, .stop (mem_terminals.mpr ⟨hp, ho⟩)⟩

theorem Path.terminal (p : Path D A B) : B ∈ terminals D := by
  induction p with
  | stop h => exact h
  | step _ _ _ ih => exact ih

theorem Path.included (p : Path D A B) (h : Joins D) : Below D A B := by
  induction p with
  | stop _ => exact Below.refl _ _
  | step g hg _ ih => exact (g.foot_below h hg).trans ih

theorem Path.unique (p : Path D A B) (h : Joins D) (q : Path D A C) : B = C := by
  induction p generalizing C with
  | stop ht =>
    cases q with
    | stop => rfl
    | step g => exact ((mem_terminals.mp ht).2 ⟨g, rfl⟩).elim
  | step g hg _ ih =>
    generalize he : g.foot = X at q
    cases q with
    | stop ht => exact ((mem_terminals.mp ht).2 ⟨g, he⟩).elim
    | step u _ tail =>
      have e := g.unique_out h hg he
      subst u
      exact ih tail

def Segment.terminal (s : Segment D) : Point :=
  (path_exists (D := D) (A := s.top) ⟨s, rfl⟩).choose

theorem Segment.path (s : Segment D) : Path D s.top s.terminal :=
  (path_exists (D := D) (A := s.top) ⟨s, rfl⟩).choose_spec

theorem terminal_through (h : Joins D) {f g : Segment D} (he : f.top = g.foot) :
    f.terminal = g.terminal := by
  apply f.path.unique h
  rw [he]
  exact .step g ⟨f, he⟩ g.path

def maximal (D : Run) : Finset Point := maxima D (terminals D)

abbrev Index (D : Run) := ↥(maximal D)

theorem maximal_disjoint (D : Run) :
    (↑(maximal D) : Set Point).Pairwise (DisjointStrips D) :=
  maxima_disjoint _ _

theorem final_maximal (s : Segment D) (h : s.i.val = 0) : s.top ∈ maximal D := by
  refine Finset.mem_filter.mpr ⟨final_terminal s h, fun _ _ hu => hu.eq_of_level ?_⟩
  exact le_antisymm hu.level (h.le.trans (Nat.zero_le _))

theorem unique_maximal (h : Joins D) (s : Segment D) :
    ∃! a : Lift, a.1 ∈ maximal D ∧ s.InStrip a := by
  obtain ⟨P, hp, hu⟩ := exists_maximal D s.path.terminal
  obtain ⟨k, hk⟩ := (s.path.included h).trans hu
  exact ⟨(P, k), ⟨hp, hk⟩, fun _ g => unique_lift g.1 hp g.2 hk⟩

/-- Unique membership can equivalently be tested at any one interior time.
In particular it gives disjointness on fronts even at coincident sides. -/
theorem partition (h : Joins D) (s : Segment D) (ht : t ∈ Ioo 0 s.chart.slab.T) :
    ∃! a : Lift, a.1 ∈ maximal D ∧ a.1.level ≤ s.i.val ∧
      Slice D a s.i.val s.chart t (s.f.pos t) := by
  simp_rw [← s.inStrip_iff _ ht]
  exact unique_maximal h s

/-- A lift for the representative front and its index modulo translation. -/
def assigned (h : Joins D) (s : Segment D) : Lift := (unique_maximal h s).exists.choose

theorem assigned_spec (h : Joins D) (s : Segment D) :
    (assigned h s).1 ∈ maximal D ∧ s.InStrip (assigned h s) :=
  (unique_maximal h s).exists.choose_spec

def owner (h : Joins D) (s : Segment D) : Index D :=
  ⟨(assigned h s).1, (assigned_spec h s).1⟩

theorem owner_iff (h : Joins D) (s : Segment D) (P : Index D) :
    owner h s = P ↔ Below D s.top P.val := by
  constructor
  · rintro rfl
    exact ⟨(assigned h s).2, (assigned_spec h s).2⟩
  · rintro ⟨k, hk⟩
    exact Subtype.ext (congrArg Prod.fst (unique_lift (assigned_spec h s).1
      (b := (P.val, k)) P.property (assigned_spec h s).2 hk))

theorem owner_final (h : Joins D) (s : Segment D) (hs : s.i.val = 0) :
    (owner h s).val = s.top :=
  congrArg Subtype.val ((owner_iff h s ⟨_, final_maximal s hs⟩).mpr (Below.refl _ _))

theorem assigned_same (h : Joins D) {f g : Segment D} (he : f.top = g.top) :
    assigned h f = assigned h g := by
  apply unique_lift (assigned_spec h f).1 (assigned_spec h g).1 (assigned_spec h f).2
  rw [he]
  exact (assigned_spec h g).2

theorem owner_same (h : Joins D) {f g : Segment D} (he : f.top = g.top) :
    owner h f = owner h g := Subtype.ext (congrArg Prod.fst (assigned_same h he))

theorem assigned_through (h : Joins D) {f g : Segment D} (he : f.top = g.foot) :
    assigned h g = (assigned h f).add ⌊g.start⌋ := by
  have hg := (assigned_spec h g).2
  have hu := (g.through h ⟨f, he⟩ (assigned h g) hg.1).mp hg
  rw [← he] at hu
  have e := unique_lift (a := (assigned h g).add (-⌊g.start⌋)) (assigned_spec h g).1
    (assigned_spec h f).1 ((f.inStrip_add _ _).mp hu) (assigned_spec h f).2
  rw [← e]
  simp [Lift.add, add_assoc]

theorem owner_through (h : Joins D) {f g : Segment D} (he : f.top = g.foot) :
    owner h f = owner h g :=
  Subtype.ext (by
    change (assigned h f).1 = (assigned h g).1
    rw [assigned_through h he]
    rfl)

/-- One maximal strip at the interaction, with the outgoing lift adjusted
for the representative chosen at its upper end. This also covers extinction. -/
theorem packet (h : Joins D) (ha : Arrival D A) :
    ∃! a : Lift, a.1 ∈ maximal D ∧
      (∀ f : Segment D, f.top = A → f.InStrip a) ∧
      (∀ g : Segment D, g.foot = A → g.InStrip (a.add ⌊g.start⌋)) := by
  obtain ⟨s, rfl⟩ := ha
  refine ⟨assigned h s, ⟨(assigned_spec h s).1, ?_, ?_⟩, ?_⟩
  · intro f he
    rw [← assigned_same h he]
    exact (assigned_spec h f).2
  · intro g he
    rw [← assigned_through h he.symm]
    exact (assigned_spec h g).2
  · intro a u
    exact unique_lift u.1 (assigned_spec h s).1 (u.2.1 s rfl) (assigned_spec h s).2

/-- The terminal reached by continuation and its incoming segment
determine precisely the same maximal index. -/
theorem owner_terminal_iff (h : Joins D) (s : Segment D) (P : Index D) :
    owner h s = P ↔ Below D s.terminal P.val := by
  constructor
  · rintro rfl
    obtain ⟨Q, hq, hinc⟩ := exists_maximal D s.path.terminal
    have he := (owner_iff h s ⟨Q, hq⟩).mpr ((s.path.included h).trans hinc)
    rw [he]
    exact hinc
  · exact fun hinc => (owner_iff h s P).mpr ((s.path.included h).trans hinc)

/-- For every copy of a front, the same maximal index works throughout
its lifetime. The lift itself is translated by the specified integer. -/
theorem translated_partition (h : Joins D) (s : Segment D) (k : ℤ)
    (ht : t ∈ Ioo 0 s.chart.slab.T) (a : Lift) :
    (a.1 ∈ maximal D ∧ a.1.level ≤ s.i.val ∧
      Slice D a s.i.val s.chart t (s.f.pos t + k)) ↔ a = (assigned h s).add k := by
  have e : (a.add (-k)).add k = a := by simp [Lift.add, add_assoc]
  constructor
  · rintro ⟨ha, hl, hs⟩
    have hv := (slice_add D (a.add (-k)) s.i.val s.chart t (s.f.pos t) k).mp (by rwa [e])
    have hu := (s.inStrip_iff (a.add (-k)) ht).mpr ⟨hl, hv⟩
    have he := unique_lift (a := a.add (-k)) ha (assigned_spec h s).1 hu (assigned_spec h s).2
    exact e.symm.trans (congrArg (fun b : Lift => b.add k) he)
  · rintro rfl
    obtain ⟨ha, hs⟩ := assigned_spec h s
    obtain ⟨hl, hv⟩ := (s.inStrip_iff _ ht).mp hs
    exact ⟨ha, hl, (slice_add _ _ _ _ _ _ _).mpr hv⟩

/-- Direct formulation for every family front in every finite diagram,
including copies outside [0,1). A single lift works at every interior time. -/
theorem window_partition (hp : Padded D) (hj : Adjacent D)
    (i : Fin D.length) {f : Front} (hf : f ∈ D[i].slab.fs) (hw : f.W) :
    ∃ a : Lift, ∀ t ∈ Ioo 0 D[i].slab.T, ∀ b : Lift,
      (b.1 ∈ maximal D ∧ b.1.level ≤ i.val ∧ Slice D b i.val D[i] t (f.pos t)) ↔ b = a := by
  have h := hp.joins hj
  obtain ⟨L, U, M, windows⟩ := hp
  obtain ⟨hd, hl, hu⟩ := windows D[i] (List.getElem_mem i.isLt)
  have hm := mul_nonneg ((abs_nonneg _).trans hd.speed.1) D[i].slab.duration.le
  have hx : Int.fract f.x ∈ Icc (L - 1) U := by
    constructor
    · linarith only [hl, hm, Int.fract_nonneg f.x]
    · linarith only [hu, hm, Int.fract_lt_one f.x]
  obtain ⟨g, hg, hgw, he, k, hk⟩ := copy_in_window hd hf hw hx
    ⟨⌊f.x⌋, (Int.fract_add_floor _).symm⟩
  let s : Segment D := ⟨i, g, hg, hgw, by
    rw [he]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  refine ⟨(assigned h s).add k, fun t ht b => ?_⟩
  rw [hk]
  exact translated_partition h s k ht b

/-! Interaction accounting. Strengths are read from the incident segments.
A repeated occurrence in the input list is counted each time. -/

open EntropyStep (Factors Interaction Jump Crossings ProductBound History crossing charges)

/-- An oriented contribution to one sound family. The second wave of a
same-family interaction must have the very same incoming endpoint. -/
inductive Item (D : Run) where
  | contact (f : Segment D) (k : ℝ)
  | opposite (f : Segment D) (a : ℝ)
  | same (f g : Segment D) (meet : f.top = g.top)

namespace Item

variable (h : Joins D) (σ : Segment D → ℝ)

def index : Item D → Index D
  | .contact f _ | .opposite f _ | .same f _ _ => owner h f

theorem same_index (f g : Segment D) (meet : f.top = g.top) :
    index h (.same f g meet) = owner h g := owner_same h meet

def cost : Item D → ℝ
  | .contact f k | .opposite f k => crossing k (σ f)
  | .same f g _ => Merges.cost (σ f) (σ g)

end Item

structure Entries where
  same : ℝ
  contacts : Crossings
  opposite : Crossings

namespace Entries

def cost (e : Entries) := e.same + charges e.contacts + charges e.opposite

variable (σ : Segment D → ℝ)

def post (e : Entries) : Item D → Entries
  | .contact f k => { e with contacts := (k, σ f) :: e.contacts }
  | .opposite f a => { e with opposite := (a, σ f) :: e.opposite }
  | .same f g _ => { e with same := Merges.cost (σ f) (σ g) + e.same }

theorem post_cost (e : Entries) (u : Item D) :
    (post σ e u).cost = u.cost σ + e.cost := by
  cases u <;> simp [post, cost, charges, Item.cost] <;> ring

end Entries

variable (h : Joins D) (σ : Segment D → ℝ)

def entries : List (Item D) → Index D → Entries
  | [], _ => ⟨0, [], []⟩
  | u :: L, P =>
    let e := entries L P
    if u.index h = P then e.post σ u else e

theorem entries_sum (L : List (Item D)) :
    ∑ P : Index D, (entries h σ L P).cost = (L.map (Item.cost σ)).sum := by
  induction L with
  | nil => simp [entries, Entries.cost, charges]
  | cons u L ih =>
    have step (P : Index D) : (entries h σ (u :: L) P).cost =
        (if u.index h = P then u.cost σ else 0) + (entries h σ L P).cost := by
      by_cases he : u.index h = P <;> simp [entries, he, Entries.post_cost]
    simp only [step, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp

variable {ε W : ℝ} {k : Factors}

/-- The two external estimates for arbitrary disjoint subfamilies of
point strips. Small strips need only the linear mass estimate. -/
structure Budget (D : Run) (k : Factors) (ε W : ℝ) (M : Point → ℝ) : Prop where
  linear : ∀ I : Finset Point, I ⊆ terminals D → (↑I : Set Point).Pairwise (DisjointStrips D) →
    ∑ P ∈ I, M P ≤ k.massCap
  eligible : ∀ I : Finset Point, I ⊆ terminals D → (↑I : Set Point).Pairwise (DisjointStrips D) →
    (∀ P ∈ I, Real.sqrt ε ≤ M P) → ∑ P ∈ I, M P ^ 3 ≤ W

/-- Only single-strip histories and crossing estimates for the computed
lists remain to be provided, together with the disjoint-family budget. -/
structure Estimates (L : List (Item D)) (k : Factors) (ε W : ℝ) where
  M : Point → ℝ
  last : Index D → Multiset ℝ
  history : ∀ P, History (M P.val) (last P) (entries h σ L P).same
  contacts : ∀ P, ProductBound (entries h σ L P).contacts (M P.val) k.contact
  opposite : ∀ P, ProductBound (entries h σ L P).opposite (M P.val) k.opposite
  budget : Budget D k ε W M

namespace Estimates

variable {h σ} {L : List (Item D)} (E : Estimates h σ L k ε W)

def strip (P : Index D) : EntropyStep.Strip k where
  M := E.M P.val
  last := E.last P
  same := (entries h σ L P).same
  contacts := (entries h σ L P).contacts
  opposite := (entries h σ L P).opposite
  history := E.history P
  contacts_bound := E.contacts P
  opposite_bound := E.opposite P

/-- The selected indices include precisely the maximal representatives. -/
def family : EntropyStep.Family k ε W where
  Index := Index D
  I := Finset.univ
  strip := E.strip
  linear := by
    have hsub : maximal D ⊆ terminals D := Finset.filter_subset _ _
    have hb := E.budget.linear _ hsub (maximal_disjoint D)
    change ∑ P ∈ (maximal D).attach, E.M P.val ≤ k.massCap
    rwa [Finset.sum_attach]
  eligible := by
    let Q := fun P : Point => Real.sqrt ε ≤ E.M P
    have hs := Finset.filter_subset Q (maximal D)
    have hb := E.budget.eligible _ (hs.trans (show maximal D ⊆ terminals D from
      Finset.filter_subset _ _)) ((maximal_disjoint D).mono (Finset.coe_subset.mpr hs))
      (fun _ hp => (Finset.mem_filter.mp hp).2)
    change ∑ P ∈ (maximal D).attach.filter (fun P => Q P.val), E.M P.val ^ 3 ≤ W
    rw [Finset.sum_filter] at hb ⊢
    exact (Finset.sum_attach (maximal D)
      (fun P => if Q P then E.M P ^ 3 else 0)).le.trans hb

theorem created : E.family.created = (L.map (Item.cost σ)).sum :=
  entries_sum h σ L

end Estimates

/-- The two diagrams may have opposite spatial orientations. Only a pair
of incoming fronts of the same family needs a common endpoint test here. -/
inductive Event (D E : Run) where
  | wContact (f : Segment D) (k : ℝ)
  | zContact (g : Segment E) (k : ℝ)
  | opposite (g : Segment E) (f : Segment D)
  | wSame (f g : Segment D) (meet : f.top = g.top)
  | zSame (f g : Segment E) (meet : f.top = g.top)

variable {E : Run} (τ : Segment E → ℝ)

namespace Event

def interaction : Event D E → Interaction
  | .wContact f k => .contact k (σ f)
  | .zContact g k => .contact k (τ g)
  | .opposite g f => .opposite (τ g) (σ f)
  | .wSame f g _ => .same (σ f) (σ g)
  | .zSame f g _ => .same (τ f) (τ g)

def w : Event D E → List (Item D)
  | .wContact f k => [.contact f k]
  | .opposite g f => [.opposite f (τ g)]
  | .wSame f g e => [.same f g e]
  | _ => []

def z : Event D E → List (Item E)
  | .zContact g k => [.contact g k]
  | .opposite g f => [.opposite g (σ f)]
  | .zSame f g e => [.same f g e]
  | _ => []

theorem split (e : Event D E) :
    (e.interaction σ τ).allocated =
      ((e.w τ).map (Item.cost σ)).sum + ((e.z σ).map (Item.cost τ)).sum := by
  cases e <;> simp [w, z, interaction, Interaction.allocated, Item.cost]

end Event

def changes (L : List (Jump × Event D E)) : List (Jump × Interaction) :=
  L.map fun e => (e.1, e.2.interaction σ τ)

def wItems (L : List (Jump × Event D E)) := L.flatMap fun e => e.2.w τ
def zItems (L : List (Jump × Event D E)) := L.flatMap fun e => e.2.z σ

theorem split_changes (L : List (Jump × Event D E)) :
    ((changes σ τ L).map fun e => e.2.allocated).sum =
      ((wItems τ L).map (Item.cost σ)).sum + ((zItems σ L).map (Item.cost τ)).sum := by
  induction L with
  | nil => simp [changes, wItems, zItems]
  | cons e L ih =>
    unfold changes wItems zItems at *
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, e.2.split, ih]
    ring

variable {h σ τ} {hz : Joins E}

/-- The assignment field of EntropyStep.Run, with equality. In particular,
a contact term occurs once and each opposite-family product occurs in
just the family carrying its cubic factor. -/
theorem assignment (L : List (Jump × Event D E))
    (w : Estimates h σ (wItems τ L) k ε W) (z : Estimates hz τ (zItems σ L) k ε W) :
    ((changes σ τ L).map fun e => e.2.allocated).sum = w.family.created + z.family.created := by
  rw [w.created, z.created, split_changes]

/-- Both families use the same disjoint-strip supremum W. -/
theorem cubes {L : List (Item D)} {R : List (Item E)}
    (w : Estimates h σ L k ε W) (z : Estimates hz τ R k ε W) (he : 0 ≤ ε) :
    (∑ P ∈ w.family.I, (w.family.strip P).M ^ 3) +
      (∑ P ∈ z.family.I, (z.family.strip P).M ^ 3) ≤ 2 * W + 2 * ε * k.massCap := by
  linarith only [w.family.cubes he, z.family.cubes he]

/-! Final shocks. A noninteraction slice lists each shock position only
once. Early extinctions can contribute extra nonnegative cubes to the
family budget. -/

private theorem sum_distinct {α β : Type} [Fintype β] (L : List α) (f : α → β)
    (c : α → ℝ) (b : β → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hd : (L.map f).Nodup) (hc : ∀ a ∈ L, c a ≤ b (f a)) :
    (L.map c).sum ≤ ∑ i, b i := by
  refine le_trans (b := ∑ i ∈ (L.map f).toFinset, b i) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hb i))
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using ha)]
    exact add_le_add (hc a (by simp)) (ih hL fun u hu => hc u (List.mem_cons_of_mem _ hu))

def finalJumps (σ : Segment D → ℝ) (L : List (Jump × Segment D)) : List (Jump × ℝ) :=
  L.map fun e => (e.1, σ e.2)

/-- The last trace need only contain the actual shock at its own terminal
point. The assignment to maximal strips and the sum bound are consequences. -/
theorem Estimates.final_shocks {R : List (Item D)} (w : Estimates h σ R k ε W)
    (L : List (Jump × Segment D)) (hd : (L.map fun e => e.2.top).Nodup)
    (hf : ∀ e ∈ L, e.2.i.val = 0 ∧ σ e.2 ≤ 0)
    (hl : ∀ e ∈ L, ∀ P : Index D, P.val = e.2.top → σ e.2 ∈ w.last P)
    (hj : ∀ e ∈ L, |e.1.change| ≤ k.jump * |σ e.2| ^ 3) :
    Jump.Charged (finalJumps σ L) (fun x => |x| ^ 3) k.jump w.family.shocks := by
  constructor
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact hj a ha
  · have hd' : (L.map fun e => owner h e.2).Nodup := by
      apply List.Nodup.of_map Subtype.val
      rw [List.map_map, List.map_congr_left (g := fun e => e.2.top)]
      · exact hd
      · exact fun e he => owner_final h e.2 (hf e he).1
    rw [finalJumps, List.map_map]
    apply sum_distinct L _ _ (fun P => Merges.shocks (w.last P))
      (fun P => Merges.shocks_nonneg (w.last P)) hd'
    intro e he
    have hn := (hf e he).2
    have hm := hl e he _ (owner_final h e.2 (hf e he).1)
    obtain ⟨v, hv⟩ := Multiset.exists_cons_of_mem hm
    change |σ e.2| ^ 3 ≤ Merges.shocks (w.last (owner h e.2))
    rw [hv, Merges.shocks_cons, Merges.shockCube, abs_of_nonpos hn,
      max_eq_left (neg_nonneg.mpr hn)]
    exact le_add_of_nonneg_right (Merges.shocks_nonneg v)

end AssignedStrips
end PeriodicEuler
end
end
