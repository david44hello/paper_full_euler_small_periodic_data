-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.AssignedStrips
public import PeriodicEuler.StripIncidence

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace PeriodicLift

open Backward
open AssignedStrips (lo shift_add shift_before before_trans)
open Decay (Piece)

set_option autoImplicit false

/-! Backward time starts at zero. Keep the cut received from the later
slab at a break, including the terminal split point itself. On an open
slab this is exactly the construction of `Backward.follow`. -/

variable {ds pre rest : List Slab} {d e : Slab} {p q : Cut}
  {f g : Front} {L U M x y t : ℝ}

/-- Constant extension beyond either end of the run. -/
def walk : List Slab → Cut → ℝ → Cut
  | [], p, _ => p
  | d :: ds, p, t =>
    if t ≤ 0 then p else if t < d.T then d.back p t else walk ds (d.exit p) (t - d.T)

theorem walk_zero (ds : List Slab) (p : Cut) : walk ds p 0 = p := by
  cases ds <;> simp [walk]

theorem walk_x (ds : List Slab) (p : Cut) (ht : 0 ≤ t) :
    (walk ds p t).x = (follow ds p t).x := by
  induction ds generalizing p t with
  | nil => rfl
  | cons d ds ih =>
    rcases ht.eq_or_lt with rfl | h
    · rw [walk_zero, follow_start]
    rw [walk, ite_eq_right h.not_ge, follow]
    split
    · rfl
    · rename_i ht'
      exact ih _ (sub_nonneg.mpr (le_of_not_gt ht'))

theorem elapsed_append (pre rest : List Slab) :
    elapsed (pre ++ rest) = elapsed pre + elapsed rest := by
  induction pre with
  | nil => simp [elapsed]
  | cons d pre ih => simp only [List.cons_append, elapsed, ih, add_assoc]

theorem walk_append (pre rest : List Slab) (p : Cut) (ht : 0 ≤ t) :
    walk (pre ++ rest) p (elapsed pre + t) = walk rest (land pre p) t := by
  induction pre generalizing p with
  | nil => simp [elapsed, land]
  | cons d pre ih =>
    have he := add_nonneg (elapsed_nonneg pre) ht
    rw [List.cons_append, elapsed, add_assoc, walk,
      ite_eq_right (add_pos_of_pos_of_nonneg d.duration he).not_ge,
      ite_eq_right (le_add_of_nonneg_right he).not_gt, add_sub_cancel_left, land, ih]

theorem walk_break (pre rest : List Slab) (p : Cut) :
    walk (pre ++ rest) p (elapsed pre) = land pre p := by
  simpa only [add_zero, walk_zero] using walk_append pre rest p (le_refl (0 : ℝ))

theorem walk_slab (pre rest : List Slab) (p : Cut) (ht : t ∈ Ioc 0 d.T) :
    walk (pre ++ d :: rest) p (elapsed pre + t) = d.back (land pre p) t := by
  rw [walk_append _ _ _ ht.1.le, walk, ite_eq_right ht.1.not_ge]
  rcases ht.2.eq_or_lt with rfl | h
  · rw [ite_eq_right (lt_irrefl _), sub_self, walk_zero]; rfl
  rw [ite_eq_left h]

/-- For every time there is a single prefix and elapsed time in that
prefix which give the same split result for all terminal points. -/
theorem walk_prefix (ds : List Slab) (t : ℝ) :
    ∃ a b : List Slab, ds = a ++ b ∧ ∃ s ∈ Icc (0 : ℝ) (elapsed a),
      ∀ p, walk ds p t = follow a p s := by
  induction ds generalizing t with
  | nil => exact ⟨[], [], rfl, 0, ⟨le_rfl, le_rfl⟩, fun _ => rfl⟩
  | cons d ds ih =>
    by_cases ht : t ≤ 0
    · exact ⟨[], d :: ds, rfl, 0, ⟨le_rfl, le_rfl⟩,
        fun p => by rw [walk, ite_eq_left ht, follow]⟩
    by_cases hu : t < d.T
    · exact ⟨[d], ds, rfl, t, ⟨(lt_of_not_ge ht).le, by simpa [elapsed] using hu.le⟩,
        fun p => by rw [walk, ite_eq_right ht, ite_eq_left hu, follow, ite_eq_left hu]⟩
    obtain ⟨a, b, rfl, s, hs, h⟩ := ih (t - d.T)
    refine ⟨d :: a, b, rfl, d.T + s,
      ⟨add_nonneg d.duration.le hs.1, add_le_add le_rfl hs.2⟩, fun p => ?_⟩
    rw [walk, ite_eq_right ht, ite_eq_right hu, h, follow,
      ite_eq_right (le_add_of_nonneg_right hs.1).not_gt, add_sub_cancel_left]

theorem margin_prefix (h : Lifted (pre ++ rest) p L U M) :
    Lifted pre p L U M := by
  have hz : 0 ≤ M * elapsed rest := by
    cases rest with
    | nil => simp [elapsed]
    | cons d rest =>
      have hw := h.windows d (List.mem_append_right _ (by simp))
      exact mul_nonneg ((abs_nonneg _).trans hw.speed.1) (elapsed_nonneg _)
  have hl := h.lower
  have hu := h.upper
  rw [elapsed_append, mul_add] at hl hu
  refine ⟨fun d hd => h.windows d (List.mem_append_left _ hd), ?_, ?_⟩ <;>
    linarith only [hl,hu,hz]

theorem walk_order (ds : List Slab) (t : ℝ) (hp : p.Before q) :
    (walk ds p t).Before (walk ds q t) := by
  obtain ⟨a, _, _, s, _, he⟩ := walk_prefix ds t
  rw [he, he]
  exact follow_order _ hp _

theorem walk_shift (h : Lifted ds p L U M) (t : ℝ) :
    walk ds p.next t = (walk ds p t).next := by
  obtain ⟨a, b, rfl, s, hs, he⟩ := walk_prefix ds t
  rw [he, he]
  exact (margin_prefix h).shift hs

/-- One use of floor and fractional part for the whole run. -/
def split (ds : List Slab) (t : ℝ) (p : Cut) : Cut :=
  AssignedStrips.shift (walk ds ⟨Int.fract p.x, p.right⟩ t) ⌊p.x⌋

theorem split_unit (ds : List Slab) (t : ℝ) (hp : p.x ∈ Ico (0 : ℝ) 1) :
    split ds t p = walk ds p t := by
  have hf := Int.floor_eq_zero_iff.mpr hp
  simp [split, Int.fract, hf]

theorem split_terminal (ds : List Slab) (p : Cut) : split ds 0 p = p := by
  simp [split, walk_zero, AssignedStrips.shift, Int.fract_add_floor]

theorem split_shift (ds : List Slab) (t : ℝ) (p : Cut) (k : ℤ) :
    split ds t (AssignedStrips.shift p k) = AssignedStrips.shift (split ds t p) k := by
  simp only [split, AssignedStrips.shift, Int.fract_add_intCast, Int.floor_add_intCast,
    Int.cast_add, add_assoc]

theorem split_next (ds : List Slab) (t : ℝ) (p : Cut) :
    split ds t p.next = (split ds t p).next := by
  simpa [AssignedStrips.shift, Cut.next] using split_shift ds t p 1

variable (h : Lifted ds (lo 0) L U M)
include h in
theorem before (t : ℝ) (hp : p.Before q) :
    (split ds t p).Before (split ds t q) := by
  unfold split
  rcases (Int.floor_mono hp.1).eq_or_lt with he | hl
  · apply shift_before _ he.le
    apply walk_order
    simp only [Int.fract, he, Cut.Before, sub_le_sub_iff_right, sub_left_inj]
    exact hp
  have hu : (Cut.mk (Int.fract p.x) p.right).Before (lo 0).next := by
    have ha := Int.fract_lt_one p.x
    exact ⟨by simpa [lo, Cut.next] using ha.le, fun e => by simp [lo, Cut.next, ha.ne] at e⟩
  have hv : (lo 0).Before ⟨Int.fract q.x, q.right⟩ :=
    ⟨Int.fract_nonneg _, fun _ hn => hn.elim⟩
  refine before_trans (shift_before (walk_order ds t hu) le_rfl) ?_
  have hn (a : Cut) : a.next = AssignedStrips.shift a 1 := by simp [AssignedStrips.shift, Cut.next]
  rw [walk_shift h, hn, shift_add, add_comm (1 : ℤ)]
  exact shift_before (walk_order ds t hv) hl

/-- Forward time, with terminal time b and spatial origin a on the cover. -/
def curve (ds : List Slab) (a b t x : ℝ) : ℝ :=
  a + (split ds (b - t) (lo (x - a))).x

theorem terminal (ds : List Slab) (a b x : ℝ) : curve ds a b b x = x := by
  simp [curve, split_terminal, lo]

include h in
theorem lift (a b t : ℝ) : FiniteStrips.Lift (curve ds a b t) := by
  constructor
  · intro x y hxy
    exact add_le_add le_rfl (before h (b-t) (p := lo (x-a)) (q := lo (y-a))
      ⟨sub_le_sub_right hxy _, fun _ => id⟩).1
  intro x z
  have eq : lo (x + z - a) = AssignedStrips.shift (lo (x - a)) z := by
    simp [lo, AssignedStrips.shift]; ring
  rw [curve, eq, split_shift, curve]
  exact (add_assoc _ _ _).symm

include h in
theorem strip (t : ℝ) (hp : p.Before q) (hq : q.Before p.next) :
    (split ds t p).Before (split ds t q) ∧
    (split ds t q).Before (split ds t p).next ∧
    (split ds t q).x - (split ds t p).x ∈ Icc (0 : ℝ) 1 := by
  have u := before h t hp
  have v := before h t hq
  rw [split_next] at v
  exact ⟨u, v, sub_nonneg.mpr u.1, sub_le_iff_le_add'.mpr v.1⟩

theorem strip_shift (ds : List Slab) (t : ℝ) (p q : Cut) (x : ℝ) (k : ℤ) :
    Inside (split ds t (AssignedStrips.shift p k)) (split ds t (AssignedStrips.shift q k))
      (x + k) ↔ Inside (split ds t p) (split ds t q) x := by
  rw [split_shift, split_shift, AssignedStrips.shift_inside]

theorem full_period (ds : List Slab) (t : ℝ) (p : Cut) (x : ℝ) :
    ∃! k : ℤ, Inside (split ds t p) (split ds t p.next) (x + k) := by
  rw [split_next]
  exact Backward.full_period _ _


/-! Select the copy of a segment lying between the two seam curves at
its upper end. The travel bound puts this copy in the actual finite
diagram. At a join it also puts the foot in the incoming diagram. -/

private theorem land_travel (hw : ∀ d ∈ ds, Window d L U M) (p : Cut) :
    |(land ds p).x - p.x| ≤ M * elapsed ds := by
  induction ds generalizing p with
  | nil => simp [land, elapsed]
  | cons d ds ih =>
    have hb := d.diagram.travel (hw d (by simp)).speed p (right_mem_Icc.mpr d.duration.le)
    change |(d.exit p).x - p.x| ≤ _ at hb
    rw [land, elapsed, mul_add, add_comm (M * d.T)]
    exact (abs_sub_le _ (d.exit p).x _).trans
      (add_le_add (ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) _) hb)

private theorem land_snoc (pre : List Slab) (d : Slab) (p : Cut) :
    land (pre ++ [d]) p = d.exit (land pre p) := by
  induction pre generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem position (hm : Lifted pre (lo 0) L U M)
    (hl : (land pre (lo 0)).x ≤ x) (hu : x ≤ (land pre (lo 0).next).x) :
    x ∈ Icc (L-1) U := by
  have ha := (abs_le.mp (land_travel hm.windows (lo 0))).1
  have hb := (abs_le.mp (land_travel hm.windows (lo 0).next)).2
  have hc := hm.lower
  have hd := hm.upper
  simp only [lo, Cut.next, zero_add] at ha hb hc hd hl hu
  constructor <;> linarith only [ha,hb,hc,hd,hl,hu]

private theorem zero_unit : (lo 0).x ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩

include h in
private theorem split_one (t : ℝ) :
    split ds t (lo 0).next = walk ds (lo 0).next t := by
  rw [split_next, split_unit _ _ zero_unit, walk_shift h]

include h in
/-- Agreement for terminal coordinates in one period extends to every
split point if the upper observation uses the copy in that period. -/
private theorem extend_passed {s : ℝ}
    (hs : Inside (walk ds (lo 0) s) (walk ds (lo 0).next s) x)
    (he : ∀ r : Cut, (walk ds r t).passed y ↔ (walk ds r s).passed x) (p : Cut) :
    (split ds t p).passed y ↔ (split ds s p).passed x := by
  rcases lt_or_ge p.x 0 with hl | hl
  · have hp : p.Before (lo 0) := ⟨hl.le, fun eq => (hl.ne eq).elim⟩
    have hn (u z : ℝ) (ha : ¬(walk ds (lo 0) u).passed z) :
        ¬(split ds u p).passed z := by
      intro hb
      have hc := (before h u hp).passed hb
      rw [split_unit _ _ zero_unit] at hc
      exact ha hc
    exact iff_of_false (hn _ _ (mt (he _).mp hs.1)) (hn _ _ hs.1)
  rcases lt_or_ge p.x 1 with hu | hu
  · rw [split_unit _ _ ⟨hl, hu⟩, split_unit _ _ ⟨hl, hu⟩, he]
  have hp : (lo 0).next.Before p := ⟨by simpa [lo, Cut.next] using hu, fun _ hn => hn.elim⟩
  have hy (u z : ℝ) (ha : (walk ds (lo 0).next u).passed z) :
      (split ds u p).passed z := by
    apply (before h u hp).passed
    rwa [split_one h]
  exact iff_of_true (hy _ _ ((he _).mpr hs.2)) (hy _ _ hs.2)

theorem passed_shift (ds : List Slab) (t : ℝ) (p : Cut) (x : ℝ) (k : ℤ) :
    (split ds t (AssignedStrips.shift p k)).passed (x + k) ↔ (split ds t p).passed x := by
  rw [split_shift]
  simp [Cut.passed, AssignedStrips.shift]

/-- Interior noncrossing and the single-outgoing case at a join. The
endpoint condition is vacuous in the interior. -/
theorem passed_slab (hm : Lifted (pre ++ d :: rest) (lo 0) L U M)
    (hf : f ∈ d.fs) (hw : f.W) (ht : t ∈ Ioc 0 d.T)
    (hj : t = d.T → ∃ e ∈ rest, d.Joins e ∧ ∃ g, e.In (f.pos d.T) g)
    (p : Cut) :
    (split (pre ++ d :: rest) (elapsed pre + t) p).passed (f.pos t) ↔
    (split (pre ++ d :: rest) (elapsed pre) p).passed f.x := by
  obtain ⟨k, hk, _⟩ := full_period (pre ++ d :: rest) (elapsed pre) (lo 0) f.x
  rw [split_unit _ _ zero_unit, split_one hm] at hk
  have hs := hk
  rw [walk_break, walk_break] at hs
  have hx := position (margin_prefix hm) (Cut.le_of_not_passed hs.1) (Cut.le_of_passed hs.2)
  have hd := hm.windows d (List.mem_append_right _ (by simp))
  obtain ⟨a, ha, haw, hax, m, he⟩ := AssignedStrips.copy_in_window hd hf hw hx
    ⟨-k, by rw [Int.cast_neg, add_neg_cancel_right]⟩
  have hpos (s : ℝ) : a.pos s = f.pos s + k := by
    have hzero := he 0
    simp only [Front.pos, mul_zero, sub_zero] at hzero
    linarith only [hzero,hax,he s]
  have unique : ∀ b ∈ d.fs, b.W → b.pos t = a.pos t → b = a := by
    intro b hb hbw eq
    rcases ht.2.eq_or_lt with rfl | lt
    · obtain ⟨e, he', join, g, hg⟩ := hj rfl
      have ha' := (d.diagram.noncrossing ha haw (land pre (lo 0))
        (right_mem_Icc.mpr d.duration.le)).1.2
      have hb' := (d.diagram.noncrossing ha haw (land pre (lo 0).next)
        (right_mem_Icc.mpr d.duration.le)).1.1
      rw [← hax] at hs
      have hm' : Lifted (pre ++ [d]) (lo 0) L U M :=
        margin_prefix (rest := rest) (by
          simpa only [List.append_assoc, List.singleton_append] using hm)
      have hfoot : a.pos d.T ∈ Icc (L-1) U := by
        apply position hm'
        · rw [land_snoc]; exact ha' hs.1
        · rw [land_snoc]; exact hb' hs.2
      have hew := hm.windows e (List.mem_append_right _ (List.mem_cons_of_mem _ he'))
      obtain ⟨c, hc, hcw, hcx, _⟩ := AssignedStrips.copy_in_window hew hg.1 hg.2.1 hfoot
        ⟨-k, by rw [hg.2.2, hpos, Int.cast_neg, add_neg_cancel_right]⟩
      exact join (x := a.pos d.T) (g := c) ⟨hc, hcw, hcx⟩ ⟨hb, hbw, eq⟩ ⟨ha, haw, rfl⟩
    exact d.diagram.unique hb ha ⟨ht.1, lt⟩ eq
  rw [← passed_shift _ _ p (f.pos t) k, ← passed_shift _ _ p f.x k]
  apply extend_passed hm hk
  intro r
  rw [walk_slab _ _ _ ht, walk_break, ← hpos, ← hax]
  exact d.side _ ha haw ⟨ht.1.le, ht.2⟩ unique

theorem passed_interior (hm : Lifted (pre ++ d :: rest) (lo 0) L U M)
    (hf : f ∈ d.fs) (hw : f.W) (ht : t ∈ Ioo 0 d.T) (p : Cut) :
    (split (pre ++ d :: rest) (elapsed pre + t) p).passed (f.pos t) ↔
    (split (pre ++ d :: rest) (elapsed pre) p).passed f.x :=
  passed_slab hm hf hw ⟨ht.1,ht.2.le⟩ (fun eq => (ht.2.ne eq).elim) p

theorem strip_interior (hm : Lifted (pre ++ d :: rest) (lo 0) L U M)
    (hf : f ∈ d.fs) (hw : f.W) (ht : t ∈ Ioo 0 d.T) (p q : Cut) :
    Inside (split (pre ++ d :: rest) (elapsed pre + t) p)
      (split (pre ++ d :: rest) (elapsed pre + t) q) (f.pos t) ↔
    Inside (split (pre ++ d :: rest) (elapsed pre) p)
      (split (pre ++ d :: rest) (elapsed pre) q) f.x := by
  rw [Inside, Inside, passed_interior hm hf hw ht, passed_interior hm hf hw ht]

theorem through (hm : Lifted (pre ++ d :: e :: rest) (lo 0) L U M)
    (hj : d.Joins e) (hg : e.In x g) (hf : d.Out x f) (p : Cut) :
    (split (pre ++ d :: e :: rest) (elapsed pre + d.T) p).passed g.x ↔
    (split (pre ++ d :: e :: rest) (elapsed pre) p).passed f.x := by
  rw [hg.2.2, ← hf.2.2]
  exact passed_slab hm hf.1 hf.2.1 (right_mem_Ioc.mpr d.duration)
    (fun _ => ⟨e, by simp, hj, g, hf.2.2.symm ▸ hg⟩) p

theorem strip_through (hm : Lifted (pre ++ d :: e :: rest) (lo 0) L U M)
    (hj : d.Joins e) (hg : e.In x g) (hf : d.Out x f) (p q : Cut) :
    Inside (split (pre ++ d :: e :: rest) (elapsed pre + d.T) p)
      (split (pre ++ d :: e :: rest) (elapsed pre + d.T) q) g.x ↔
    Inside (split (pre ++ d :: e :: rest) (elapsed pre) p)
      (split (pre ++ d :: e :: rest) (elapsed pre) q) f.x := by
  rw [Inside, Inside, through hm hj hg hf, through hm hj hg hf]


/-- On the covering line, an anchor is an observation of a single
occurrence at a specified backward time in the slab coordinates. -/
structure Anchor where
  time : ℝ
  pos : ℝ

variable {A B : Anchor} {a : ℝ}

def Anchor.add (A : Anchor) (k : ℤ) : Anchor := ⟨A.time, A.pos + k⟩

def Anchor.passed (ds : List Slab) (A : Anchor) (p : Cut) : Prop :=
  (split ds A.time p).passed A.pos

theorem Anchor.passed_add (ds : List Slab) (A : Anchor) (k : ℤ) (p : Cut) :
    (A.add k).passed ds p ↔ A.passed ds (AssignedStrips.shift p (-k)) := by
  rw [Anchor.passed, Anchor.passed, split_shift]
  simp only [Anchor.add, AssignedStrips.shift, Cut.passed,
    Int.cast_neg, ← sub_eq_add_neg, lt_sub_iff_add_lt, eq_sub_iff_add_eq]

/-- Raw test for the chosen lift, in terminal coordinates with origin a. -/
def side (ds : List Slab) (a : ℝ) (A : Anchor) (y : ℝ) : Prop :=
  ¬ A.passed ds (lo (y-a))

include h in
theorem side_mono (a : ℝ) (A : Anchor) : Antitone (side ds a A) := by
  intro u v huv hv hu
  exact hv ((before h A.time (p := lo (u-a)) (q := lo (v-a))
    ⟨sub_le_sub_right huv _, fun _ => id⟩).passed hu)

theorem side_add (ds : List Slab) (a : ℝ) (A : Anchor) (k : ℤ) (y : ℝ) :
    side ds a (A.add k) y ↔ side ds a A (y-k) := by
  rw [side, side, Anchor.passed_add]
  have he : AssignedStrips.shift (lo (y-a)) (-k) = lo (y-k-a) := by
    simp [AssignedStrips.shift, lo]; ring
  rw [he]

/-- This is the test in `Record.crosses`. -/
def crosses (s : ℝ → Prop) (I : Piece) (k : ℤ) : Prop := s (I.1-k) ∧ ¬s (I.2-k)

def keep (s : ℝ → Prop) (I : Piece) : Prop := ∃ k, crosses s I k

theorem crosses_iff (ds : List Slab) (a : ℝ) (A : Anchor) (I : Piece) (k : ℤ) :
    crosses (side ds a A) I k ↔
      Inside (split ds A.time (lo (I.1-a))) (split ds A.time (lo (I.2-a))) (A.pos + k) := by
  rw [crosses, ← side_add, ← side_add]
  simp only [side, Anchor.passed, Anchor.add, not_not, Inside]

variable {s r : ℝ → Prop} {z : ℤ}

theorem crosses_reindex (eq : ∀ y, s y ↔ r (y-z)) (I : Piece) (k : ℤ) :
    crosses s I k ↔ crosses r I (k+z) := by
  rw [crosses, crosses, eq, eq, Int.cast_add, sub_add_eq_sub_sub, sub_add_eq_sub_sub]

theorem keep_reindex (eq : ∀ y, s y ↔ r (y-z)) (I : Piece) :
    keep s I ↔ keep r I := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k+z, (crosses_reindex eq I k).mp hk⟩
  rintro ⟨k, hk⟩
  exact ⟨k-z, (crosses_reindex eq I (k-z)).mpr (by rwa [sub_add_cancel])⟩

/-- Fix the unique representative between the two seam curves. This
choice is attached to an occurrence, independently of the incident site. -/
def index (ds : List Slab) (A : Anchor) : ℤ :=
  (full_period ds A.time (lo 0) A.pos).exists.choose

theorem index_spec (ds : List Slab) (A : Anchor) :
    Inside (split ds A.time (lo 0)) (split ds A.time (lo 0).next) (A.pos + index ds A) :=
  (full_period ds A.time (lo 0) A.pos).exists.choose_spec

theorem index_add (ds : List Slab) (A : Anchor) (k : ℤ) :
    k + index ds (A.add k) = index ds A := by
  apply (full_period ds A.time (lo 0) A.pos).unique _ (index_spec ds A)
  rw [Int.cast_add, ← add_assoc]
  exact index_spec ds (A.add k)

def canonical (ds : List Slab) (a : ℝ) (A : Anchor) : ℝ → Prop :=
  side ds a (A.add (index ds A))

include h in
theorem mono (a : ℝ) (A : Anchor) : Antitone (canonical ds a A) :=
  side_mono h _ _

theorem canonical_add (ds : List Slab) (a : ℝ) (A : Anchor) (k : ℤ) :
    canonical ds a (A.add k) = canonical ds a A := by
  have he : (A.add k).add (index ds (A.add k)) = A.add (index ds A) := by
    have hi := index_add ds A k
    simp only [Anchor.add, add_assoc, ← Int.cast_add] at hi ⊢
    rw [hi]
  rw [canonical, he, canonical]

theorem canonical_keep (ds : List Slab) (a : ℝ) (A : Anchor) (I : Piece) :
    keep (canonical ds a A) I ↔ keep (side ds a A) I :=
  keep_reindex (side_add ds a A (index ds A)) I

theorem canonical_eq (he : ∀ p, A.passed ds p ↔ B.passed ds p) (a : ℝ) :
    canonical ds a A = canonical ds a B := by
  have ha (k : ℤ) (p : Cut) : (A.add k).passed ds p ↔ (B.add k).passed ds p := by
    rw [Anchor.passed_add, Anchor.passed_add, he]
  have hi : index ds A = index ds B := by
    apply (full_period ds B.time (lo 0) B.pos).unique _ (index_spec ds B)
    exact ⟨mt (ha _ _).mpr (index_spec ds A).1, (ha _ _).mp (index_spec ds A).2⟩
  funext y
  rw [canonical, canonical, hi, side, side, ha]

theorem reindex (he : canonical ds a A = canonical ds a B) (y : ℝ) :
    side ds a A y ↔ side ds a B (y - ↑(index ds B - index ds A)) := by
  have hb := congrFun he (y + index ds A)
  rw [canonical, canonical] at hb
  rw [← (add_sub_cancel_right y (index ds A) : y + ↑(index ds A) - ↑(index ds A) = y),
    ← side_add, hb, side_add, Int.cast_sub]
  ring_nf


/-- Geometric witnesses for observations of a continuing front. In
particular, an occurrence may traverse arbitrarily many unrelated breaks
between its anchor and an incident site. No side tests occur here. -/
inductive Link (ds : List Slab) : Anchor → Anchor → Prop
  | refl (A : Anchor) : Link ds A A
  | copy (A : Anchor) (k : ℤ) : Link ds A (A.add k)
  | interior {pre rest : List Slab} {d : Slab} {f : Front} {t : ℝ}
      (run : ds = pre ++ d :: rest) (mem : f ∈ d.fs) (wave : f.W) (time : t ∈ Ioo 0 d.T) :
      Link ds ⟨elapsed pre + t, f.pos t⟩ ⟨elapsed pre, f.x⟩
  | join {pre rest : List Slab} {d e : Slab} {g f : Front} {x : ℝ}
      (run : ds = pre ++ d :: e :: rest) (rule : d.Joins e) (arr : e.In x g) (out : d.Out x f) :
      Link ds ⟨elapsed pre + d.T, g.x⟩ ⟨elapsed pre, f.x⟩
  | symm {A B : Anchor} : Link ds A B → Link ds B A
  | trans {A B C : Anchor} : Link ds A B → Link ds B C → Link ds A C

include h in
theorem Link.same (u : Link ds A B) (a : ℝ) :
    canonical ds a A = canonical ds a B := by
  induction u with
  | refl => rfl
  | copy => exact (canonical_add _ _ _ _).symm
  | interior run mem wave time =>
    subst ds
    apply canonical_eq
    exact fun p => passed_interior h mem wave time p
  | join run rule arr out =>
    subst ds
    apply canonical_eq
    exact fun p => through h rule arr out p
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

include h in
theorem Link.keep_iff (u : Link ds A B) (a : ℝ) (I : Piece) :
    keep (side ds a A) I ↔ keep (side ds a B) I :=
  keep_reindex (reindex (u.same h a)) I

variable {live : ℕ → Finset ℕ} {anchor : ℕ → Anchor} {n : ℕ}

/-- At every site with arrivals exhibit the common adjacent slabs and
point, and connect each occurrence to its actual segment. A birth
requires no comparison of the members of its fan. -/
def Sites (ds : List Slab) (live : ℕ → Finset ℕ) (anchor : ℕ → Anchor) (n : ℕ) : Prop :=
  ∀ i < n, (live i \ live (i+1)).Nonempty →
    ∃ (pre rest : List Slab) (d e : Slab) (x : ℝ), ds = pre ++ d :: e :: rest ∧ d.Joins e ∧
      (∀ j ∈ live i \ live (i+1), ∃ g, e.In x g ∧
        Link ds (anchor j) ⟨elapsed pre + d.T, g.x⟩) ∧
      (∀ j ∈ live (i+1) \ live i, ∃ f, d.Out x f ∧
        Link ds (anchor j) ⟨elapsed pre, f.x⟩)

theorem Sites.link (sites : Sites ds live anchor n) (i : ℕ) (hi : i < n)
    (j : ℕ) (hj : j ∈ live i \ live (i+1))
    (k : ℕ) (hk : k ∈ (live i \ live (i+1)) ∪ (live (i+1) \ live i)) :
    Link ds (anchor j) (anchor k) := by
  obtain ⟨pre, rest, d, e, x, run, rule, arr, out⟩ := sites i hi ⟨j,hj⟩
  obtain ⟨g, hg, u⟩ := arr j hj
  rcases Finset.mem_union.mp hk with hin | hout
  · obtain ⟨b, hb, v⟩ := arr k hin
    rw [hg.2.2] at u
    rw [hb.2.2] at v
    exact u.trans v.symm
  obtain ⟨f, hf, v⟩ := out k hout
  exact u.trans ((Link.join run rule hg hf).trans v.symm)

include h in
theorem shared (sites : Sites ds live anchor n) (a : ℝ) :
    ∀ i < n, ∀ j ∈ live i \ live (i+1),
      ∀ k ∈ (live i \ live (i+1)) ∪ (live (i+1) \ live i),
        canonical ds a (anchor j) = canonical ds a (anchor k) :=
  fun i hi j hj k hk => (sites.link i hi j hj k hk).same h a

include h in
/-- The corresponding statement with an arbitrary, prescribed lift for
each occurrence. The same integer works at both ends of every strip. -/
theorem shared_shift (sites : Sites ds live anchor n) (a : ℝ) :
    ∀ i < n, ∀ j ∈ live i \ live (i+1),
      ∀ k ∈ (live i \ live (i+1)) ∪ (live (i+1) \ live i),
        ∃ z : ℤ, ∀ y, side ds a (anchor j) y ↔ side ds a (anchor k) (y-z) :=
  fun i hi j hj k hk => ⟨_, reindex (shared h sites a i hi j hj k hk)⟩

include h in
theorem shared_keep (sites : Sites ds live anchor n) (a : ℝ) (I : Piece) :
    ∀ i < n, ∀ j ∈ live i \ live (i+1),
      ∀ k ∈ (live i \ live (i+1)) ∪ (live (i+1) \ live i),
        keep (side ds a (anchor j)) I ↔ keep (side ds a (anchor k)) I :=
  fun i hi j hj k hk => (sites.link i hi j hj k hk).keep_iff h a I

open PrefixLink.CrossingGeometry (Family)
open PrefixLink.CrossingGeometry.Family (fast slow)
open UnitInteractions (front)

variable {D : PrefixLink.CrossingGeometry.Diagram}

/-- Supply just the non-geometric fields of the record, along with the
actual incidence witnesses. The parent uses literal function equality. -/
def record (hm : Lifted ds (lo 0) L U M) (sites : Sites ds live anchor n) (a : ℝ)
    (family : Family) (moving : family = fast ∨ family = slow)
    (ε : ℝ) (positive : 0 < ε)
    (labels : ∀ i < n, D.Labels i)
    (output : ∀ i < n, D.output i (D.primary i) = front (D.event i).u ∧
      D.output i (D.secondary i) = InitialFans.outgoing ε |(D.event i).z| (D.event i).v)
    (σ : ℕ → ℝ)
    (arrives : ∀ i < n, ((live i \ live (i+1)).val.map σ) = D.input i family)
    (leaves : ∀ i < n, ((live (i+1) \ live i).val.map σ) = D.output i family) :
    StripIncidence.Record D n where
  family := family
  moving := moving
  ε := ε
  positive := positive
  labels := labels
  output := output
  live := live
  σ := σ
  arrives := arrives
  leaves := leaves
  side j := canonical ds a (anchor j)
  mono j := mono hm a (anchor j)
  shared := shared hm sites a

/-- The original occurrence representative can still be used for
physical observations of the record. -/
theorem record_keep (R : StripIncidence.Record D n) {j : ℕ}
    (hs : R.side j = canonical ds a A) (I : Piece) :
    R.keep I j ↔ ∃ k : ℤ,
      Inside (split ds A.time (lo (I.1-a))) (split ds A.time (lo (I.2-a))) (A.pos + k) := by
  change keep (R.side j) I ↔ _
  rw [hs, canonical_keep, keep]
  exact exists_congr fun k => crosses_iff ds a A I k

include h in
/-- Copy numbers at two linked observations can differ. The difference
is fixed for all strips and all terminal coordinates. -/
theorem Link.inside (u : Link ds A B) (a : ℝ) (I : Piece) (k : ℤ) :
    Inside (split ds A.time (lo (I.1-a))) (split ds A.time (lo (I.2-a))) (A.pos + k) ↔
    Inside (split ds B.time (lo (I.1-a))) (split ds B.time (lo (I.2-a)))
      (B.pos + ↑(k + (index ds B - index ds A))) := by
  rw [← crosses_iff, ← crosses_iff]
  exact crosses_reindex (reindex (u.same h a)) I k

theorem record_keep_reindex (R : StripIncidence.Record D n) {j k : ℕ}
    (eq : ∀ y, R.side j y ↔ R.side k (y-z)) (I : Piece) :
    R.keep I j ↔ R.keep I k := keep_reindex eq I

include h in
theorem record_keep_at (R : StripIncidence.Record D n) {j : ℕ}
    (hs : R.side j = canonical ds a A) (u : Link ds A B) (I : Piece) :
    R.keep I j ↔ ∃ k : ℤ,
      Inside (split ds B.time (lo (I.1-a))) (split ds B.time (lo (I.2-a))) (B.pos + k) :=
  record_keep R (hs.trans (u.same h a)) I

/-- Read the actual row of observations, choosing representatives just
as for the occurrence anchors. -/
def right (ds : List Slab) (a : ℝ) (row : ℝ → ℕ → Anchor) (t : ℝ) (j : ℕ) :=
  canonical ds a (row t j)

include h in
theorem right_mono (a : ℝ) (row : ℝ → ℕ → Anchor) (t : ℝ) (j : ℕ) :
    Antitone (right ds a row t j) := mono h _ _

theorem fronts_iff (R : FiniteStrips.Run) {j : ℕ}
    (hr : R.right t j = canonical ds a A) (I : Piece) :
    j ∈ R.fronts I t ↔ ∃ k : ℤ,
      Inside (split ds A.time (lo (I.1-a))) (split ds A.time (lo (I.2-a))) (A.pos + k) := by
  change keep (R.right t j) I ↔ _
  rw [hr, canonical_keep, keep]
  exact exists_congr fun k => crosses_iff ds a A I k

include h in
theorem fronts_invariant (R : FiniteStrips.Run) {j : ℕ} {u : ℝ}
    (ht : R.right t j = canonical ds a A) (hu : R.right u j = canonical ds a B)
    (path : Link ds A B) (I : Piece) : j ∈ R.fronts I t ↔ j ∈ R.fronts I u := by
  change keep (R.right t j) I ↔ keep (R.right u j) I
  rw [ht, hu, path.same h a]

include h in
theorem read_side (R : StripIncidence.Record D n) {a b origin : ℝ}
    {row : ℝ → ℕ → Anchor} (hs : ∀ j, R.side j = canonical ds origin (anchor j))
    (obs : ∀ t ∈ Icc a b, ∀ j ∈ R.live (R.stage a b t), Link ds (row t j) (anchor j)) :
    ∀ t ∈ Icc a b, ∀ j ∈ R.live (R.stage a b t), right ds origin row t j = R.side j :=
  fun t ht j hj => ((obs t ht j hj).same h origin).trans (hs j).symm

/-- The curve is Lipschitz including its constant extensions. -/
theorem curve_lip (ds : List Slab) (a b x : ℝ) : Lip (fun t => curve ds a b t x) := by
  have he (p : Cut) (s : ℝ) : (walk ds p s).x = (follow ds p (max s 0)).x := by
    rcases le_total s 0 with h₀ | h₀
    · rw [max_eq_right h₀, follow_start]
      cases ds with
      | nil => rfl
      | cons => rw [walk, ite_eq_left h₀]
    rw [max_eq_left h₀, walk_x _ _ h₀]
  have ht : Lip (fun t => max (b-t) 0) :=
    ((Lip.const b).sub ⟨1, LipschitzWith.of_dist_le_mul (by simp)⟩).max (Lip.const 0)
  have hu (p : Cut) : Lip (fun t => (follow ds p (max (b-t) 0)).x) :=
    ⟨_, (follow_lip ds p).choose_spec.comp ht.choose_spec⟩
  simp only [curve, split, AssignedStrips.shift, lo, he]
  exact (Lip.const _).add ((hu _).add (Lip.const _))

end PeriodicLift
end PeriodicEuler
end
