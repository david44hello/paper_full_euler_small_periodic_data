-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.AssignedStrips

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace StripMoves

open AssignedStrips
open EntropyStep (History)

set_option autoImplicit false

/-! Lemma 4.8. List the changes of one sound family in forward time.
The two incidence counts are on segments, before taking strengths or
restricting to a maximal strip. Levels are numbered backwards from r. -/

variable {D : Run} {σ : Segment D → ℝ} {h : Joins D} {P : Index D}
  {L : List (Item D)} {s t : Multiset (Segment D)} {M : ℝ}

/-- Unposted continuations include the ordinary joins between slabs. -/
inductive Kind where
  | pass
  | contact (k : ℝ)
  | opposite (a : ℝ)

/-- One row per arrival point. At a birth list the outgoing pieces of
the fan individually. An absent continuation has zero signed strength. -/
inductive Row (D : Run) where
  | birth (g : Segment D)
  | one (f : Segment D) (kind : Kind) (out : Option (Segment D))
      (joins : ∀ g ∈ out, f.top = g.foot)
  | two (f g : Segment D) (meet : f.top = g.top) (out : Option (Segment D))
      (joins : ∀ u ∈ out, f.top = u.foot)

namespace Row

def point : Row D → Point
  | .birth g => g.foot
  | .one f .. | .two f .. => f.top

def index (h : Joins D) : Row D → Index D
  | .birth g => owner h g
  | .one f .. | .two f .. => owner h f

def incoming : Row D → Multiset (Segment D)
  | .birth _ => 0
  | .one f .. => {f}
  | .two f g .. => f ::ₘ {g}

def outgoing : Row D → Multiset (Segment D)
  | .birth g => {g}
  | .one _ _ o _ | .two _ _ _ o _ => o.toList

def post : Row D → List (Item D)
  | .birth _ | .one _ .pass .. => []
  | .one f (.contact k) .. => [.contact f k]
  | .one f (.opposite a) .. => [.opposite f a]
  | .two f g e .. => [.same f g e]

def allowed (σ : Segment D → ℝ) : Row D → Prop
  | .two f g .. => ¬ (0 < σ f ∧ 0 < σ g)
  | _ => True

def change (σ : Segment D → ℝ) (a : Row D) :=
  (a.outgoing.map σ).sum - (a.incoming.map σ).sum

/-- A point with arrivals occurs just once. Simultaneous events at
different points can be listed in either order. -/
def earlier (a b : Row D) : Prop :=
  b.point.level ≤ a.point.level ∧ (a.point = b.point → a.incoming = 0)

variable {a : Row D} {f : Segment D}

theorem input (hf : f ∈ a.incoming) (h : Joins D) :
    f.top = a.point ∧ owner h f = a.index h := by
  cases a with
  | birth => simp [incoming] at hf
  | one => simp [incoming] at hf; subst f; exact ⟨rfl, rfl⟩
  | two u v e =>
    simp [incoming] at hf
    rcases hf with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨e.symm, owner_same h e.symm⟩

theorem output (hf : f ∈ a.outgoing) (h : Joins D) :
    f.foot = a.point ∧ owner h f = a.index h := by
  cases a with
  | birth => simp [outgoing] at hf; subst f; exact ⟨rfl, rfl⟩
  | one u k o j | two u _ _ o j =>
    have e := j f (by simpa [outgoing] using hf)
    exact ⟨e.symm, (owner_through h e).symm⟩

theorem terminal (ha : a.index h = P) (hl : a.point.level ≤ P.val.level) :
    a.point = P.val ∧ a.incoming ≠ 0 := by
  cases a with
  | birth g =>
    have hm := ((owner_iff h g P).mp ha).level
    exact False.elim ((Nat.not_succ_le_self g.i.val) (hl.trans hm))
  | one f | two f =>
    have hb := (owner_iff h f P).mp ha
    exact ⟨hb.eq_of_level (le_antisymm hb.level hl), by simp [incoming]⟩

end Row

variable {R : List (Row D)} {a : Row D}

def inputs (R : List (Row D)) := (R.map Row.incoming).sum
def outputs (R : List (Row D)) := (R.map Row.outgoing).sum
def items (R : List (Row D)) := R.flatMap Row.post

def restrict (h : Joins D) (P : Index D) (s : Multiset (Segment D)) :=
  s.filter fun f => owner h f = P

def rows (h : Joins D) (P : Index D) (R : List (Row D)) :=
  R.filter fun a => decide (a.index h = P)

/-- Charge the absolute net change at each interior interaction.
The terminal interaction is omitted even if the incoming sum is nonzero. -/
def source (σ : Segment D → ℝ) (P : Index D) (R : List (Row D)) :=
  (R.map fun a => if a.point = P.val then 0 else |a.change σ|).sum

private theorem restrict_sum (h : Joins D) (P : Index D) (R : List (Row D))
    (F : Row D → Multiset (Segment D))
    (hf : ∀ a, ∀ f ∈ F a, owner h f = a.index h) :
    restrict h P (R.map F).sum = ((rows h P R).map F).sum := by
  induction R with
  | nil => simp [rows, restrict]
  | cons a R ih =>
    have e : restrict h P (F a) = if a.index h = P then F a else 0 := by
      split
      · exact Multiset.filter_eq_self.mpr fun f hw => (hf a f hw).trans ‹_›
      · exact Multiset.filter_eq_nil.mpr fun f hw he => ‹a.index h ≠ P› ((hf a f hw).symm.trans he)
    simp only [List.map_cons, List.sum_cons, restrict, Multiset.filter_add] at ih e ⊢
    by_cases ha : a.index h = P <;> simp [e, ha, ih, rows] at *

theorem restrict_balance (h : Joins D) (P : Index D)
    (bal : s + outputs R = inputs R + t) :
    restrict h P s + outputs (rows h P R) = inputs (rows h P R) + restrict h P t := by
  have e := congrArg (restrict h P) bal
  have add (u v : Multiset (Segment D)) :
      restrict h P (u + v) = restrict h P u + restrict h P v := Multiset.filter_add _ _ _
  rw [add, add, outputs, inputs,
    restrict_sum h P R _ (fun _ _ hf => (Row.output hf h).2),
    restrict_sum h P R _ (fun _ _ hf => (Row.input hf h).2)] at e
  exact e

theorem entries_rows (h : Joins D) (σ : Segment D → ℝ) (P : Index D) (R : List (Row D)) :
    entries h σ (items (rows h P R)) P = entries h σ (items R) P := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    unfold rows items at *
    by_cases ha : a.index h = P
    · simp only [List.filter_cons, decide_eq_true ha, ite_true, List.flatMap_cons]
      cases a with
      | one f k => cases k <;> simp [Row.post, entries, ih]
      | _ => simp [Row.post, entries, ih]
    · simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ite_false,
        List.flatMap_cons, ih]
      cases a with
      | one f k => cases k <;> simp [Row.post, entries, Item.index, Row.index] at * <;> simp [ha]
      | two => simp [Row.post, entries, Item.index, Row.index] at *; simp [ha]
      | birth => rfl

private theorem mem_outputs {f : Segment D} (hf : f ∈ outputs R) :
    ∃ b ∈ R, f ∈ b.outgoing := by
  induction R with
  | nil => simp [outputs] at hf
  | cons b R ih =>
    rcases Multiset.mem_add.mp (show f ∈ b.outgoing + outputs R by
      simpa only [outputs, List.map_cons, List.sum_cons] using hf) with hu | hu
    · exact ⟨b, List.mem_cons_self, hu⟩
    · obtain ⟨c, hc, hg⟩ := ih hu
      exact ⟨c, List.mem_cons_of_mem _ hc, hg⟩

/-- An input of the current row cannot occur among current or future
outputs. Its foot is one level earlier than its top. Thus the incidence
identity determines a single multiset of bystanders on both sides. -/
theorem peel (h : Joins D) (ord : ∀ b ∈ R, a.earlier b)
    (bal : s + outputs (a :: R) = inputs (a :: R) + t) :
    ∃ r, s = a.incoming + r ∧ (a.outgoing + r) + outputs R = inputs R + t := by
  let p := fun f : Segment D => f.top.level = a.point.level
  have hin : a.incoming.filter p = a.incoming :=
    Multiset.filter_eq_self.mpr fun f hf => congrArg Point.level (Row.input hf h).1
  have hout : (outputs (a :: R)).filter p = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro f hf he
    obtain ⟨b, hb, hf⟩ := mem_outputs hf
    have hl : b.point.level ≤ a.point.level := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      · exact (ord b hb).1
    rw [← (Row.output hf h).1, ← (show f.top.level = _ from he)] at hl
    exact Nat.not_succ_le_self _ hl
  have le : a.incoming ≤ s + outputs (a :: R) := by
    rw [bal, inputs, List.map_cons, List.sum_cons, add_assoc]
    exact Multiset.le_add_right _ _
  have hd := Multiset.filter_le_filter p le
  rw [hin, Multiset.filter_add, hout, add_zero] at hd
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp (hd.trans (Multiset.filter_le _ _))
  refine ⟨r, hr, ?_⟩
  rw [hr, inputs, outputs, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
    add_assoc, add_assoc a.incoming, add_left_comm r] at bal
  exact add_left_cancel (by simpa only [add_assoc, inputs, outputs] using bal)

/-- The left trace at the end of a strip, with the last incoming
segments retained in case of extinction. -/
def last (σ : Segment D → ℝ) (P : Index D) (s : Multiset (Segment D)) :=
  (s.filter fun f => f.top = P.val).map σ

private theorem last_cons (h : Joins D) (σ : Segment D → ℝ) (P : Index D)
    (a : Row D) (R : List (Row D)) (t : Multiset (Segment D)) :
    last σ P (inputs (a :: R) + t) =
      (if a.point = P.val then a.incoming.map σ else 0) + last σ P (inputs R + t) := by
  have he : (a.incoming.filter fun f => f.top = P.val) =
      if a.point = P.val then a.incoming else 0 := by
    split
    · exact Multiset.filter_eq_self.mpr fun _ hf => (Row.input hf h).1.trans ‹_›
    · exact Multiset.filter_eq_nil.mpr fun _ hf e =>
        ‹a.point ≠ P.val› ((Row.input hf h).1.symm.trans e)
  simp only [last, inputs, List.map_cons, List.sum_cons, add_assoc,
    Multiset.filter_add, he, Multiset.map_add]
  split <;> simp

def Row.cost (σ : Segment D → ℝ) : Row D → ℝ
  | .two f g .. => Merges.cost (σ f) (σ g)
  | _ => 0

def interior (σ : Segment D → ℝ) (P : Index D) (R : List (Row D)) :=
  (R.map fun a => if a.point = P.val then 0 else a.cost σ).sum

private theorem same_cons (ha : a.index h = P) :
    (entries h σ (items (a :: R)) P).same =
      a.cost σ + (entries h σ (items R) P).same := by
  cases a with
  | one f k =>
    simp only [Row.index] at ha
    cases k <;> simp [items, Row.post, entries, Item.index, ha, Entries.post, Row.cost]
  | birth => simp [items, Row.post, Row.cost]
  | two =>
    simp only [Row.index] at ha
    simp [items, Row.post, entries, Item.index, ha, Entries.post, Row.cost]

/-- Convert a physical replacement to a single move on signed strengths.
The change is calculated from the input and output multisets themselves. -/
theorem Row.move (nz : ∀ f, σ f ≠ 0) (ok : a.allowed σ) (r : Multiset (Segment D)) :
    Merges.Move ((a.incoming + r).map σ) ((a.outgoing + r).map σ)
      (a.cost σ) |a.change σ| := by
  cases a with
  | birth g =>
    simpa [incoming, outgoing, cost, change, Merges.emit, nz] using
      Merges.Move.change (r.map σ) 0 (σ g)
  | one f k o =>
    cases o with
    | none =>
      simpa [incoming, outgoing, cost, change, Merges.emit, nz] using
        Merges.Move.change (r.map σ) (σ f) 0
    | some g =>
      simpa [incoming, outgoing, cost, change, Merges.emit, nz] using
        Merges.Move.change (r.map σ) (σ f) (σ g)
  | two f g e o =>
    cases o with
    | none =>
      simpa [incoming, outgoing, cost, change, Merges.emit, nz] using
        Merges.Move.merge (r.map σ) (σ f) (σ g) 0 ok
    | some u =>
      simpa [incoming, outgoing, cost, change, Merges.emit, nz] using
        Merges.Move.merge (r.map σ) (σ f) (σ g) (σ u) ok

private theorem strength {f : Segment D} (hf : f ∈ s) :
    |σ f| ≤ Merges.mass (s.map σ) := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hf
  rw [Multiset.map_cons, Merges.mass_cons]
  exact le_add_of_nonneg_right (Merges.mass_nonneg _)

/-- The chain stops on the left trace. Its cost and the posted cost
can differ by one merge of two fronts present on that trace. -/
structure Result (u v : Multiset ℝ) (c p posted : ℝ) : Prop where
  chain : Merges.Chain u v c p
  terminal : posted = c ∨ ∃ x y r, v = x ::ₘ y ::ₘ r ∧
    ¬ (0 < x ∧ 0 < y) ∧ posted = c + Merges.cost x y

namespace Result

variable {u v w : Multiset ℝ} {c p b d q : ℝ}

theorem history (r : Result u v c p b) (cap : Merges.mass u + p ≤ M) : History M v b := by
  rcases r with ⟨chain, rfl | ⟨x, y, t, rfl, sign, rfl⟩⟩
  · exact .finish chain cap
  · exact .cancel chain cap sign

theorem cons (step : Merges.Move u v d q) (r : Result v w c p b) :
    Result u w (d + c) (q + p) (d + b) := by
  refine ⟨.cons step r.chain, ?_⟩
  rcases r.terminal with rfl | ⟨x, y, t, he, sign, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, y, t, he, sign, (add_assoc _ _ _).symm⟩

end Result

private theorem stop (ok : a.allowed σ) (t : Multiset (Segment D)) :
    Result ((a.incoming + t).map σ) ((a.incoming + t).map σ) 0 0 (a.cost σ) := by
  refine ⟨.refl _, ?_⟩
  cases a with
  | two f g =>
    exact Or.inr ⟨σ f, σ g, t.map σ, by simp [Row.incoming], ok, (zero_add _).symm⟩
  | _ => exact Or.inl rfl

/-- Local form for a single strip. In addition to the chain, control
every incident segment, even at an interaction not posted to either
crossing list. Only the final trace has to be specified. -/
theorem execute (nz : ∀ f, σ f ≠ 0) (ord : R.Pairwise Row.earlier)
    (localRows : ∀ a ∈ R, a.index h = P ∧ a.allowed σ)
    (bal : s + outputs R = inputs R + t) (fin : ∀ f ∈ t, f.top = P.val) :
    Result (s.map σ) (last σ P (inputs R + t)) (interior σ P R) (source σ P R)
      (entries h σ (items R) P).same ∧
    ∀ f ∈ inputs R + t, |σ f| ≤ Merges.mass (s.map σ) + source σ P R := by
  have ht : last σ P t = t.map σ := by rw [last, Multiset.filter_eq_self.mpr fin]
  induction R generalizing s with
  | nil =>
    have hs : s = t := by simpa [inputs, outputs] using bal
    subst s
    simp only [inputs, List.map_nil, List.sum_nil, zero_add, ht, interior, source, items,
      List.flatMap_nil, entries, add_zero]
    exact ⟨⟨.refl _, Or.inl rfl⟩, fun _ hf => strength hf⟩
  | cons a R ih =>
    obtain ⟨ha, ok⟩ := localRows a List.mem_cons_self
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨r, rfl, next⟩ := peel h first bal
    have rest : ∀ b ∈ R, b.index h = P ∧ b.allowed σ :=
      fun b hb => localRows b (List.mem_cons_of_mem _ hb)
    rw [last_cons h, same_cons ha]
    by_cases he : a.point = P.val
    · have done : R = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        have e := first b hb
        have eb := Row.terminal (rest b hb).1 (e.1.trans_eq (congrArg Point.level he))
        exact (Row.terminal ha (congrArg Point.level he).le).2 (e.2 (he.trans eb.1.symm))
      subst R
      have empty : a.outgoing = 0 := by
        have term : P.val ∈ terminals D := (Finset.mem_filter.mp P.property).1
        exact Multiset.eq_zero_of_forall_notMem fun f hf =>
          (mem_terminals.mp term).2 ⟨f, (Row.output hf h).1.trans he⟩
      have er : r = t := by simpa [inputs, outputs, empty] using next
      subst r
      simp only [inputs, List.map_nil, List.sum_nil, zero_add, ht, interior, source, items,
        List.flatMap_nil, entries, add_zero, List.map_cons, List.sum_cons, he, ite_true]
      rw [← Multiset.map_add]
      exact ⟨stop ok t, fun _ hf => strength hf⟩
    · obtain ⟨result, wave⟩ := ih tail rest next
      have step := Row.move nz ok r
      have nonneg := result.chain.source_nonneg
      simp only [zero_add, source, interior,
        List.map_cons, List.sum_cons, he, ite_false] at nonneg ⊢
      refine ⟨Result.cons step result, ?_⟩
      intro f hf
      rw [inputs, List.map_cons, List.sum_cons, add_assoc] at hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact (strength (σ := σ) (Multiset.mem_add.mpr (Or.inl hf) :
          f ∈ a.incoming + r)).trans
            (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) nonneg))
      · have hm := (step.estimate (M := Merges.mass ((a.incoming + r).map σ)) le_rfl).1
        exact (wave f hf).trans ((add_le_add_left hm _).trans_eq (add_assoc _ _ _))

/-- All physical segments, each once, in the chosen period. -/
def segments (D : Run) : Multiset (Segment D) :=
  let _ := Fintype.ofFinite (Segment D)
  Finset.univ.val

theorem mem_segments (f : Segment D) : f ∈ segments D := by
  let _ := Fintype.ofFinite (Segment D)
  exact Finset.mem_univ f

def initial (D : Run) := (segments D).filter fun f => f.foot.level = D.length
def final (D : Run) := (segments D).filter fun f => f.top.level = 0

def firstTrace (h : Joins D) (σ : Segment D → ℝ) (P : Index D) :=
  (restrict h P (initial D)).map σ

def lastTrace (σ : Segment D → ℝ) (P : Index D) := last σ P (segments D)

theorem present {f : Segment D} (e : P.val = f.top) : σ f ∈ lastTrace σ P :=
  Multiset.mem_map.mpr ⟨f, Multiset.mem_filter.mpr ⟨mem_segments f, e.symm⟩, rfl⟩

private theorem last_restrict (h : Joins D) (σ : Segment D → ℝ) (P : Index D) :
    last σ P (restrict h P (segments D)) = lastTrace σ P := by
  unfold lastTrace last restrict
  rw [Multiset.filter_filter]
  apply congrArg (Multiset.map σ)
  apply Multiset.filter_congr
  intro f _
  exact ⟨And.left, fun e => ⟨e, (owner_iff h f P).mpr (by rw [e]; exact Below.refl _ _)⟩⟩

/-- The input and output counts refer to the whole diagram of this
family. They identify every incident segment, including those with equal
strengths. No intermediate traces or estimates on prefixes are supplied. -/
structure Schedule (σ : Segment D → ℝ) (L : List (Item D)) where
  moves : List (Row D)
  ordered : moves.Pairwise Row.earlier
  posted : items moves = L
  starts : initial D + outputs moves = segments D
  ends : inputs moves + final D = segments D
  nonzero : ∀ f, σ f ≠ 0
  sign : ∀ a ∈ moves, a.allowed σ

namespace Schedule

variable (d : Schedule σ L) (h : Joins D) (P : Index D)

/-- The initial variation plus the sum of strip sources. -/
def total := Merges.mass (firstTrace h σ P) + source σ P (rows h P d.moves)

theorem run :
    Result (firstTrace h σ P) (lastTrace σ P) (interior σ P (rows h P d.moves))
      (source σ P (rows h P d.moves)) (entries h σ L P).same ∧
    ∀ f, owner h f = P → |σ f| ≤ d.total h P := by
  have loc : ∀ a ∈ rows h P d.moves, a.index h = P ∧ a.allowed σ := by
    intro a ha
    obtain ⟨ha, he⟩ := List.mem_filter.mp ha
    exact ⟨of_decide_eq_true he, d.sign a ha⟩
  have fin : ∀ f ∈ restrict h P (final D), f.top = P.val := by
    intro f hf
    obtain ⟨hf, he⟩ := Multiset.mem_filter.mp hf
    rw [← he, owner_final h f (Multiset.mem_filter.mp hf).2]
  have e : inputs (rows h P d.moves) + restrict h P (final D) =
      restrict h P (segments D) := by
    rw [← d.ends, show restrict h P (inputs d.moves + final D) =
      restrict h P (inputs d.moves) + restrict h P (final D) from Multiset.filter_add _ _ _,
      inputs, inputs, restrict_sum h P d.moves _ (fun _ _ hf => (Row.input hf h).2)]
  have res := execute (R := rows h P d.moves) d.nonzero (d.ordered.filter _) loc
    (restrict_balance h P (d.starts.trans d.ends.symm)) fin
  rw [e, last_restrict, entries_rows, d.posted] at res
  exact ⟨res.1, fun f he => res.2 f (Multiset.mem_filter.mpr ⟨mem_segments f, he⟩)⟩

theorem chain :
    Merges.Chain (firstTrace h σ P) (lastTrace σ P) (interior σ P (rows h P d.moves))
      (source σ P (rows h P d.moves)) := (d.run h P).1.chain

/-- The history field of AssignedStrips.Estimates, including the extra
cost of a terminal pair and excluding its source. -/
theorem history (cap : d.total h P ≤ M) :
    History M (lastTrace σ P) (entries h σ L P).same :=
  (d.run h P).1.history cap

theorem wave (cap : d.total h P ≤ M) {f : Segment D} (hf : owner h f = P) :
    |σ f| ≤ M := ((d.run h P).2 f hf).trans cap

end Schedule

/-- Both crossing lists use the incoming segment in the second slot.
This implication does not depend on the order of the interactions. -/
theorem entries_waves (bound : ∀ f, owner h f = P → |σ f| ≤ M) (L : List (Item D)) :
    (∀ p ∈ (entries h σ L P).contacts, |p.2| ≤ M) ∧
    (∀ p ∈ (entries h σ L P).opposite, |p.2| ≤ M) := by
  induction L with
  | nil => simp [entries]
  | cons u L ih =>
    simp only [entries]
    split
    · rename_i ha
      cases u with
      | contact f k =>
        exact ⟨List.forall_mem_cons.mpr ⟨bound f ha, ih.1⟩, ih.2⟩
      | opposite f a =>
        exact ⟨ih.1, List.forall_mem_cons.mpr ⟨bound f ha, ih.2⟩⟩
      | same => exact ih
    · exact ih

namespace Schedule

variable (d : Schedule σ L) (h : Joins D) (P : Index D)

theorem contact_wave (cap : d.total h P ≤ M) :
    ∀ p ∈ (entries h σ L P).contacts, |p.2| ≤ M :=
  (entries_waves (fun _ => d.wave h P cap) L).1

theorem opposite_wave (cap : d.total h P ≤ M) :
    ∀ p ∈ (entries h σ L P).opposite, |p.2| ≤ M :=
  (entries_waves (fun _ => d.wave h P cap) L).2

end Schedule

/-! Comparison with the pointwise definition of the source in §3.
This allows the cap to use a single charge for all the pieces of a fan
belonging to this strip, even if other strips share its point of birth. -/

def net (σ : Segment D → ℝ) (X : Point) (ins outs : Multiset (Segment D)) :=
  ((outs.filter fun f => f.foot = X).map σ).sum -
    ((ins.filter fun f => f.top = X).map σ).sum

/-- At a point represented by a single row this holds automatically.
For the pieces of a fan it is the common sign of the newborn fronts. -/
def Coherent (σ : Segment D → ℝ) (R : List (Row D)) : Prop :=
  ∀ X, (∀ a ∈ R, a.point = X → 0 ≤ a.change σ) ∨
    (∀ a ∈ R, a.point = X → a.change σ ≤ 0)

private theorem select_point (F : Segment D → Point) (u : Multiset (Segment D))
    (X Y : Point) (hu : ∀ f ∈ u, F f = Y) :
    (u.filter fun f => F f = X) = if Y = X then u else 0 := by
  split
  · exact Multiset.filter_eq_self.mpr fun f hf => (hu f hf).trans ‹_›
  · exact Multiset.filter_eq_nil.mpr fun f hf he => ‹Y ≠ X› ((hu f hf).symm.trans he)

private theorem net_cons (h : Joins D) (σ : Segment D → ℝ) (X : Point)
    (a : Row D) (R : List (Row D)) :
    net σ X (inputs (a :: R)) (outputs (a :: R)) =
      (if a.point = X then a.change σ else 0) + net σ X (inputs R) (outputs R) := by
  simp only [net, inputs, outputs, List.map_cons, List.sum_cons, Multiset.filter_add,
    select_point Segment.top a.incoming X a.point (fun _ hf => (Row.input hf h).1),
    select_point Segment.foot a.outgoing X a.point (fun _ hf => (Row.output hf h).1),
    Multiset.map_add, Multiset.sum_add, Row.change]
  split
  · ring
  · simp

private def atPoint (σ : Segment D → ℝ) (X : Point) (a : Row D) :=
  if a.point = X then |a.change σ| else 0

private theorem net_abs (h : Joins D) (coh : Coherent σ R) (X : Point) :
    |net σ X (inputs R) (outputs R)| = (R.map (atPoint σ X)).sum := by
  obtain ⟨w, hw, sign⟩ : ∃ w : ℝ, |w| = 1 ∧
      ∀ a ∈ R, a.point = X → w * a.change σ = |a.change σ| := by
    rcases coh X with pos | neg
    · exact ⟨1, abs_one, fun a ha e => by rw [one_mul, abs_of_nonneg (pos a ha e)]⟩
    · exact ⟨-1, by simp, fun a ha e => by rw [neg_one_mul, abs_of_nonpos (neg a ha e)]⟩
  have eq : w * net σ X (inputs R) (outputs R) = (R.map (atPoint σ X)).sum := by
    clear coh
    induction R with
    | nil => simp [net, inputs, outputs]
    | cons a R ih =>
      rw [net_cons h, mul_add, ih (fun b hb => sign b (List.mem_cons_of_mem a hb)),
        List.map_cons, List.sum_cons, atPoint]
      split
      · rw [sign a List.mem_cons_self ‹_›]
      · rw [mul_zero]
  have hn : 0 ≤ (R.map (atPoint σ X)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
    unfold atPoint
    split <;> simp
  rw [← abs_of_nonneg hn, ← eq, abs_mul, hw, one_mul]

theorem source_eq (h : Joins D) (P : Index D) (coh : Coherent σ R)
    (I : Finset Point) (cover : ∀ a ∈ R, a.point ∈ I) :
    source σ P R = ∑ X ∈ I.erase P.val, |net σ X (inputs R) (outputs R)| := by
  simp_rw [net_abs h coh]
  clear coh
  induction R with
  | nil => simp [source]
  | cons a R ih =>
    have ha := cover a List.mem_cons_self
    have e := ih fun b hb => cover b (List.mem_cons_of_mem _ hb)
    simp only [source, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at e ⊢
    rw [e]
    by_cases he : a.point = P.val <;> simp [atPoint, he, ha]

/-- A cap on initial mass and the actual point charges suffices in
Schedule.history, Schedule.contact_wave and Schedule.opposite_wave. -/
theorem Schedule.total_eq (d : Schedule σ L) (h : Joins D) (P : Index D)
    (coh : Coherent σ d.moves) :
    d.total h P = Merges.mass (firstTrace h σ P) +
      ∑ X ∈ (d.moves.map Row.point).toFinset.erase P.val,
        |net σ X (restrict h P (inputs d.moves)) (restrict h P (outputs d.moves))| := by
  have sub : ∀ a ∈ rows h P d.moves, a ∈ d.moves := fun _ ha => (List.mem_filter.mp ha).1
  have localSign : Coherent σ (rows h P d.moves) := fun X => (coh X).imp
    (fun g a ha => g a (sub a ha)) (fun g a ha => g a (sub a ha))
  unfold total inputs outputs
  simp_rw [restrict_sum h P d.moves Row.incoming (fun _ _ hf => (Row.input hf h).2),
    restrict_sum h P d.moves Row.outgoing (fun _ _ hf => (Row.output hf h).2)]
  exact congrArg (_ + ·) (source_eq h P localSign _ fun a ha =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, sub a ha, rfl⟩))

end StripMoves
end PeriodicEuler
end
end
