-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabMoves

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open AssignedStrips (Run Point)
open scoped Classical

def StrandNext {D : Run} (hit : Point → Prop) (f g : AssignedStrips.Segment D) : Prop :=
  f.top = g.foot ∧ ¬ hit f.top

def StrandPath {D : Run} (hit : Point → Prop) :=
  Relation.ReflTransGen (@StrandNext D hit)

private theorem strand_reverse {α : Type*} {r : α → α → Prop} {a b : α}
    (p : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen (fun x y => r y x) b a := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    exact Relation.ReflTransGen.head (r := fun x y => r y x) h ih

private theorem strand_common_end {α : Type*} {r : α → α → Prop}
    (inc : ∀ a b c : α, r a c → r b c → a = b)
    {a b : α} (p : Relation.ReflTransGen r a b) :
    ∀ c : α, Relation.ReflTransGen r c b →
      Relation.ReflTransGen r a c ∨ Relation.ReflTransGen r c a := by
  induction p with
  | refl =>
    intro c q
    exact Or.inr q
  | tail p h ih =>
    intro c q
    cases q with
    | refl => exact Or.inl (.tail p h)
    | tail q k =>
      have e := inc _ _ _ h k
      cases e
      exact ih c q

private theorem strand_common_start {α : Type*} {r : α → α → Prop}
    (out : ∀ a b c : α, r a b → r a c → b = c)
    {a b c : α} (p : Relation.ReflTransGen r a b)
    (q : Relation.ReflTransGen r a c) :
    Relation.ReflTransGen r b c ∨ Relation.ReflTransGen r c b := by
  rcases strand_common_end (r := fun x y => r y x)
      (fun x y z => out z x y) (strand_reverse p) c (strand_reverse q) with h | h
  · exact Or.inr (strand_reverse h)
  · exact Or.inl (strand_reverse h)

private theorem strand_equivalence {α : Type*} {r : α → α → Prop}
    (out : ∀ a b c : α, r a b → r a c → b = c)
    (inc : ∀ a b c : α, r a c → r b c → a = b) :
    Equivalence (fun a b =>
      Relation.ReflTransGen r a b ∨ Relation.ReflTransGen r b a) := by
  constructor
  · intro a
    exact Or.inl .refl
  · intro a b h
    exact h.elim Or.inr Or.inl
  · intro a b c hab hbc
    rcases hab with p | p <;> rcases hbc with q | q
    · exact Or.inl (p.trans q)
    · exact strand_common_end inc p c q
    · exact strand_common_start out p q
    · exact Or.inr (q.trans p)

/-- A natural name for each life of a sound wave between physical edits. -/
theorem strand_names {D : Run} (hit : Point → Prop)
    (out : ∀ f g k : AssignedStrips.Segment D, StrandNext hit f g → StrandNext hit f k → g = k)
    (inc : ∀ f g k : AssignedStrips.Segment D, StrandNext hit f k → StrandNext hit g k → f = g) :
    ∃ name : AssignedStrips.Segment D → ℕ, ∀ f g,
      name f = name g ↔ StrandPath hit f g ∨ StrandPath hit g f := by
  let s : Setoid (AssignedStrips.Segment D) :=
    ⟨fun f g => StrandPath hit f g ∨ StrandPath hit g f,
      strand_equivalence (r := @StrandNext D hit) out inc⟩
  let _ := Fintype.ofFinite (Quotient s)
  let e := Fintype.equivFin (Quotient s)
  refine ⟨fun f => (e (Quotient.mk s f)).val, ?_⟩
  intro f g
  constructor
  · intro h
    have he : Quotient.mk s f = Quotient.mk s g := by
      apply e.injective
      exact Fin.ext h
    exact Quotient.exact he
  · intro h
    have he : Quotient.mk s f = Quotient.mk s g := by
      apply Quotient.sound
      exact h
    exact congrArg (fun q => (e q).val) he

end PeriodicEuler
end
end
