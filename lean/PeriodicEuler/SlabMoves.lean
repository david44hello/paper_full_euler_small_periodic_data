-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabEvent
public import PeriodicEuler.StripMoves

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.SlabMoves

open AssignedStrips (Run Point Item)
open StripMoves (Row inputs outputs items segments mem_segments Coherent)
open PrefixLink.CrossingGeometry (Family)
open PassageWindow (family)
open MeetingRule (input)

set_option autoImplicit false

/-! The moves of one sound family at a single point. Incidence counts
segments, so equal signed strengths never identify two arrivals. -/

abbrev incoming (D : Run) (P : Point) := (segments D).filter fun f => f.top = P
abbrev outgoing (D : Run) (P : Point) := (segments D).filter fun g => g.foot = P

variable {D : Run} {P : Point} {σ : AssignedStrips.Segment D → ℝ} {L : List (Item D)}
  {w : Bool} {a c : Family × ℝ} {u : UnitInteractions.Event}

theorem mem_incoming {f : AssignedStrips.Segment D} : f ∈ incoming D P ↔ f.top = P :=
  ⟨fun h => (Multiset.mem_filter.mp h).2, fun h => Multiset.mem_filter.mpr ⟨mem_segments f, h⟩⟩

theorem mem_outgoing {g : AssignedStrips.Segment D} : g ∈ outgoing D P ↔ g.foot = P :=
  ⟨fun h => (Multiset.mem_filter.mp h).2, fun h => Multiset.mem_filter.mpr ⟨mem_segments g, h⟩⟩

def RowsAt (σ : AssignedStrips.Segment D → ℝ) (P : Point) (L : List (Item D))
    (rows : List (Row D)) : Prop :=
  rows.Pairwise Row.earlier ∧ (∀ r ∈ rows, r.point = P ∧ r.allowed σ) ∧
    inputs rows = incoming D P ∧ outputs rows = outgoing D P ∧ items rows = L

/-- A sign condition only for points without arrivals in this family. -/
def BirthSign (σ : AssignedStrips.Segment D → ℝ) (P : Point) : Prop :=
  incoming D P = 0 →
    (∀ g ∈ outgoing D P, 0 ≤ σ g) ∨ (∀ g ∈ outgoing D P, σ g ≤ 0)

private theorem single (r : Row D) (point : r.point = P) (ok : r.allowed σ)
    (ins : r.incoming = incoming D P) (outs : r.outgoing = outgoing D P) (post : r.post = L) :
    RowsAt σ P L [r] ∧ Coherent σ [r] := by
  constructor
  · simp [RowsAt, inputs, outputs, items, point, ok, ins, outs, post]
  · intro X
    rcases le_total 0 (r.change σ) with pos | neg
    · left; simp [pos]
    · right; simp [neg]

private theorem birth_counts (l : List (AssignedStrips.Segment D)) :
    inputs (l.map Row.birth) = 0 ∧
      outputs (l.map Row.birth) = (l : Multiset (AssignedStrips.Segment D)) ∧
      items (l.map Row.birth) = [] := by
  induction l with
  | nil => simp [inputs, outputs, items]
  | cons g l ih =>
    simp only [inputs, outputs, items] at ih ⊢
    simp [-List.map_map, Row.incoming, Row.outgoing, Row.post, ih.1, ih.2.1, ih.2.2]

/-- Each piece of a newly created fan gets its own row. Its contribution
to the change is exactly its signed strength. -/
theorem birth_rows (empty : incoming D P = 0) :
    RowsAt σ P [] ((outgoing D P).toList.map Row.birth) ∧
      (BirthSign σ P → Coherent σ ((outgoing D P).toList.map Row.birth)) := by
  let rows := (outgoing D P).toList.map Row.birth
  have piece (r : Row D) (hr : r ∈ rows) : ∃ g ∈ outgoing D P, r = .birth g := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact ⟨g, Multiset.mem_toList.mp hg, rfl⟩
  have point (r : Row D) (hr : r ∈ rows) : r.point = P ∧ r.allowed σ ∧ r.incoming = 0 := by
    obtain ⟨g, hg, rfl⟩ := piece r hr
    exact ⟨mem_outgoing.mp hg, trivial, rfl⟩
  obtain ⟨ins, outs, post⟩ := birth_counts (outgoing D P).toList
  refine ⟨⟨?_, fun r hr => ⟨(point r hr).1, (point r hr).2.1⟩, ins.trans empty.symm,
    outs.trans (Multiset.coe_toList _), post⟩, ?_⟩
  · apply List.pairwise_of_forall_mem_list
    intro r hr s hs
    exact ⟨by rw [(point r hr).1, (point s hs).1], fun _ => (point r hr).2.2⟩
  · intro sign X
    apply (sign empty).imp
    all_goals
      intro h r hr _
      obtain ⟨g, hg, rfl⟩ := piece r hr
      simpa [Row.change, Row.incoming, Row.outgoing] using h g hg

/-- At an arrival the possible continuation is determined by the whole
outgoing multiset, including extinction. -/
private theorem continuation (small : (outgoing D P).card ≤ 1) :
    ∃ o : Option (AssignedStrips.Segment D), (∀ g ∈ o, P = g.foot) ∧
      (o.toList : Multiset (AssignedStrips.Segment D)) = outgoing D P := by
  by_cases empty : outgoing D P = 0
  · exact ⟨none, by simp, empty.symm⟩
  obtain ⟨g, eq⟩ := Multiset.card_eq_one.mp (le_antisymm small (Multiset.card_pos.mpr empty))
  have foot := mem_outgoing.mp (show g ∈ outgoing D P by simp [eq])
  exact ⟨some g, by simp [foot], eq.symm⟩

/-- The posted segments already lie in the incoming multiset. Thus the
cardinality of the strength reading suffices to exhaust that multiset. -/
theorem rows_of_posts (posted : SlabEvent.Posts w P σ a c u L)
    (read : (incoming D P).map σ = input a c (family w))
    (small : incoming D P ≠ 0 → (outgoing D P).card ≤ 1) :
    ∃ rows, RowsAt σ P L rows ∧ (BirthSign σ P → Coherent σ rows) := by
  have count := congrArg Multiset.card read
  rw [Multiset.card_map] at count
  have cont {f : AssignedStrips.Segment D} (top : f.top = P) :
      ∃ o : Option (AssignedStrips.Segment D), (∀ g ∈ o, f.top = g.foot) ∧
        (o.toList : Multiset (AssignedStrips.Segment D)) = outgoing D P := by
    have live := mem_incoming.mpr top
    rw [top]
    exact continuation (small (fun h => by simp [h] at live))
  have one {f : AssignedStrips.Segment D} (top : f.top = P)
      (sound : input a c (family w) = {σ f}) : {f} = incoming D P := by
    apply Multiset.eq_of_le_of_card_le (Multiset.singleton_le.mpr (mem_incoming.mpr top))
    rw [count, sound, Multiset.card_singleton, Multiset.card_singleton]
  have step {l : List (Item D)} (r : Row D) (point : r.point = P) (ok : r.allowed σ)
      (ins : r.incoming = incoming D P) (outs : r.outgoing = outgoing D P) (post : r.post = l) :
      ∃ rows, RowsAt σ P l rows ∧ (BirthSign σ P → Coherent σ rows) := by
    obtain ⟨rows, coh⟩ := single r point ok ins outs post
    exact ⟨[r], rows, fun _ => coh⟩
  cases posted with
  | empty absent =>
    have empty : incoming D P = 0 := Multiset.card_eq_zero.mp (by rw [count, absent]; rfl)
    exact ⟨_, birth_rows empty⟩
  | @contact f k top sound _ _ _ _ =>
    obtain ⟨o, join, out⟩ := cont top
    exact step (.one f (.contact k) o join) top trivial (one top sound) out rfl
  | @opposite f v top sound _ _ _ _ _ =>
    obtain ⟨o, join, out⟩ := cont top
    exact step (.one f (.opposite v) o join) top trivial (one top sound) out rfl
  | @same f g meet left right sound _ _ negative _ distinct =>
    obtain ⟨o, join, out⟩ := cont left
    have ins : f ::ₘ {g} = incoming D P := by
      apply Multiset.eq_of_le_of_card_le
      · exact (Multiset.cons_le_of_notMem (by simpa using distinct : f ∉ ({g} : Multiset _))).mpr
          ⟨mem_incoming.mpr left, Multiset.singleton_le.mpr (mem_incoming.mpr right)⟩
      · simp [count, sound]
    refine step (.two f g meet o join) left ?_ ins out rfl
    exact fun h => negative.elim (not_lt_of_ge h.1.le) (not_lt_of_ge h.2.le)

/-- Local strip moves for either orientation of a physical event. -/
theorem exists_rows (posted : SlabEvent.Posts w P σ a c u L)
    (read : (incoming D P).map σ = input a c (family w))
    (small : incoming D P ≠ 0 → (outgoing D P).card ≤ 1) :
    ∃ rows, rows.Pairwise Row.earlier ∧ (∀ r ∈ rows, r.point = P ∧ r.allowed σ) ∧
      inputs rows = incoming D P ∧ outputs rows = outgoing D P ∧ items rows = L := by
  obtain ⟨rows, ok, _⟩ := rows_of_posts posted read small
  exact ⟨rows, ok⟩

/-- A common sign at births also gives the pointwise coherence used to
charge the net change of the outgoing fan. -/
theorem exists_coherent_rows (posted : SlabEvent.Posts w P σ a c u L)
    (read : (incoming D P).map σ = input a c (family w))
    (small : incoming D P ≠ 0 → (outgoing D P).card ≤ 1) (sign : BirthSign σ P) :
    ∃ rows, RowsAt σ P L rows ∧ Coherent σ rows := by
  obtain ⟨rows, ok, coh⟩ := rows_of_posts posted read small
  exact ⟨rows, ok, coh sign⟩

/-- A point with no incidence contributes no row. -/
theorem empty_rows (ins : incoming D P = 0) (outs : outgoing D P = 0) :
    RowsAt σ P [] [] ∧ Coherent σ [] := by
  simp [RowsAt, inputs, outputs, items, ins, outs, Coherent]

/-- A bystander continues unposted across the cut. -/
theorem pass_rows {f g : AssignedStrips.Segment D}
    (ins : incoming D P = {f}) (outs : outgoing D P = {g}) :
    ∃ rows, RowsAt σ P [] rows ∧ Coherent σ rows := by
  have top := mem_incoming.mp (show f ∈ incoming D P by simp [ins])
  have foot := mem_outgoing.mp (show g ∈ outgoing D P by simp [outs])
  exact ⟨_, single (.one f .pass (some g) (by simp [top, foot])) top trivial
    ins.symm outs.symm rfl⟩

/-- Away from a physical event, equal counts of at most one suffice. -/
theorem non_event_rows (balance : (incoming D P).card = (outgoing D P).card)
    (small : (incoming D P).card ≤ 1) :
    ∃ rows, RowsAt σ P [] rows ∧ Coherent σ rows := by
  by_cases empty : incoming D P = 0
  · exact ⟨[], empty_rows empty (Multiset.card_eq_zero.mp (by rw [← balance, empty]; rfl))⟩
  have one := le_antisymm small (Multiset.card_pos.mpr empty)
  obtain ⟨f, ins⟩ := Multiset.card_eq_one.mp one
  obtain ⟨g, outs⟩ := Multiset.card_eq_one.mp (balance.symm.trans one)
  exact pass_rows ins outs

end Cycle.SlabMoves
end PeriodicEuler
end
end
