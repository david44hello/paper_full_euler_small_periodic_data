-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagPast
public import PeriodicEuler.TagAppend
public import PeriodicEuler.CycleTagOutput
public import PeriodicEuler.TagFill
public import PeriodicEuler.TagUpper

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.TagRows.Scheme
open FreeFlight PrefixLink.CrossingGeometry Finiteness
open LocalGeneration (Tags births)

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {z x : Memory} {e : Ticket} {s : Pending} {t : ℝ}

/-- The new names read the assigned packet. Every surviving bystander
retains its old label and hence its family below the old count. -/
private theorem exchange_labels {g : Scheme A z} (u : g.StateAt x e.before s t)
    (trace : e.trace = x.entries) {fam : Names} {fresh : Label}
    (agree : ∀ i < g.count x.size, fam i = u.q.family i)
    (located : Located e.packet e.names fresh fam)
    (limit : ∀ i ∈ Roster.ids (Signed e.packet e.names fresh), i < g.count (x.size+1)) :
    Live (e.after A) e.next (exchange u.label fresh e) fam ∧
    ∀ i ∈ (e.after A).labels, (e.next i).kind.isSome →
      exchange u.label fresh e i < g.count (x.size+1) := by
  have more : g.count x.size ≤ g.count (x.size+1) := by
    unfold count markCount
    rw [BornTags.History.pointer]
    exact Nat.le_add_right _ _
  have post (i : ℕ) (hi : i ∈ (e.after A).labels) (a : Family × ℝ)
      (ha : (e.next i).kind = some a) :
      fam (exchange u.label fresh e i) = a.1 ∧
        exchange u.label fresh e i < g.count (x.size+1) := by
    by_cases hn : i ∈ e.names
    · simp only [Ticket.next, splice, exchange, ite_eq_left hn] at ha ⊢
      exact ⟨located i hn a ha, limit _ (id_mem hn ha)⟩
    have old : i ∈ e.before.labels := by
      simp only [Ticket.after, result, replace, Finset.mem_union, Finset.mem_erase,
        List.mem_toFinset, hn, or_false] at hi
      exact hi.2.2
    simp only [Ticket.next, splice, exchange, ite_eq_right hn, trace] at ha ⊢
    have small := u.small i old (by simp [ha])
    exact ⟨(agree _ small).trans (u.live i old a ha), small.trans_le more⟩
  refine ⟨fun i hi a ha => (post i hi a ha).1, ?_⟩
  intro i hi h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  exact (post i hi a ha).2

/-- At a physical ticket, choose both parent slots, the extended family map
and a labeling of the actual packet with all signed multiplicities. -/
theorem edge (g : Scheme A z) (u : g.StateAt x e.before s t)
    (trace : e.trace = x.entries) (hi : x.size < z.size) (index : z.atStep x.size hi = e) :
    ∃ fam : Names, ∃ parents : ℕ × ℕ, ∃ fresh : Label,
      (∀ i < g.count x.size, fam i = u.q.family i) ∧
      (let q' := push u.q x.size fam parents []
       let τ := tags g.d A.ε q' x.size
       Signed e.trace e.heads u.label = τ.incoming (g.d.event x.size) ∧
       Signed e.packet e.names fresh =
         τ.outgoing (gen g.d A.ε u.q x.size) A.ε (g.d.event x.size)) ∧
      Live (e.after A) e.next (exchange u.label fresh e) fam ∧
      ∀ i ∈ (e.after A).labels, (e.next i).kind.isSome →
        exchange u.label fresh e i < g.count (x.size+1) := by
  let a := g.reel.tape.meeting x.size hi
  have pair : Ticket.PairRead A e a := by
    rw [← index]
    exact g.reel.tape.pair hi
  have hit : e.before.Incoming e.pair := by
    rw [← index]
    exact (g.reel.tape.valid_at hi).1.incoming
  have event : g.d.event x.size = a.choose A.θ :=
    g.reel.tape.event (st := g.reel.stages g.init) (tr := fun _ _ => []) hi
  have left : (x.entries e.pair.1).kind = some a.first := by rw [← trace, pair.left]
  have right : (x.entries e.pair.2).kind = some a.next := by rw [← trace, pair.right]
  have fl := u.live _ hit.left _ left
  have fr := u.live _ hit.right _ right
  have bl := u.small _ hit.left (by simp [left])
  have br := u.small _ hit.right (by simp [right])
  let parents := if a.first.1 = Family.contact then (u.label e.pair.2, u.label e.pair.1)
    else (u.label e.pair.1, u.label e.pair.2)
  let τ : Tags := ⟨parents.1, parents.2, g.count x.size⟩
  have slots : τ.first < τ.base ∧ τ.other < τ.base ∧
      u.q.family τ.first = (if a.first.1 = Family.contact then a.next.1 else a.first.1) ∧
      u.q.family τ.other = (if a.first.1 = Family.contact then a.first.1 else a.next.1) := by
    by_cases h : a.first.1 = Family.contact <;> simp [τ, parents, h, bl, br, fl, fr]
  obtain ⟨fam, agree, bound, values⟩ :=
    a.tag_output A.θ τ (gen g.d A.ε u.q x.size) u.q.family
      slots.1 slots.2.1 slots.2.2.1 slots.2.2.2
  obtain ⟨fresh, located, signed⟩ := TagRows.assign (f := e.packet)
    pair.result.packet.unique _ fam (fun k => by rw [pair.result.roster.family_eq k]; exact values k)
  have limit : ∀ i ∈ Roster.ids (Signed e.packet e.names fresh), i < g.count (x.size+1) := by
    rw [signed]
    unfold count markCount
    rw [BornTags.History.pointer, event]
    exact bound
  refine ⟨fam, parents, fresh, agree, ?_, exchange_labels u trace agree located limit⟩
  have tag : tags g.d A.ε (push u.q x.size fam parents []) x.size = τ := by
    simp only [tags, push, Function.update_self, τ, count]
  dsimp only
  rw [tag, event, a.tag_input]
  refine ⟨?_, signed⟩
  by_cases h : a.first.1 = Family.contact <;>
    simp [Signed, Ticket.heads, pair.left, pair.right, τ, parents, h] <;> rfl

end Cycle.TagRows.Scheme
end PeriodicEuler
end
end
