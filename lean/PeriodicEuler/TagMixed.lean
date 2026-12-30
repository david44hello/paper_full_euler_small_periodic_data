-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagRows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle PeriodicEuler.Cycle.TagRows FreeFlight PrefixLink.CrossingGeometry
open Finiteness TransverseGeneration Crossings
open scoped Classical

private theorem mixed_filterMap_eq {α β : Type} {l : List α}
    {u v : α → Option β} (h : ∀ i ∈ l, u i = v i) :
    l.filterMap u = l.filterMap v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ht := ih (fun j hj => h j (by simp [hj]))
    rw [List.filterMap_cons, List.filterMap_cons, h i (by simp), ht]

private theorem mixed_splice {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {e : Ticket} (i : ℕ) :
    (e.after A).x i = (if i ∈ e.names then e.before.x e.pair.1 else e.before.x i) ∧
    e.next i = (if i ∈ e.names then e.packet i else e.trace i) := by
  exact ⟨rfl, rfl⟩

private theorem mixed_rest {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {e : Ticket} (c : Ticket.Cut A e) (valid : e.Valid A)
    (old : ℕ → ℕ) :
    showRow e.before e.trace c.rest old =
      showRow (e.after A) e.next c.rest
        (fun i => if i ∈ e.names then old e.pair.2 else old i) := by
  unfold showRow
  apply mixed_filterMap_eq
  intro i hi
  have hn := (c.away_rest valid hi).2.1
  obtain ⟨hx, ht⟩ := mixed_splice (A := A) (e := e) i
  rw [ite_eq_right hn] at hx ht
  simp only [hx, ht, ite_eq_right hn]

private theorem mixed_heads {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {e : Ticket} (valid : e.Valid A)
    (hp : e.physical = false) (old : ℕ → ℕ) :
    let new := fun i => if i ∈ e.names then old e.pair.2 else old i
    showRow e.before e.trace e.heads old =
      showRow (e.after A) e.next e.names new := by
  intro new
  obtain ⟨a, one, two, names, packet, _⟩ := valid.extra hp
  have same := valid.incoming.same
  simp only [Scene.site_zero] at same
  simp [showRow, Ticket.heads, one, two, Ticket.after, result, replace,
    Ticket.next, splice, new, names, packet, Mixed.names, Mixed.output, same]

theorem Cycle.TagRows.mixed {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {e : Ticket} (c : Ticket.Cut A e) (valid : e.Valid A)
    (hp : e.physical = false) (old : ℕ → ℕ) :
    let new := fun i => if i ∈ e.names then old e.pair.2 else old i
    showRow e.before e.trace (e.heads ++ c.rest) old =
      showRow (e.after A) e.next (e.names ++ c.rest) new := by
  intro new
  rw [TagRows.append, TagRows.append]
  exact congrArg₂ (fun a b : List Mark => a ++ b)
    (mixed_heads valid hp old) (mixed_rest c valid old)

end PeriodicEuler
end
end
