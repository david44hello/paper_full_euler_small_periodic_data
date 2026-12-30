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

private theorem tagMark_position {F : Scene ℕ} {f : Data} {l : List ℕ}
    {tag : ℕ → ℕ} {z : TagRows.Mark} (hz : z ∈ showRow F f l tag) :
    ∃ i ∈ l, z.2.x = Int.fract (F.x i) := by
  unfold showRow at hz
  obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hz
  cases hk : (f i).kind with
  | none => simp [hk] at h
  | some a =>
    simp [hk] at h
    subst z
    exact ⟨i, hi, rfl⟩

private theorem tagMark_filters {x : ℝ} {l : List TagRows.Mark} {b : Bool}
    (h : ∀ z ∈ l, atSite x z.2 = b) :
    l.filter (fun z => atSite x z.2) = (if b then l else []) ∧
    l.filter (fun z => !(atSite x z.2)) = (if b then [] else l) := by
  induction l with
  | nil =>
    cases b <;> exact ⟨rfl, rfl⟩
  | cons z l ih =>
    have hz := h z (by simp)
    obtain ⟨ht, ha⟩ := ih (fun w hw => h w (by simp [hw]))
    cases b <;> simp [hz, ht, ha]

private theorem tagRow_split {F : Scene ℕ} {f : Data} {l r : List ℕ}
    {tag : ℕ → ℕ} {x : ℝ}
    (inside : ∀ i ∈ l, Int.fract (F.x i) = Int.fract x)
    (outside : ∀ i ∈ r, Int.fract (F.x i) ≠ Int.fract x) :
    TagRows.packet x (showRow F f (l ++ r) tag) = Signed f l tag ∧
    TagRows.remove x (showRow F f (l ++ r) tag) = showRow F f r tag := by
  have left : ∀ z ∈ showRow F f l tag, atSite x z.2 = true := by
    intro z hz
    obtain ⟨i, hi, hx⟩ := tagMark_position hz
    simp [atSite, hx, inside i hi]
  have right : ∀ z ∈ showRow F f r tag, atSite x z.2 = false := by
    intro z hz
    obtain ⟨i, hi, hx⟩ := tagMark_position hz
    have ne := outside i hi
    simp [atSite, hx, ne]
  obtain ⟨takeLeft, dropLeft⟩ := tagMark_filters left
  obtain ⟨takeRight, dropRight⟩ := tagMark_filters right
  rw [TagRows.append]
  constructor
  · simp [TagRows.packet, List.filter_append, takeLeft, takeRight, TagRows.read]
  · simp [TagRows.remove, List.filter_append, dropLeft, dropRight]

private theorem tagRow_congr {F H : Scene ℕ} {f g : Data} {l : List ℕ}
    {u v : ℕ → ℕ}
    (h : ∀ i ∈ l, F.x i = H.x i ∧ f i = g i ∧ u i = v i) :
    showRow F f l u = showRow H g l v := by
  unfold showRow
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hx, hf, hu⟩ := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.filterMap_cons, hx, hf, hu, ht]

private theorem tagAfter_position {G : Gas} {base : State} {m : GasSolver G base}
    (A : Clock m) (e : Ticket) (i : ℕ) :
    (e.after A).x i =
      if i ∈ e.names then e.before.x e.pair.1 else e.before.x i := by
  rfl

private theorem tagNext_entry (e : Ticket) (i : ℕ) :
    e.next i = if i ∈ e.names then e.packet i else e.trace i := by
  rfl

private theorem tagCut_geometry {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {e : Ticket} (c : Ticket.Cut A e) (valid : e.Valid A) :
    Int.fract (e.before.x e.pair.2) = Int.fract (e.before.x e.pair.1) ∧
    ∀ i ∈ c.rest, i ∉ e.names ∧
      Int.fract (e.before.x i) ≠ Int.fract (e.before.x e.pair.1) := by
  constructor
  · simpa only [Scene.site_zero] using valid.incoming.same
  · intro i hi
    obtain ⟨_, hn, ha⟩ := c.away_rest valid hi
    refine ⟨hn, ?_⟩
    simpa only [Ticket.site, Scene.site_zero] using ha

theorem Cycle.TagRows.splice_at {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {e : Ticket} (c : Ticket.Cut A e) (valid : e.Valid A)
    (old fresh : ℕ → ℕ) :
    let new := fun i => if i ∈ e.names then fresh i else old i
    let l := showRow e.before e.trace (e.heads ++ c.rest) old
    let r := showRow (e.after A) e.next (e.names ++ c.rest) new
    TagRows.packet (e.before.x e.pair.1) l = Signed e.trace e.heads old ∧
      TagRows.packet (e.before.x e.pair.1) r = Signed e.packet e.names fresh ∧
      remove (e.before.x e.pair.1) l = remove (e.before.x e.pair.1) r := by
  let new := fun i => if i ∈ e.names then fresh i else old i
  obtain ⟨same, rest⟩ := tagCut_geometry c valid
  have heads : ∀ i ∈ e.heads,
      Int.fract (e.before.x i) = Int.fract (e.before.x e.pair.1) := by
    intro i hi
    change i ∈ [e.pair.1, e.pair.2] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rfl
    · exact same
  have names : ∀ i ∈ e.names,
      Int.fract ((e.after A).x i) = Int.fract (e.before.x e.pair.1) := by
    intro i hi
    rw [tagAfter_position, ite_eq_left hi]
  have beforeRest : ∀ i ∈ c.rest,
      Int.fract (e.before.x i) ≠ Int.fract (e.before.x e.pair.1) :=
    fun i hi => (rest i hi).2
  have afterRest : ∀ i ∈ c.rest,
      Int.fract ((e.after A).x i) ≠ Int.fract (e.before.x e.pair.1) := by
    intro i hi
    rw [tagAfter_position, ite_eq_right (rest i hi).1]
    exact (rest i hi).2
  have oldSplit := tagRow_split (f := e.trace) (tag := old) heads beforeRest
  have newSplit := tagRow_split (f := e.next) (tag := new) names afterRest
  have packetRow :
      showRow (e.after A) e.next e.names new =
        showRow (e.after A) e.packet e.names fresh := by
    apply tagRow_congr
    intro i hi
    simp [tagNext_entry, new, hi]
  have restRow :
      showRow (e.after A) e.next c.rest new =
        showRow e.before e.trace c.rest old := by
    apply tagRow_congr
    intro i hi
    have hn := (rest i hi).1
    simp [tagAfter_position, tagNext_entry, new, hn]
  refine ⟨oldSplit.1, newSplit.1.trans ?_, ?_⟩
  · rw [← TagRows.read (F := e.after A), packetRow, TagRows.read]
  · exact oldSplit.2.trans (restRow.symm.trans newSplit.2.symm)

end PeriodicEuler
end
end
