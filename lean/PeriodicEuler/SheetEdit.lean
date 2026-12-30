-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandSheet

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open AssignedStrips (Run Point Joins Index)
open Cycle.SlabMoves
open StripMoves (segments)
open Strands.Book
open StripProduct (Mark stamp stamps)
open PrefixLink.CrossingGeometry
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ}

private theorem sheetEdit_map_eq {α β : Type*} {s : Multiset α} {m : α → β}
    {p q : α → Prop} [dp : DecidablePred p] [dq : DecidablePred q]
    (h : ∀ x, p x ↔ q x) :
    (s.filter p).map m = (s.filter q).map m := by
  have e : p = q := funext fun x => propext (h x)
  subst q
  cases Subsingleton.elim dp dq
  rfl

private theorem sheetEdit_fiber {α : Type*} (s : Multiset α) (E : α → Point)
    (M : α → Stamp D) (hm : ∀ f, (M f).2 = (E f).x)
    (X : Point) (P : Point → Prop) [DecidablePred P] :
    (((s.filter fun f => (E f).level = X.level ∧ P (E f)).map M).filter
      (fun m => m.2 = X.x)) =
      if P X then (s.filter fun f => E f = X).map M else 0 := by
  calc
    _ = (s.filter fun f => E f = X ∧ P X).map M := by
      rw [Multiset.filter_map, Multiset.filter_filter]
      apply sheetEdit_map_eq
      intro f
      have key : ((E f).level = X.level ∧ P (E f)) ∧ (M f).2 = X.x ↔
          E f = X ∧ P X := by
        rw [hm f]
        constructor
        · rintro ⟨⟨hl, hp⟩, hx⟩
          have he : E f = X := AssignedStrips.Point.ext hl hx
          exact ⟨he, he ▸ hp⟩
        · rintro ⟨he, hp⟩
          rw [he]
          exact ⟨⟨rfl, hp⟩, rfl⟩
      exact and_comm.trans key
    _ = _ := by
      by_cases hp : P X <;> simp [hp]

private theorem sheetEdit_site (a : Strands.Book σ n) (X : Point) (i : ℕ) :
    ((a.sheet X.level i).filter (fun m => m.2 = X.x)) =
      if a.doneAt i X then (outgoing D X).map a.footStamp
      else (incoming D X).map a.topStamp := by
  rw [sheet, Multiset.filter_add,
    sheetEdit_fiber (segments D) (fun f => f.top) a.topStamp
      (fun _ => rfl) X (fun Y => ¬ a.doneAt i Y),
    sheetEdit_fiber (segments D) (fun f => f.foot) a.footStamp
      (fun _ => rfl) X (a.doneAt i)]
  by_cases h : a.doneAt i X <;> simp [h, incoming, outgoing]

private theorem sheetEdit_done_away (a : Strands.Book σ n) (j : Fin n)
    (Y : Point) (hx : Y.x ≠ (a.event j).x) :
    a.doneAt j.val Y ↔ a.doneAt (j.val+1) Y := by
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
  · rintro ⟨k, hk, he⟩
    have hne : k.val ≠ j.val := by
      intro h
      have e : k = j := Fin.ext h
      subst k
      exact hx (congrArg AssignedStrips.Point.x he.symm)
    exact ⟨k, lt_of_le_of_ne (Nat.le_of_lt_succ hk) hne, he⟩

/-- Arrival, departure and unchanged background at one physical edit. -/
theorem Strands.Book.sheet_edit (a : Strands.Book σ n) (j : Fin n) :
    let X := a.event j
    ((a.before j).filter (fun m => m.2 = X.x)) = (incoming D X).map a.topStamp ∧
    ((a.after j).filter (fun m => m.2 = X.x)) = (outgoing D X).map a.footStamp ∧
    ((a.before j).filter (fun m => m.2 ≠ X.x)) = ((a.after j).filter (fun m => m.2 ≠ X.x)) := by
  have hb : ¬ a.doneAt j.val (a.event j) := by
    rintro ⟨k, hk, he⟩
    have e : k = j := a.event_inj he
    subst k
    exact (Nat.lt_irrefl _) hk
  have ha : a.doneAt (j.val+1) (a.event j) :=
    ⟨j, Nat.lt_succ_self _, rfl⟩
  dsimp only [before, after]
  refine ⟨?_, ?_, ?_⟩
  · rw [sheetEdit_site, ite_eq_right hb]
  · rw [sheetEdit_site, ite_eq_left ha]
  · simp only [sheet, Multiset.filter_add, Multiset.filter_map,
      Multiset.filter_filter]
    apply congrArg₂ (· + ·)
    · apply sheetEdit_map_eq
      intro f
      by_cases hx : f.top.x = (a.event j).x
      · simp [topStamp, hx]
      · simp [topStamp, hx, sheetEdit_done_away a j f.top hx]
    · apply sheetEdit_map_eq
      intro f
      by_cases hx : f.foot.x = (a.event j).x
      · simp [footStamp, hx]
      · simp [footStamp, hx, sheetEdit_done_away a j f.foot hx]

end PeriodicEuler
end
end
