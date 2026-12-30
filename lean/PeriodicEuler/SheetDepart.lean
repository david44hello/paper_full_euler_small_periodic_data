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

private theorem depart_fibers {α β : Type} (s : Multiset α)
    (F : α → Point) (w : α → β) (P : Point → Prop) [DecidablePred P]
    (I : Finset Point) (cover : ∀ f, F f ∈ I) :
    (s.filter fun f => P (F f)).map w =
      ∑ X ∈ I, if P X then (s.filter fun f => F f = X).map w else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    let v : Multiset β := if P (F f) then w f ::ₘ 0 else 0
    have step (X : Point) :
        (if P X then ((f ::ₘ s).filter fun g => F g = X).map w else 0) =
          (if X = F f then v else 0) +
          (if P X then (s.filter fun g => F g = X).map w else 0) := by
      by_cases e : F f = X
      · subst X
        by_cases hp : P (F f) <;> simp [v, hp]
      · simp [e, Ne.symm e]
    have hv : (∑ X ∈ I, if X = F f then v else 0) = v := by
      rw [Finset.sum_eq_single_of_mem (F f) (cover f)]
      · simp
      · intro X _ h
        exact ite_eq_right h
    simp_rw [step]
    rw [Finset.sum_add_distrib, hv, ← ih]
    by_cases hp : P (F f) <;> simp [v, hp]

private theorem depart_free (a : Strands.Book σ n) (j : Fin n)
    (last : ∀ k, j < k → (a.event k).level < (a.event j).level)
    (X : Point) (level : X.level = (a.event j).level)
    (fresh : ¬ a.doneAt (j.val+1) X) :
    (incoming D X).map a.topStamp = (outgoing D X).map a.footStamp := by
  have free : ∀ k, a.event k ≠ X := by
    intro k hk
    by_cases h : j < k
    · exact (ne_of_lt (last k h)) (by rw [hk, level])
    · have hkj : k ≤ j := le_of_not_gt h
      exact fresh ⟨k, Nat.lt_succ_of_le (Fin.le_def.mp hkj), hk⟩
  have inner : 0 < X.level ∧ X.level < D.length := by
    rw [level]
    exact a.inside j
  rcases a.away X inner.1 inner.2 free with ⟨hin, hout⟩ | ⟨f, g, hin, hout, _⟩
  · simp [hin, hout]
  · have hf : f.top = X := by
      apply mem_incoming.mp
      rw [hin]
      simp
    have hg : g.foot = X := by
      apply mem_outgoing.mp
      rw [hout]
      simp
    have ha : ¬ a.hit f.top := by
      rw [hf]
      rintro ⟨k, hk⟩
      exact free k hk
    have he := a.transit (hf.trans hg.symm) ha
    rw [hin, hout]
    simp [he]

/-- After the final change of a group the sheet is the entire next layer. -/
theorem Strands.Book.sheet_depart (a : Strands.Book σ n) (j : Fin n)
    (last : ∀ k, j < k → (a.event k).level < (a.event j).level) :
    a.after j = a.departing (a.event j).level := by
  let _ := Fintype.ofFinite (AssignedStrips.Segment D)
  let I : Finset Point :=
    Finset.univ.image (AssignedStrips.Segment.top (D := D)) ∪
      Finset.univ.image (AssignedStrips.Segment.foot (D := D))
  have tops (f : AssignedStrips.Segment D) : f.top ∈ I := by
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩))
  have feet (f : AssignedStrips.Segment D) : f.foot ∈ I := by
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩))
  have ht := depart_fibers (segments D) (fun f => f.top) a.topStamp
    (fun X => X.level = (a.event j).level ∧ ¬ a.doneAt (j.val+1) X) I tops
  have hf := depart_fibers (segments D) (fun f => f.foot) a.footStamp
    (fun X => X.level = (a.event j).level ∧ a.doneAt (j.val+1) X) I feet
  have hd := depart_fibers (segments D) (fun f => f.foot) a.footStamp
    (fun X => X.level = (a.event j).level) I feet
  refine (congrArg₂ (fun x y : Multiset (Stamp D) => x + y) ht hf).trans ?_
  refine Eq.trans ?_ hd.symm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hl : X.level = (a.event j).level
  · by_cases done : a.doneAt (j.val+1) X
    · simp [hl, done]
    · simpa [hl, done, incoming, outgoing] using depart_free a j last X hl done
  · simp [hl]

end PeriodicEuler
end
end
