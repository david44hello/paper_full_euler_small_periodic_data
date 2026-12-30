-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabMoves

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open AssignedStrips (Run Point)
open StripMoves (segments)
open Cycle.SlabMoves (incoming outgoing)
open scoped Classical

def throughCut (D : Run) (P : Point → Prop) :=
  (segments D).filter fun f => P f.foot ∧ ¬ P f.top

private theorem sum_endpoint_fibers {β α : Type} (s : Multiset β)
    (F : β → Point) (name : β → α) (P : Point → Prop) (I : Finset Point)
    (cover : ∀ f ∈ s, F f ∈ I) :
    (s.filter fun f => P (F f)).map name =
      ∑ X ∈ I, if P X then (s.filter fun f => F f = X).map name else 0 := by
  revert cover
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a t ih h
    have ha : F a ∈ I := h a (by simp)
    have ht : ∀ b ∈ t, F b ∈ I := fun b hb =>
      h b (Multiset.mem_cons.mpr (Or.inr hb))
    have hd :
        (if P (F a) then ({name a} : Multiset α) else 0) =
          ∑ X ∈ I, if F a = X then
            (if P X then ({name a} : Multiset α) else 0) else 0 := by
      rw [Finset.sum_eq_single_of_mem (F a) ha]
      · simp
      · intro X _ hne
        exact ite_eq_right (Ne.symm hne)
    have hs :
        ((a ::ₘ t).filter fun f => P (F f)).map name =
          (if P (F a) then ({name a} : Multiset α) else 0) +
            (t.filter fun f => P (F f)).map name := by
      by_cases hp : P (F a) <;> simp [hp, Multiset.singleton_add]
    rw [hs, ih ht, hd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro X _
    by_cases he : F a = X
    · subst X
      by_cases hp : P (F a) <;> simp [hp, Multiset.singleton_add]
    · simp [he]

private theorem split_endpoints {D : Run}
    (s : Multiset (AssignedStrips.Segment D)) (P : Point → Prop)
    (mono : ∀ f : AssignedStrips.Segment D, P f.top → P f.foot) :
    (s.filter fun f => P f.foot) =
      (s.filter fun f => P f.top) +
        (s.filter fun f => P f.foot ∧ ¬ P f.top) := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro f t ih
    by_cases ht : P f.top
    · have hf := mono f ht
      simp [ht, hf, ih]
    · by_cases hf : P f.foot
      · simp [ht, hf, ih]
      · simp [ht, hf, ih]

private theorem sum_cut_fibers {D : Run} {α : Type}
    (name : AssignedStrips.Segment D → α) (P : Point → Prop)
    (mono : ∀ f : AssignedStrips.Segment D, P f.top → P f.foot)
    (I : Finset Point)
    (tops : ∀ f : AssignedStrips.Segment D, f.top ∈ I)
    (feet : ∀ f : AssignedStrips.Segment D, f.foot ∈ I) :
    (∑ X ∈ I, if P X then (outgoing D X).map name else 0) =
      (∑ X ∈ I, if P X then (incoming D X).map name else 0) +
        (throughCut D P).map name := by
  unfold outgoing incoming throughCut
  rw [← sum_endpoint_fibers (segments D) (fun f => f.foot) name P I
        (fun f _ => feet f),
      ← sum_endpoint_fibers (segments D) (fun f => f.top) name P I
        (fun f _ => tops f),
      split_endpoints (segments D) P mono, Multiset.map_add]

private theorem background_balance {α : Type} (A B : Point → Multiset α)
    (P Q : Point → Prop) (Y : Point) (I : Finset Point) (hY : Y ∈ I)
    (before : ¬ P Y) (after : Q Y)
    (eq : ∀ X, X ≠ Y → ¬(P X ↔ Q X) → A X = B X) :
    (∑ X ∈ I, if Q X then B X else 0) +
        (∑ X ∈ I, if P X then A X else 0) + A Y =
      (∑ X ∈ I, if P X then B X else 0) +
        (∑ X ∈ I, if Q X then A X else 0) + B Y := by
  let L (X : Point) := (if Q X then B X else 0) + (if P X then A X else 0)
  let R (X : Point) := (if P X then B X else 0) + (if Q X then A X else 0)
  have hbg : (∑ X ∈ I.erase Y, L X) = ∑ X ∈ I.erase Y, R X := by
    refine Finset.sum_congr rfl ?_
    intro X hX
    have hne : X ≠ Y := (Finset.mem_erase.mp hX).1
    by_cases h : P X ↔ Q X
    · simp only [L, R, h]
    · have he := eq X hne h
      simp only [L, R, he]
      exact add_comm _ _
  have hL : L Y = B Y := by simp [L, before, after]
  have hR : R Y = A Y := by simp [R, before, after]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  change (∑ X ∈ I, L X) + A Y = (∑ X ∈ I, R X) + B Y
  rw [← Finset.add_sum_erase I L hY, ← Finset.add_sum_erase I R hY,
      hbg, hL, hR]
  ac_rfl

/-- Across the two cuts the equal background fibers cancel, leaving
the sole site of a physical splice. The site may also be empty. -/
theorem throughCut_balance {D : Run} {α : Type} (name : AssignedStrips.Segment D → α)
    (P Q : Point → Prop) (Y : Point)
    (p : ∀ f : AssignedStrips.Segment D, P f.top → P f.foot)
    (q : ∀ f : AssignedStrips.Segment D, Q f.top → Q f.foot)
    (before : ¬ P Y) (after : Q Y)
    (eq : ∀ X, X ≠ Y → ¬(P X ↔ Q X) →
      (incoming D X).map name = (outgoing D X).map name) :
    (throughCut D Q).map name + (incoming D Y).map name =
      (throughCut D P).map name + (outgoing D Y).map name := by
  let S := (segments D).toFinset
  let I : Finset Point :=
    insert Y (S.image (fun f => f.top) ∪ S.image (fun f => f.foot))
  have hY : Y ∈ I := Finset.mem_insert_self _ _
  have hS : ∀ f : AssignedStrips.Segment D, f ∈ S := fun f =>
    Multiset.mem_toFinset.mpr (StripMoves.mem_segments f)
  have tops : ∀ f : AssignedStrips.Segment D, f.top ∈ I := by
    intro f
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨f, hS f, rfl⟩))))
  have feet : ∀ f : AssignedStrips.Segment D, f.foot ∈ I := by
    intro f
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨f, hS f, rfl⟩))))
  have h := background_balance
    (fun X => (incoming D X).map name)
    (fun X => (outgoing D X).map name)
    P Q Y I hY before after eq
  rw [sum_cut_fibers name Q q I tops feet,
      sum_cut_fibers name P p I tops feet] at h
  let T (R : Point → Prop) :=
    ∑ X ∈ I, if R X then (incoming D X).map name else 0
  let C (R : Point → Prop) := (throughCut D R).map name
  have hcancel :
      (T Q + T P) + (C Q + (incoming D Y).map name) =
        (T Q + T P) + (C P + (outgoing D Y).map name) := by
    calc
      _ = T Q + C Q + T P + (incoming D Y).map name := by ac_rfl
      _ = T P + C P + T Q + (outgoing D Y).map name := h
      _ = _ := by ac_rfl
  exact add_left_cancel hcancel

end PeriodicEuler
end
end
