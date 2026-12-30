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

private theorem sheet_move_front {α : Type*} (a : α) (s t : List α) :
    List.Perm (a :: (s ++ t)) (s ++ a :: t) := by
  induction s with
  | nil => exact List.Perm.refl _
  | cons b s ih =>
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons b ih)

private theorem sheet_match_map {α β : Type*} (f g : α → β)
    (R : α → α → Prop) (step : ∀ a b, f a = g b → R a b)
    (l r : List α) (h : List.Perm (l.map f) (r.map g)) :
    ∃ u, List.Perm u r ∧ List.Forall₂ R l u := by
  induction l generalizing r with
  | nil =>
    have hr : r = [] := by
      simpa using h.length_eq.symm
    subst r
    exact ⟨[], List.Perm.refl _, .nil⟩
  | cons a l ih =>
    rw [List.map_cons] at h
    have hm : f a ∈ r.map g := h.mem_iff.mp (by simp)
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    obtain ⟨s, t, hr⟩ := List.append_of_mem hb
    subst r
    have hp := sheet_move_front b s t
    have h' := h.trans (hp.map g).symm
    rw [List.map_cons, he] at h'
    obtain ⟨v, hv, hw⟩ := ih (s ++ t) (List.Perm.cons_inv h')
    exact ⟨b :: v, (List.Perm.cons b hv).trans hp,
      .cons (step a b he.symm) hw⟩

private theorem sheet_filter_rest {α : Type*} (p : α → Bool) (r : List α) :
    ∃ t, List.Perm (r.filter p ++ t) r ∧ t.filter p = [] := by
  induction r with
  | nil => exact ⟨[], List.Perm.refl _, rfl⟩
  | cons a r ih =>
    obtain ⟨t, hp, ht⟩ := ih
    cases ha : p a with
    | false =>
      refine ⟨a :: t, ?_, by simp [ha, ht]⟩
      simpa [ha] using
        (sheet_move_front a (r.filter p) t).symm.trans (List.Perm.cons a hp)
    | true =>
      refine ⟨t, ?_, ht⟩
      simpa [ha] using List.Perm.cons a hp

private theorem sheet_restore_filter {α : Type*} (p : α → Bool)
    (r v : List α) (hv : List.Perm v (r.filter p)) :
    ∃ u, List.Perm u r ∧ u.filter p = v := by
  obtain ⟨t, hp, ht⟩ := sheet_filter_rest p r
  refine ⟨v ++ t, (hv.append (List.Perm.refl t)).trans hp, ?_⟩
  rw [List.filter_append, ht, List.append_nil]
  apply List.filter_eq_self.mpr
  intro a ha
  exact (List.mem_filter.mp (hv.mem_iff.mp ha)).2

private theorem sheet_filtered_stamps (σ : AssignedStrips.Segment D → ℝ)
    (t x : ℝ) (l : List (Mark D)) :
    ((stamps t l).filter fun m => m.2 ≠ Int.fract x) =
      stamps t (StripProduct.others σ t x l) := by
  let p : Stamp D → Bool := fun m => decide (m.2 ≠ Int.fract x)
  have hf : (l.map (stamp t)).filter p =
      (StripProduct.others σ t x l).map (stamp t) := by
    unfold StripProduct.others
    induction l with
    | nil => rfl
    | cons f l ih =>
      have e : p (stamp t f) = (!(atSite x (StripProduct.frame σ t f))) := by
        change decide (Int.fract (f.2 t) ≠ Int.fract x) =
          (!(decide (Int.fract (f.2 t) = Int.fract x)))
        by_cases h : Int.fract (f.2 t) = Int.fract x <;> simp [h]
      simp only [List.map_cons, List.filter_cons, e, ih]
      cases atSite x (StripProduct.frame σ t f) <;> rfl
  exact congrArg (fun s : List (Stamp D) => (s : Multiset (Stamp D))) hf

open Crossings in
private theorem sheet_continues (σ : AssignedStrips.Segment D → ℝ)
    (T : ℝ) (f g : Mark D) (h : stamp T f = stamp 0 g) :
    StripProduct.Continues σ T f g := by
  have hseg := congrArg (fun m : Stamp D => m.1) h
  have hpos := congrArg (fun m : Stamp D => m.2) h
  change f.1 = g.1 at hseg
  change Int.fract (f.2 T) = Int.fract (g.2 0) at hpos
  constructor
  · simp only [StripProduct.frame, StripProduct.track, snapshot, Front.rep, hseg, hpos]
  · rw [hseg]
    exact Relation.ReflTransGen.refl

/-- A permutation of the next path list aligns all unchanged labels.
The current path list is kept fixed. -/
theorem StripProduct.align_next (σ : AssignedStrips.Segment D → ℝ) (T x : ℝ)
    (l r : List (Mark D))
    (eq : ((stamps T l).filter fun m => m.2 ≠ Int.fract x) =
      ((stamps 0 r).filter fun m => m.2 ≠ Int.fract x)) :
    ∃ u, List.Perm u r ∧ StripProduct.Aligned σ T
      (StripProduct.others σ T x l) (StripProduct.others σ 0 x u) := by
  rw [sheet_filtered_stamps σ T x l, sheet_filtered_stamps σ 0 x r] at eq
  unfold stamps at eq
  have hp : List.Perm
      ((StripProduct.others σ T x l).map (stamp T))
      ((StripProduct.others σ 0 x r).map (stamp 0)) :=
    Multiset.coe_eq_coe.mp eq
  obtain ⟨v, hv, hw⟩ := sheet_match_map (stamp T) (stamp 0)
    (StripProduct.Continues σ T) (sheet_continues σ T)
    (StripProduct.others σ T x l) (StripProduct.others σ 0 x r) hp
  obtain ⟨u, hu, he⟩ := sheet_restore_filter
    (fun f : Mark D => !(atSite x (StripProduct.frame σ 0 f))) r v hv
  change StripProduct.others σ 0 x u = v at he
  refine ⟨u, hu, [], StripProduct.others σ T x l, rfl, ?_⟩
  rw [List.append_nil, he]
  exact hw

end PeriodicEuler
end
end
