-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripMoves

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler

open AssignedStrips

set_option autoImplicit false

variable {D : Run}

/-- A posting takes place at the top of its first incoming segment. -/
def AssignedStrips.Item.point : Item D → Point
  | .contact f _ | .opposite f _ | .same f _ _ => f.top

namespace StripMoves

variable {σ : Segment D → ℝ} {L : List (Item D)}
  {R : Point → List (Row D)} {P : List Point}

/-- Incidences at a break. The exterior traces belong to `initial` and
`final` and do not enter the rows. -/
def interiorFiber (g : Segment D → Point) (X : Point) : Multiset (Segment D) :=
  if 0 < X.level ∧ X.level < D.length then (segments D).filter fun f => g f = X else 0

/-- Local data at one point, including the order of births and arrivals. -/
structure PointRows (σ : Segment D → ℝ) (L : List (Item D)) (X : Point)
    (r : List (Row D)) : Prop where
  valid : ∀ a ∈ r, a.point = X ∧ a.allowed σ
  ordered : r.Pairwise Row.earlier
  incoming : inputs r = interiorFiber Segment.top X
  outgoing : outputs r = interiorFiber Segment.foot X
  posted : items r = L.filter fun a => decide (a.point = X)

/-- Complete the list of posted points by all remaining segment endpoints.
Stable sorting keeps the original order of simultaneous postings. -/
def meshPoints (L : List (Item D)) : List Point :=
  let posted := L.map Item.point
  let s := (segments D).toFinset
  let extra := (s.image Segment.top ∪ s.image Segment.foot) \ posted.toFinset
  (posted ++ extra.toList).mergeSort fun X Y => decide (Y.level ≤ X.level)

/-- Each endpoint occurs once, levels decrease weakly, and the original
posted points occur as a sublist in their given order. -/
theorem meshPoints_spec
    (ord : L.Pairwise fun a b => b.point.level ≤ a.point.level ∧ a.point ≠ b.point) :
    (meshPoints L).Nodup ∧
    (meshPoints L).Pairwise (fun X Y => Y.level ≤ X.level) ∧
    (L.map Item.point).Sublist (meshPoints L) ∧
    ∀ f : Segment D, f.top ∈ meshPoints L ∧ f.foot ∈ meshPoints L := by
  let le := fun X Y : Point => decide (Y.level ≤ X.level)
  have trans : ∀ X Y Z, le X Y → le Y Z → le X Z := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ h k => k.trans h
  have total : ∀ X Y, (le X Y || le Y X) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have posted : (L.map Item.point).Pairwise (fun X Y => le X Y = true) := by
    rw [List.pairwise_map]
    exact ord.imp fun h => decide_eq_true h.1
  have distinct : (L.map Item.point).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact ord.imp fun h => h.2
  unfold meshPoints
  refine ⟨List.nodup_mergeSort.mpr (List.nodup_append.mpr
    ⟨distinct, Finset.nodup_toList _, ?_⟩), ?_, ?_, ?_⟩
  · rintro X hx Y hy rfl
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)
  · exact (List.pairwise_mergeSort trans total _).imp fun h => of_decide_eq_true h
  · exact List.sublist_mergeSort trans total posted (List.sublist_append_left _ _)
  · intro f
    have hf := Multiset.mem_toFinset.mpr (mem_segments f)
    have cover (X : Point) (h : X ∈ (segments D).toFinset.image Segment.top ∪
        (segments D).toFinset.image Segment.foot) : X ∈ meshPoints L := by
      simp only [meshPoints, List.mem_mergeSort, List.mem_append, Finset.mem_toList,
        Finset.mem_sdiff, List.mem_toFinset, h, true_and]
      exact Classical.em _
    exact ⟨cover _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)),
      cover _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩

/-- Reassembling the local filters skips exactly the points with no post. -/
private theorem reassemble (hd : P.Nodup) (hs : (L.map Item.point).Sublist P) :
    (P.flatMap fun X => L.filter fun a => decide (a.point = X)) = L := by
  induction P generalizing L with
  | nil => simpa using hs
  | cons X P ih =>
    obtain ⟨hx, tail⟩ := List.nodup_cons.mp hd
    have empty {l : List (Item D)} (h : (l.map Item.point).Sublist P) :
        (l.filter fun a => decide (a.point = X)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha he
      exact hx (h.subset (List.mem_map.mpr ⟨a, ha, of_decide_eq_true he⟩))
    rw [List.flatMap_cons]
    rcases List.sublist_cons_iff.mp hs with h | ⟨t, he, ht⟩
    · rw [empty h, List.nil_append, ih tail h]
    · cases L with
      | nil => contradiction
      | cons a l =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [List.filter_cons_of_pos (by simp), empty ht, List.singleton_append]
        congr 1
        refine Eq.trans (List.flatMap_congr ?_) (ih tail ht)
        intro Y hy
        exact List.filter_cons_of_neg (fun e => hx ((of_decide_eq_true e).symm ▸ hy))

/-- A disjoint union of fibers counts every occurrence, including when
several segments have the same endpoint. -/
private theorem gather (F : Row D → Multiset (Segment D)) (g : Segment D → Point)
    (s : Multiset (Segment D)) (hd : P.Nodup)
    (part : ∀ X, ((R X).map F).sum = s.filter fun f => g f = X) :
    ((P.flatMap R).map F).sum = s.filter fun f => g f ∈ P := by
  induction P with
  | nil => simp
  | cons X P ih =>
    obtain ⟨hx, tail⟩ := List.nodup_cons.mp hd
    have disj : (s.filter fun f => g f = X ∧ g f ∈ P) = 0 :=
      Multiset.filter_eq_nil.mpr fun _ _ h => hx (h.1 ▸ h.2)
    rw [List.flatMap_cons, List.map_append, List.sum_append, part, ih tail,
      Multiset.filter_add_filter, disj, add_zero]
    exact Multiset.filter_congr fun _ _ => List.mem_cons.symm

private theorem incidence (F : Row D → Multiset (Segment D)) (g : Segment D → Point)
    (k : ℕ) (boundary : ∀ f, (0 < (g f).level ∧ (g f).level < D.length) ↔ (g f).level ≠ k)
    (hd : P.Nodup) (cover : ∀ f, g f ∈ P)
    (part : ∀ X, ((R X).map F).sum = interiorFiber g X) :
    ((segments D).filter fun f => (g f).level = k) + ((P.flatMap R).map F).sum =
      segments D := by
  let s := (segments D).filter fun f => (g f).level ≠ k
  have fiber (X : Point) : ((R X).map F).sum = s.filter fun f => g f = X := by
    rw [part, interiorFiber, Multiset.filter_comm]
    split
    · exact (Multiset.filter_eq_self.mpr fun f hf =>
        (boundary f).mp (by rwa [Multiset.of_mem_filter hf])).symm
    · symm
      apply Multiset.filter_eq_nil.mpr
      intro f hf he
      have hi := (boundary f).mpr he
      rw [Multiset.of_mem_filter hf] at hi
      contradiction
  rw [gather F g s hd fiber, Multiset.filter_eq_self.mpr (fun f _ => cover f)]
  exact Multiset.filter_add_not _ _

/-- Schedule the given lists of rows, preserving every local order and
the full list of postings, even at tied levels. -/
def Schedule.ofRows (nz : ∀ f, σ f ≠ 0)
    (ord : L.Pairwise fun a b => b.point.level ≤ a.point.level ∧ a.point ≠ b.point)
    (data : ∀ X, PointRows σ L X (R X)) : Schedule σ L where
  moves := (meshPoints L).flatMap R
  ordered := by
    obtain ⟨hd, levels, _⟩ := meshPoints_spec ord
    refine List.pairwise_flatMap.mpr ⟨fun X _ => (data X).ordered, ?_⟩
    apply (levels.and hd).imp
    intro X Y h a ha b hb
    rw [Row.earlier, ((data X).valid a ha).1, ((data Y).valid b hb).1]
    exact ⟨h.1, fun e => (h.2 e).elim⟩
  posted := by
    obtain ⟨hd, _, hs, _⟩ := meshPoints_spec ord
    rw [items, List.flatMap_assoc]
    exact (List.flatMap_congr fun X _ => (data X).posted).trans (reassemble hd hs)
  starts := by
    obtain ⟨hd, _, _, cover⟩ := meshPoints_spec ord
    apply incidence Row.outgoing Segment.foot D.length _ hd (fun f => (cover f).2)
      (fun X => (data X).outgoing)
    intro f
    change (0 < f.i.val + 1 ∧ f.i.val + 1 < D.length) ↔ f.i.val + 1 ≠ D.length
    omega
  ends := by
    obtain ⟨hd, _, _, cover⟩ := meshPoints_spec ord
    rw [add_comm]
    apply incidence Row.incoming Segment.top 0 _ hd (fun f => (cover f).1)
      (fun X => (data X).incoming)
    intro f
    change (0 < f.i.val ∧ f.i.val < D.length) ↔ f.i.val ≠ 0
    omega
  nonzero := nz
  sign := by
    intro a ha
    obtain ⟨X, _, ha⟩ := List.mem_flatMap.mp ha
    exact ((data X).valid a ha).2

/-- Pointwise existence of the rows suffices. No order of the unposted
points or global incidence counts need be supplied. -/
def Schedule.ofPointwise (nz : ∀ f, σ f ≠ 0)
    (ord : L.Pairwise fun a b => b.point.level ≤ a.point.level ∧ a.point ≠ b.point)
    (data : ∀ X, ∃ r, PointRows σ L X r) : Schedule σ L :=
  Schedule.ofRows (R := fun X => (data X).choose) nz ord fun X => (data X).choose_spec

/-- With interior postings, it suffices to give rows at interior levels.
At either exterior trace we take the empty list. -/
def Schedule.ofInterior (nz : ∀ f, σ f ≠ 0)
    (ord : L.Pairwise fun a b => b.point.level ≤ a.point.level ∧ a.point ≠ b.point)
    (inside : ∀ a ∈ L, 0 < a.point.level ∧ a.point.level < D.length)
    (data : ∀ X : Point, 0 < X.level → X.level < D.length → ∃ r, PointRows σ L X r) :
    Schedule σ L := by
  apply Schedule.ofPointwise nz ord
  intro X
  by_cases h : 0 < X.level ∧ X.level < D.length
  · exact data X h.1 h.2
  · refine ⟨[], by simp, List.Pairwise.nil, by simp [inputs, interiorFiber, h],
      by simp [outputs, interiorFiber, h], ?_⟩
    symm
    apply List.filter_eq_nil_iff.mpr
    intro a ha he
    exact h (of_decide_eq_true he ▸ inside a ha)

end StripMoves
end PeriodicEuler
end
end
