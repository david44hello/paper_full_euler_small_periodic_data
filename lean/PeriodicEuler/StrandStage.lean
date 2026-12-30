-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandLife
public import PeriodicEuler.StrandBalance

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Point Run)
open Cycle.SlabMoves
open StripMoves (segments mem_segments)
set_option autoImplicit false

namespace Strands.Book
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ}
    (a : Book σ n) {f g : AssignedStrips.Segment D} {P Q : Point → Prop} {i : ℕ}

private theorem transmits (X : Point) (pos : 0 < X.level) (lt : X.level < D.length)
    (away : ∀ i, a.event i ≠ X) :
    (incoming D X).map a.name = (outgoing D X).map a.name := by
  rcases a.away X pos lt away with ⟨left,right⟩ | ⟨f,g,left,right,_⟩
  · rw [left,right]
  have top : f.top = X := mem_incoming.mp (by rw [left]; simp)
  have foot : g.foot = X := mem_outgoing.mp (by rw [right]; simp)
  have next : StrandNext a.hit f g := ⟨top.trans foot.symm,by
    rw [top]; exact not_exists.mpr away⟩
  rw [left,right,Multiset.map_singleton,Multiset.map_singleton,
    a.name_iff.mpr (Or.inl (.single next))]

private theorem inner {k : ℕ} (p : a.Cut i P) (q : a.Cut k Q) {X : Point}
    (diff : ¬ (P X ↔ Q X)) : 0 < X.level ∧ X.level < D.length := by
  by_cases zero : X.level = 0
  · exact (diff (iff_of_false (p.1 X zero) (q.1 X zero))).elim
  have high {k} {F} (r : a.Cut k F) (ge : D.length ≤ X.level) : F X := by
    rcases ge.eq_or_lt with eq|lt
    · exact r.2.1 _ eq.symm
    exact r.2.2.1 { X with level := D.length } X lt (r.2.1 _ rfl)
  exact ⟨Nat.pos_of_ne_zero zero,lt_of_not_ge fun h => diff (iff_of_true (high p h) (high q h))⟩

theorem move (j : Fin n) (p : a.Cut j.val P) (q : a.Cut (j.val+1) Q) :
    (throughCut D Q).map a.name + (incoming D (a.event j)).map a.name =
      (throughCut D P).map a.name + (outgoing D (a.event j)).map a.name := by
  refine throughCut_balance a.name P Q (a.event j) p.mono q.mono
    (fun h => (lt_irrefl _ ((p.2.2.2 j).mp h))) ((q.2.2.2 j).mpr (Nat.lt_succ_self _)) ?_
  intro X ne diff
  obtain ⟨pos,lt⟩ := a.inner p q diff
  apply a.transmits X pos lt
  rintro k rfl
  have neq := mt (congrArg a.event) ne
  exact diff (by rw [p.2.2.2,q.2.2.2]; omega)

theorem stable (p : a.Cut i P) (q : a.Cut i Q) :
    (throughCut D P).map a.name = (throughCut D Q).map a.name := by
  have tr {X : Point} (diff : ¬ (P X ↔ Q X)) :
      (incoming D X).map a.name = (outgoing D X).map a.name := by
    obtain ⟨pos,lt⟩ := a.inner p q diff
    apply a.transmits X pos lt
    rintro j rfl
    exact diff ((p.2.2.2 j).trans (q.2.2.2 j).symm)
  by_cases same : P = Q
  · rw [same]
  obtain ⟨X,diff⟩ : ∃ X, ¬ (P X ↔ Q X) := by
    by_contra! h
    exact same (funext fun X => propext (h X))
  by_cases hp : P X
  · have hq : ¬ Q X := fun y => diff (iff_of_true hp y)
    have eq := throughCut_balance a.name Q P X q.mono p.mono hq hp
      (fun _ _ d => tr (mt Iff.symm d))
    rw [tr diff] at eq
    exact add_right_cancel eq
  have hq : Q X := Classical.byContradiction fun y => diff (iff_of_false hp y)
  have eq := throughCut_balance a.name P Q X p.mono q.mono hp hq (fun _ _ d => tr d)
  rw [tr diff] at eq
  exact (add_right_cancel eq).symm

theorem nodup (p : a.Cut i P) : ((throughCut D P).map a.name).Nodup := by
  apply Multiset.Nodup.map_on
  · exact fun _ hf _ hg => p.unique (Multiset.mem_filter.mp hf).2 (Multiset.mem_filter.mp hg).2
  let _ := Fintype.ofFinite (AssignedStrips.Segment D)
  exact Multiset.Nodup.filter _ Finset.univ.nodup

def live (i : ℕ) : Finset ℕ :=
  ⟨_,a.nodup (a.cut_spec i)⟩

theorem live_eq (p : a.Cut i P) : (a.live i).val = (throughCut D P).map a.name :=
  a.stable (a.cut_spec i) p

private theorem differences (A B : Finset ℕ) (X Y : Multiset ℕ)
    (bal : B.val + X = A.val + Y) (dis : ∀ x ∈ X, x ∉ Y) :
    (A \ B).val = X ∧ (B \ A).val = Y := by
  have counts (x : ℕ) : (A \ B).val.count x = X.count x ∧ (B \ A).val.count x = Y.count x := by
    have eq := congrArg (Multiset.count x) bal
    have sep : X.count x = 0 ∨ Y.count x = 0 := by
      by_cases hx : x ∈ X
      · exact Or.inr (Multiset.count_eq_zero.mpr (dis _ hx))
      exact Or.inl (Multiset.count_eq_zero.mpr hx)
    rw [Multiset.count_add,Multiset.count_add] at eq
    by_cases l : x ∈ A <;> by_cases r : x ∈ B <;>
      simp [l,r] at eq ⊢ <;> omega
  exact ⟨Multiset.ext.mpr fun x => (counts x).1, Multiset.ext.mpr fun x => (counts x).2⟩

/-- At the instant of a simultaneous group, intermediate stages distinguish
the sites. A name retiring at the current site cannot also be its new name. -/
theorem change (j : Fin n) :
    (a.live j \ a.live (j.val+1)).val = (incoming D (a.event j)).map a.name ∧
    (a.live (j.val+1) \ a.live j).val = (outgoing D (a.event j)).map a.name := by
  refine differences _ _ _ _ (a.move j (a.cut_spec j.val) (a.cut_spec (j.val+1))) ?_
  intro k hk h
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hk
  obtain ⟨g,hg,eq⟩ := Multiset.mem_map.mp h
  have top := mem_incoming.mp hf
  have foot := mem_outgoing.mp hg
  have lower : f.i.val = g.i.val + 1 := congrArg Point.level (top.trans foot.symm)
  have ne : f ≠ g := by intro same; rw [same] at lower; omega
  rcases a.name_iff.mp eq.symm with path|path
  · exact ((a.path_bounds path).resolve_left ne).1 ⟨j,top.symm⟩
  have : f.i.val+1 ≤ g.i.val := ((a.path_bounds path).resolve_left ne.symm).2.2
  omega

theorem initial : (a.live 0).val = (StripMoves.initial D).map a.name := by
  let Q := fun X : Point => D.length ≤ X.level
  have c : a.Cut 0 Q := by
    refine ⟨fun X h l => a.length.not_ge (h ▸ l),fun _ h => h.ge,
      fun _ _ lt le => le.trans lt.le,fun j => iff_of_false (a.inside j).2.not_ge (Nat.not_lt_zero _)⟩
  rw [a.live_eq c]
  have eq : (fun f : AssignedStrips.Segment D => Q f.foot ∧ ¬ Q f.top) =
      (fun f => f.foot.level = D.length) := by
    funext f
    exact propext ⟨fun h => le_antisymm f.i.isLt h.1,fun h => ⟨h.ge,f.i.isLt.not_ge⟩⟩
  simp only [throughCut,StripMoves.initial,eq]

theorem final : (a.live n).val = (StripMoves.final D).map a.name := by
  let P := fun X : Point => 0 < X.level
  have c : a.Cut n P := ⟨fun _ h => h.not_gt,fun _ h => a.length.trans_eq h.symm,
    fun _ _ lt pos => pos.trans lt,fun j => iff_of_true (a.inside j).1 j.isLt⟩
  rw [a.live_eq c]
  have eq : (fun f : AssignedStrips.Segment D => P f.foot ∧ ¬ P f.top) =
      (fun f => f.top.level = 0) := by
    funext f
    exact propext ⟨fun h => Nat.eq_zero_of_not_pos h.2,fun h => ⟨Nat.succ_pos _,h.not_gt⟩⟩
  simp only [throughCut,StripMoves.final,eq]

end Strands.Book

end PeriodicEuler
end
end
