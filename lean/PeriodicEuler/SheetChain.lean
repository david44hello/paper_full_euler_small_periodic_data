-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SheetRows
public import PeriodicEuler.SheetAlign
public import PeriodicEuler.SheetPacket
public import PeriodicEuler.SheetEdit

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Point Run Index Joins)
open Cycle.SlabMoves
open StripMoves (segments mem_segments)
open PrefixLink.CrossingGeometry
open StripProduct (Mark track stamp stamps Tracks)
open Strands.Book (Stamp)
set_option autoImplicit false

namespace Strands.Book
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ} {d : Diagram}
    (a : Book σ n)

variable {a} {i : Fin n} {t : Tracks D}

def Located (a : Book σ n) (d : Diagram) :=
  ∀ i : Fin n, Int.fract (d.site i) = (a.event i).x

def Meets (d : Diagram) (σ : AssignedStrips.Segment D → ℝ) (t : Tracks D) (i : ℕ) :=
  StripProduct.Aligned σ (d.dt i)
    (StripProduct.others σ (d.dt i) (d.site i) (t i))
    (StripProduct.others σ 0 (d.site i) (t (i+1)))

theorem connect (site : a.Located d) (i : Fin n) {l r : List (Mark D)}
    (left : a.Row d i l) (right : a.Row d (i.val+1) r) :
    ∃ u, a.Row d (i.val+1) u ∧ StripProduct.Aligned σ (d.dt i)
      (StripProduct.others σ (d.dt i) (d.site i) l)
      (StripProduct.others σ 0 (d.site i) u) := by
  obtain ⟨u,p,h⟩ := StripProduct.align_next σ (d.dt i) (d.site i) l r (by
    rw [left.finish i rfl,right.start i rfl,site i]
    exact (a.sheet_edit i).2.2)
  exact ⟨u,right.perm p,h⟩

theorem chain (site : a.Located d) (rows : ∀ i ≤ n, ∃ l, a.Row d i l) :
    ∃ t : Tracks D, (∀ i ≤ n, a.Row d i (t i)) ∧ ∀ i < n, Meets d σ t i := by
  have build (k : ℕ) (hk : k ≤ n) :
      ∃ t : Tracks D, (∀ i ≤ k, a.Row d i (t i)) ∧ ∀ i < k, Meets d σ t i := by
    induction k with
    | zero =>
      obtain ⟨l,r⟩ := rows 0 (Nat.zero_le _)
      exact ⟨fun _ => l,fun i hi => Nat.eq_zero_of_le_zero hi ▸ r,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨v,old,rel⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨r,hr⟩ := rows (k+1) hk
      obtain ⟨u,hu,agree⟩ := connect site ⟨k,hk⟩ (old k le_rfl) hr
      let z := Function.update v (k+1) u
      have prev (j : ℕ) (hj : j ≤ k) : z j = v j :=
        Function.update_of_ne (by omega : j ≠ k+1) _ _
      have now : z (k+1) = u := Function.update_self _ _ _
      refine ⟨z,?_,?_⟩
      · intro i hi
        rcases hi.eq_or_lt with rfl|lt
        · rw [now]; exact hu
        rw [prev _ (Nat.le_of_lt_succ lt)]
        exact old _ (Nat.le_of_lt_succ lt)
      intro i hi
      rw [Meets,prev _ (Nat.le_of_lt_succ hi)]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · rw [now]
        exact agree
      rw [prev _ lt]
      exact rel _ lt
  exact build n le_rfl

theorem packets (site : a.Located d) (rows : ∀ i ≤ n, a.Row d i (t i))
    (h : Joins D) (P : Index D) (i : Fin n) :
    let r := StripProduct.restrict d t h σ P
    r.input i .fast = (StripMoves.restrict h P (incoming D (a.event i))).map σ ∧
    r.output i .fast = (StripMoves.restrict h P (outgoing D (a.event i))).map σ := by
  have edit := a.sheet_edit i
  constructor
  · have stamped := StripProduct.sheet_packet σ a h P (d.dt i) (d.site i) (t i)
      (incoming D (a.event i)) (fun f => f.top.x) (by
        rw [(rows i i.isLt.le).finish i rfl,site i]; exact edit.1)
    change (↑(localSigns (d.site i) (List.map (Crossings.snapshot (d.dt i))
      (((t i).filter (StripProduct.keep h P)).map (track σ)))) : Multiset ℝ) = _
    rw [List.map_map]
    exact stamped
  exact StripProduct.sheet_packet σ a h P 0 (d.site i) (t (i.val+1))
    (outgoing D (a.event i)) (fun f => f.foot.x) (by
      rw [(rows _ i.isLt).start i rfl,site i]; exact edit.2.1)

theorem present (rows : ∀ i ≤ n, a.Row d i (t i)) (i : Fin n)
    (f : AssignedStrips.Segment D) (eq : f.top = a.event i) :
    ∃ g ∈ t i.val, g.1 = f ∧ Int.fract (g.2 (d.dt i)) = f.top.x := by
  have mem : a.topStamp f ∈ (a.before i).filter (fun p => p.2 = (a.event i).x) := by
    rw [(a.sheet_edit i).1]
    exact Multiset.mem_map_of_mem _ (mem_incoming.mpr eq)
  have m := (Multiset.mem_filter.mp mem).1
  rw [← (rows i i.isLt.le).finish i rfl] at m
  obtain ⟨g,hg,he⟩ := List.mem_map.mp (Multiset.mem_coe.mp m)
  rw [topStamp,a.last_of_hit (show a.hit f.top from ⟨i,eq.symm⟩)] at he
  exact ⟨g,hg,congrArg Prod.fst he,congrArg Prod.snd he⟩

end Strands.Book

end PeriodicEuler
end
end
