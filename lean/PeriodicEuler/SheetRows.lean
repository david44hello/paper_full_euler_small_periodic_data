-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandSheet
public import PeriodicEuler.TerminalSupply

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

/-- In an instantaneous stage all marked positions are read just
once. Any representative constant in the unused time variable works. -/
def still (r : Multiset (Stamp D)) : List (Mark D) :=
  r.toList.map fun x => (x.1,fun _ => x.2)

theorem still_stamps (r : Multiset (Stamp D))
    (unit : ∀ x ∈ r, x.2 ∈ Ico (0:ℝ) 1) (t : ℝ) :
    stamps t (still r) = r := by
  rw [stamps,still,List.map_map]
  conv => rhs; rw [← Multiset.coe_toList r]
  apply congrArg (fun l : List (Stamp D) => (l : Multiset (Stamp D)))
  conv => rhs; rw [← List.map_id r.toList]
  refine List.map_congr_left ?_
  intro x hx
  exact Prod.ext rfl (Int.fract_eq_self.mpr (unit x (Multiset.mem_toList.mp hx)))

theorem sheet_unit (l i : ℕ) : ∀ x ∈ a.sheet l i, x.2 ∈ Ico (0:ℝ) 1 := by
  intro x hx
  rcases Multiset.mem_add.mp hx with h|h
  · obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp h
    exact f.top.unit
  obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp h
  exact f.foot.unit

/-- Only endpoint multisets matter before aligning the path order.
All positive durations use the entire actual path list. -/
structure Row (a : Book σ n) (d : Diagram) (k : ℕ) (l : List (Mark D)) : Prop where
  paths : k < n → 0 < d.dt k → (l.map (track σ)).Perm (d.paths k .fast)
  initial : k = 0 → stamps 0 l = a.departing D.length
  start : ∀ j : Fin n, j.val+1 = k → stamps 0 l = a.after j
  finish : ∀ j : Fin n, j.val = k → stamps (d.dt k) l = a.before j

variable {a} {k : ℕ} {l r : List (Mark D)}

theorem Row.perm (row : a.Row d k l) (e : r.Perm l) : a.Row d k r := by
  have eq (t : ℝ) : stamps t r = stamps t l := Multiset.coe_eq_coe.mpr (e.map _)
  exact ⟨fun hk pos => (e.map _).trans (row.paths hk pos),
    fun zero => (eq 0).trans (row.initial zero),
    fun _ h => (eq 0).trans (row.start _ h),
    fun _ h => (eq _).trans (row.finish _ h)⟩

theorem Row.first (row : a.Row d 0 l) (h : Joins D) (P : Index D) :
    roster ((l.filter (StripProduct.keep h P)).map (StripProduct.frame σ 0)) =
      StripMoves.firstTrace h σ P := by
  let g (s : Multiset (Stamp D)) :=
    (s.filter (fun m => AssignedStrips.owner h m.1 = P)).map (fun m => σ m.1)
  have read : g (stamps 0 l) = g (a.departing D.length) := congrArg g (row.initial rfl)
  simp only [g,stamps,Multiset.filter_map,Multiset.map_map,Multiset.filter_coe,
    Multiset.map_coe,List.filter_map,List.map_map,Function.comp_def,stamp,departing,footStamp,owner_last,strength_last] at read
  simp only [roster,List.map_map,Function.comp_def,StripProduct.frame,Crossings.snapshot,
    track,StripMoves.firstTrace,StripMoves.restrict,StripMoves.initial]
  exact read

end Strands.Book

end PeriodicEuler
end
end
