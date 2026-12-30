-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleSlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle FreeFlight PrefixLink.CrossingGeometry
open scoped Classical

theorem Cycle.slice_signs {F : Scene ℕ} {f : Data} {l : List ℕ}
    (_nd : l.Nodup) (_labels : l.toFinset = F.labels) (x : ℝ) (k : Family) :
    (↑(localSigns x (display F f l k)) : Multiset ℝ) =
    ↑(Physical.family f (l.filter fun i => decide (F.site i 0 = Int.fract x)) k) := by
  clear _nd _labels
  apply congrArg (fun s : List ℝ => (↑s : Multiset ℝ))
  simp only [Physical.family, Physical.waves, display, localSigns, Scene.site_zero]
  induction l with
  | nil => simp
  | cons i l ih =>
    have rev : (Int.fract x = Int.fract (F.x i)) ↔
        (Int.fract (F.x i) = Int.fract x) := eq_comm
    cases h : (f i).kind with
    | none =>
      by_cases hs : Int.fract (F.x i) = Int.fract x <;>
        simpa [List.filterMap_cons, List.filter_cons, h, rev, hs] using ih
    | some a =>
      by_cases ha : a.1 = k <;>
        by_cases hs : Int.fract (F.x i) = Int.fract x <;>
          simpa [List.filterMap_cons, List.filter_cons, atSite, h, ha, rev, hs] using ih

end PeriodicEuler
end
end
