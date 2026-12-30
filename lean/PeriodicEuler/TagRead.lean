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

theorem Cycle.TagRows.read_project {F : Scene ℕ} {l : List ℕ} {f : Data}
    {id : ℕ → ℕ} {fam : ℕ → Family} (h : Located f l id fam) (k : Family) :
    project (showRow F f l id) fam k = (display F f l k).map Crossings.Front.rep := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ht : Located f l id fam := by
      intro j hj a ha
      exact h j (List.mem_cons.mpr (Or.inr hj)) a ha
    cases hi : (f i).kind with
    | none =>
      simpa [Cycle.TagRows.project, showRow, display, List.filterMap_cons, hi]
        using ih ht
    | some a =>
      have hf : fam (id i) = a.1 := h i (by simp) a hi
      by_cases hk : a.1 = k
      · simpa [Cycle.TagRows.project, showRow, display, List.filterMap_cons,
          List.filter_cons, hi, hf, hk, Crossings.Front.rep] using ih ht
      · simpa [Cycle.TagRows.project, showRow, display, List.filterMap_cons,
          List.filter_cons, hi, hf, hk] using ih ht

end PeriodicEuler
end
end
