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

theorem Cycle.split_rotation {α : Type*} {l r : List α} (rot : ∃ n, l.rotate n = r) :
    ∃ a b : List α, l = a ++ b ∧ r = b ++ a := by
  obtain ⟨n, rfl⟩ := rot
  by_cases hz : l.length = 0
  · have hl : l = [] := by simpa using hz
    subst l
    exact ⟨[], [], rfl, by simp⟩
  have hperiod : l.rotate l.length = l := by
    simpa only [List.append_nil, List.nil_append] using
      List.rotate_append_length_eq l []
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ l.length
    · refine ⟨l.take n, l.drop n, (List.take_append_drop _ _).symm, ?_⟩
      simpa only [List.take_append_drop, List.length_take, Nat.min_eq_left hn] using
        List.rotate_append_length_eq (l.take n) (l.drop n)
    · have heq : l.rotate n = l.rotate (n - l.length) := by
        calc
          l.rotate n = l.rotate (l.length + (n - l.length)) := by
            rw [Nat.add_sub_of_le (by omega : l.length ≤ n)]
          _ = l.rotate (n - l.length) := by
            rw [← List.rotate_rotate, hperiod]
      rw [heq]
      exact ih (n - l.length) (by omega)

private theorem display_append (F : Scene ℕ) (f : Data) (a b : List ℕ) (k : Family) :
    display F f (a ++ b) k = display F f a k ++ display F f b k := by
  unfold display
  rw [List.filterMap_append]

theorem Cycle.display_rotate {F : Scene ℕ} {f : Data} {l r : List ℕ}
    (rot : ∃ n, l.rotate n = r) (k : Family) :
    PrefixLink.CrossingGeometry.Cyclic (display F f l k) (display F f r k) := by
  obtain ⟨a, b, hl, hr⟩ := split_rotation rot
  rw [hl, hr, display_append, display_append]
  refine ⟨((display F f a k).map Crossings.Front.rep).length, ?_⟩
  rw [List.map_append, List.map_append]
  exact List.rotate_append_length_eq _ _

end PeriodicEuler
end
end
