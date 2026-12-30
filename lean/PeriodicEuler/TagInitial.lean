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

private theorem initial_block {α : Type} (read : α → ℝ)
    (fam : ℕ → Family) (g k : Family) (l : List α) (n : ℕ)
    (h : ∀ i, n ≤ i → i < n + l.length → fam i = g) :
    ((((l.zipIdx n).map (fun z => (z.2, read z.1))).filter
      (fun z => decide (fam z.1 = k))).map Prod.snd) =
      if g = k then l.map read else [] := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    have head : fam n = g := h n le_rfl (by simp)
    have tail := ih (n + 1) (by
      intro i lo hi
      apply h i (by omega)
      simp only [List.length_cons]
      omega)
    by_cases hg : g = k
    · simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, head,
        decide_eq_true_eq, ite_eq_left hg, tail]
    · simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, head,
        decide_eq_true_eq, ite_eq_right hg, tail]

private theorem initial_parts {α : Type} (s : Family → List α) (read : α → ℝ) :
    ∃ fam : ℕ → Family, ∀ k,
      Roster.values ((↑(((((s .fast ++ s .slow) ++ s .contact).zipIdx 0).map
        (fun z => (z.2, read z.1)))) : Roster).filter (fun z => fam z.1 = k)) =
      (↑((s k).map read) : Multiset ℝ) := by
  let fam : ℕ → Family := fun i =>
    if i < (s .fast).length then .fast
    else if i < (s .fast).length + (s .slow).length then .slow
    else .contact
  refine ⟨fam, ?_⟩
  intro k
  have ha := initial_block read fam .fast k (s .fast) 0 (by
    intro i lo hi
    dsimp only [fam]
    rw [ite_eq_left (by omega)])
  have hb := initial_block read fam .slow k (s .slow) (s .fast).length (by
    intro i lo hi
    dsimp only [fam]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)])
  have hc := initial_block read fam .contact k (s .contact)
      ((s .fast).length + (s .slow).length) (by
    intro i lo hi
    dsimp only [fam]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  have hlist (l : List (ℕ × ℝ)) :
      Roster.values ((↑l : Roster).filter (fun z => fam z.1 = k)) =
        (↑((l.filter (fun z => decide (fam z.1 = k))).map Prod.snd) :
          Multiset ℝ) := by
    rfl
  rw [hlist]
  simp only [List.zipIdx_append, List.length_append, Nat.zero_add,
    List.map_append, List.filter_append, ha, hb, hc]
  cases k <;> simp

theorem Cycle.TagRows.initial_family (d : Diagram) :
    ∃ fam : ℕ → Family, ∀ k, Roster.values ((BornTags.History.firstRow d).filter
      (fun z => fam z.1 = k)) = roster (d.stage 0 k) := by
  exact initial_parts (d.stage 0) Front.σ

end PeriodicEuler
end
end
