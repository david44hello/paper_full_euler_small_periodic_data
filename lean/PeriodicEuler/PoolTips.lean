-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Finset
/-- Passage endpoints are selected from actual hits. If none are
present set both endpoints to zero and both indices to the sentinel. -/
theorem pool_tips (n : ℕ) (time : ℕ → ℝ) (J : Finset ℕ)
    (sub : J ⊆ Finset.range n) (inj : Set.InjOn time (J : Set ℕ)) :
    ∃ l r : ℝ, ∃ tip : Bool → ℕ, l ≤ r ∧
      (∀ i ∈ J, (l < time i ∧ time i < r) ∨ ∃ side, tip side = i) ∧
      (l < r → tip false ∈ J ∧ tip true ∈ J ∧
        time (tip false) = l ∧ time (tip true) = r) ∧
      (∀ side, tip side = n ∨ tip side ∈ J) ∧
      (tip false = tip true → J = ∅) := by
  by_cases hJ : J = ∅
  · subst J
    refine ⟨0, 0, fun _ => n, ?_⟩
    simp
  have hne : J.Nonempty := Finset.ne_empty_iff_nonempty.mp hJ
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image J time hne
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image J time hne
  have hab : time a ≤ time b := hmin b hb
  rcases lt_or_eq_of_le hab with hlt | heq
  · refine ⟨time a, time b, (fun side : Bool => if side then b else a),
      hab, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases lt_or_eq_of_le (hmin i hi) with hl | hl
      · rcases lt_or_eq_of_le (hmax i hi) with hr | hr
        · exact Or.inl ⟨hl, hr⟩
        · exact Or.inr ⟨true, (inj hi hb hr).symm⟩
      · exact Or.inr ⟨false, inj ha hi hl⟩
    · intro _
      exact ⟨ha, hb, rfl, rfl⟩
    · intro side
      cases side
      · exact Or.inr ha
      · exact Or.inr hb
    · intro h
      change a = b at h
      exact (hlt.ne (congrArg time h)).elim
  · refine ⟨time a, time a, (fun side : Bool => if side then n else a),
      le_rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have eq : time a = time i :=
        le_antisymm (hmin i hi) (le_trans (hmax i hi) (le_of_eq heq.symm))
      exact Or.inr ⟨false, inj ha hi eq⟩
    · intro h
      exact (lt_irrefl (time a) h).elim
    · intro side
      cases side
      · exact Or.inr ha
      · exact Or.inl rfl
    · intro h
      change a = n at h
      have han : a < n := Finset.mem_range.mp (sub ha)
      exact (han.ne h).elim

end PeriodicEuler
end
end
