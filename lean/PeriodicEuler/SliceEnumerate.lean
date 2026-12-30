-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace EntropySlice

/-- Keep only the first occurrence of each jump in a measurable list of
candidate positions. The jump test need only be measurable along each candidate. -/
theorem Curves.exists_of_sequence (x : ℕ → ℝ → Position) (hx : ∀ n, Measurable (x n))
    (U : Flow) (jump : ℝ → Position → Prop) (hj : ∀ n, MeasurableSet {t | jump t (x n t)})
    {T : ℝ} (complete : ∀ t ∈ Icc 0 T, ∀ p : Position,
      (¬ ContinuousAt (U t) p) ↔ jump t p ∧ ∃ n, x n t = p) :
    ∃ C : Curves, (∀ t ∈ Icc 0 T, C.Covers U t) ∧
      ∀ t n, (t, n) ∈ C.active → t ∈ Icc 0 T := by
  classical
  let active : Set (ℝ × ℕ) := {z | z.1 ∈ Icc 0 T ∧ jump z.1 (x z.2 z.1) ∧
    ∀ m < z.2, x m z.1 ≠ x z.2 z.1}
  have ha : MeasurableSet active := by
    apply measurable_mem.mp
    apply measurable_from_prod_countable_left
    intro n
    have first : Measurable fun t => ∀ m < n, x m t ≠ x n t :=
      Measurable.forall fun m => measurable_const.imp ((hx m).eq (hx n)).not
    exact measurableSet_Icc.mem.and ((measurableSet_setOfPred.mp (hj n)).and first)
  refine ⟨⟨active, fun z => x z.2 z.1, ha, measurable_from_prod_countable_left hx⟩,
    ?_, fun _ _ h => h.1⟩
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact (complete t ht (x n t)).mpr ⟨hn.2.1, n, rfl⟩
  · intro m hm n hn he
    rcases lt_trichotomy m n with h | h | h
    · exact (hn.2.2 m h he).elim
    · exact h
    · exact (hm.2.2 n h he.symm).elim
  · intro p hp
    obtain ⟨hjmp, hex⟩ := (complete t ht p).mp hp
    have he := Nat.find_spec hex
    refine ⟨Nat.find hex, ⟨ht, he.symm ▸ hjmp, ?_⟩, he⟩
    intro m hm hm'
    exact Nat.find_min hex hm (hm'.trans he)

end EntropySlice
end PeriodicEuler
end
end
