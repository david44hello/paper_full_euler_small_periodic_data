-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabMoves

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open AssignedStrips (Run Point)
open scoped Classical

def StrandCut {D : Run} {n : ℕ} (E : Fin n → Point) (i : ℕ) (P : Point → Prop) : Prop :=
  (∀ X, X.level = 0 → ¬ P X) ∧
  (∀ X, X.level = D.length → P X) ∧
  (∀ X Y, X.level < Y.level → P X → P Y) ∧
  (∀ j : Fin n, P (E j) ↔ j.val < i)

/-- Distinct sites of a simultaneous group can be separated by a cut.
It may select arbitrary bystanders on that level. -/
theorem strand_cut {D : Run} {n : ℕ} (E : Fin n → Point) (len : 0 < D.length)
    (inside : ∀ i, 0 < (E i).level ∧ (E i).level < D.length)
    (order : ∀ i j, i < j → (E j).level ≤ (E i).level ∧ E i ≠ E j) (i : ℕ) :
    ∃ P : Point → Prop, StrandCut (D := D) E i P := by
  refine ⟨fun X => X.level ≠ 0 ∧
    ∀ j : Fin n, (X.level < (E j).level ∨ E j = X) → j.val < i, ?_⟩
  unfold StrandCut
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX h
    exact h.1 hX
  · intro X hX
    constructor
    · rw [hX]
      exact ne_of_gt len
    · intro j hj
      have hlt : (E j).level < X.level := by
        rw [hX]
        exact (inside j).2
      rcases hj with h | h
      · exact False.elim ((not_lt_of_ge hlt.le) h)
      · exact False.elim (hlt.ne (congrArg Point.level h))
  · intro X Y hXY hX
    refine ⟨ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hXY), ?_⟩
    intro j hj
    apply hX.2 j
    left
    rcases hj with h | h
    · exact lt_trans hXY h
    · rw [h]
      exact hXY
  · intro j
    constructor
    · intro hj
      exact hj.2 j (Or.inr rfl)
    · intro hj
      refine ⟨ne_of_gt (inside j).1, ?_⟩
      intro k hk
      by_cases h : j.val < k.val
      · obtain ⟨hle, hne⟩ := order j k h
        rcases hk with hlt | heq
        · exact False.elim ((not_lt_of_ge hle) hlt)
        · exact False.elim (hne heq.symm)
      · exact lt_of_le_of_lt (le_of_not_gt h) hj

end PeriodicEuler
end
end
