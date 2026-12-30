-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolIntervals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Backward (Cut Front)
open AssignedStrips (lo hi)

/-- Before the first hit the right cut is moving. Once on the wall the
side is unchanged along a crossing-free open segment. -/
theorem Compete.End.wall_side {F : Front} (c : ℝ) (k : ℤ) (T : ℝ) (first : Prop)
    (speed : 0 < F.v) (_pos : 0 < T)
    (clear : ∀ u ∈ Ioo 0 T, F.pos u + k ≠ c)
    {v : ℝ} (hv : v ∈ Ioc 0 T) (away : v = T → F.pos T + k ≠ c) :
    (if v = T ∧ first then lo c else hi c).passed (F.pos v + k) ↔
       (hi c).passed (F.x + k) := by
  have hne : F.pos v + k ≠ c := by
    rcases lt_or_eq_of_le hv.2 with h | h
    · exact clear v ⟨hv.1, h⟩
    · subst v
      exact away rfl
  have hx : (if v = T ∧ first then lo c else hi c).x = c := by
    split <;> rfl
  constructor
  · intro h
    have hle := Backward.Cut.le_of_passed h
    rw [hx] at hle
    have hlt : F.pos v + k < c := lt_of_le_of_ne hle hne
    have htop : F.x + k ≤ c := by
      by_contra! habove
      let u := (F.x + k - c) / F.v
      have hu : 0 < u := div_pos (sub_pos.mpr habove) speed
      have huv : u < v := by
        apply (div_lt_iff₀ speed).2
        rw [mul_comm v F.v]
        unfold Backward.Front.pos at hlt
        linarith
      apply clear u ⟨hu, huv.trans_le hv.2⟩
      have he : u * F.v = F.x + k - c := div_mul_cancel₀ _ speed.ne'
      unfold Backward.Front.pos
      rw [mul_comm F.v u, he]
      ring
    rcases lt_or_eq_of_le htop with hstrict | heq
    · exact Or.inl hstrict
    · exact Or.inr ⟨heq, True.intro⟩
  · intro h
    have htop : F.x + k ≤ c := Backward.Cut.le_of_passed h
    refine Or.inl ?_
    rw [hx]
    unfold Backward.Front.pos
    linarith [mul_pos speed hv.1]

end PeriodicEuler
end
end
