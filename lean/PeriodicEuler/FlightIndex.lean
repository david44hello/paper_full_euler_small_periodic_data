-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageCap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PrefixLink.CrossingGeometry
theorem PassageCap.flight_at {d : Diagram} {n : ℕ} {s t : ℝ}
    (layout : d.Layout n) (ht : t ∈ Ioo s (s+1)) (avoid : t ∉ PassageCap.events d n s) :
    ∃ i ≤ n, ∃ u ∈ Ioo 0 (PassageCap.span d n i), t = s + d.time i + u := by
  let S := (Finset.range (n+1)).filter fun i => s + d.time i < t
  have hmem (j : ℕ) : j ∈ S ↔ j ≤ n ∧ s + d.time j < t := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hS : S.Nonempty := by
    refine ⟨0, (hmem 0).mpr ⟨Nat.zero_le n, ?_⟩⟩
    rw [layout.zero, add_zero]
    exact ht.1
  let i := S.max' hS
  obtain ⟨hin, hstart⟩ := (hmem i).mp (Finset.max'_mem S hS)
  refine ⟨i, hin, t - (s + d.time i), ⟨sub_pos.mpr hstart, ?_⟩, by ring⟩
  rcases hin.eq_or_lt with he | hi
  · rw [PassageCap.span, ite_eq_left he]
    linarith only [ht.2]
  · have hle : t ≤ s + d.time (i+1) := by
      apply le_of_not_gt
      intro hnext
      have hm : i+1 ∈ S := (hmem (i+1)).mpr ⟨Nat.succ_le_of_lt hi, hnext⟩
      have hmax : i+1 ≤ i := Finset.le_max' S (i+1) hm
      exact (Nat.lt_succ_self i).not_ge hmax
    have hne : t ≠ s + d.time (i+1) := by
      intro he
      apply avoid
      unfold PassageCap.events
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
    have hlt := lt_of_le_of_ne hle hne
    rw [PassageCap.span, ite_eq_right hi.ne, Diagram.dt]
    linarith only [hlt]

end PeriodicEuler
end
end
