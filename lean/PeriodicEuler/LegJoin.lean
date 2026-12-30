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

private theorem leg_bounds {l : List Leg} (h : ∀ a ∈ l, 0 ≤ a.length) :
    0 ≤ Leg.duration l ∧ Leg.displacement l 0 = 0 := by
  induction l with
  | nil =>
      simp [Leg.duration, Leg.displacement]
  | cons a l ih =>
      have ha : 0 ≤ a.length := h a (by simp)
      have hl : ∀ b ∈ l, 0 ≤ b.length :=
        fun b hb => h b (List.mem_cons.mpr (Or.inr hb))
      obtain ⟨hd, hz⟩ := ih hl
      constructor
      · simpa only [Leg.duration, List.map_cons, List.sum_cons] using
          add_nonneg ha hd
      · rw [Leg.displacement, min_eq_left ha, max_eq_left (sub_nonpos.mpr ha),
          hz, mul_zero, zero_add]

private theorem leg_remaining_time (t a b : ℝ) (hb : 0 ≤ b) :
    max 0 (max 0 (t - a) - b) = max 0 (t - (a + b)) := by
  rw [← sub_sub]
  rcases le_total 0 (t - a) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr hb),
      max_eq_left (sub_nonpos.mpr (h.trans hb))]

theorem Cycle.Leg.join {l r : List Leg} (h : ∀ a ∈ l ++ r, 0 ≤ a.length) (t : ℝ) (ht : 0 ≤ t) :
    Leg.duration (l ++ r) = Leg.duration l + Leg.duration r ∧
    Leg.displacement (l ++ r) t =
      Leg.displacement l t + Leg.displacement r (max 0 (t - Leg.duration l)) ∧
    Leg.displacement (l ++ r) 0 = 0 := by
  refine ⟨by simp only [Leg.duration, List.map_append, List.sum_append],
    ?_, (leg_bounds h).2⟩
  revert h t ht
  induction l with
  | nil =>
      intro h t ht
      simp [Leg.duration, Leg.displacement, max_eq_right ht]
  | cons a l ih =>
      intro h t ht
      have h' : ∀ b ∈ l ++ r, 0 ≤ b.length := by
        intro b hb
        apply h
        rw [List.cons_append]
        exact List.mem_cons.mpr (Or.inr hb)
      have hl : ∀ b ∈ l, 0 ≤ b.length :=
        fun b hb => h' b (List.mem_append.mpr (Or.inl hb))
      have hd : 0 ≤ Leg.duration l := (leg_bounds hl).1
      have he := ih h' (max 0 (t - a.length)) (le_max_left _ _)
      have hc : Leg.duration (a :: l) = a.length + Leg.duration l := by
        simp only [Leg.duration, List.map_cons, List.sum_cons]
      rw [List.cons_append, Leg.displacement, Leg.displacement, he, hc,
        leg_remaining_time t a.length (Leg.duration l) hd, add_assoc]

end PeriodicEuler
end
end
