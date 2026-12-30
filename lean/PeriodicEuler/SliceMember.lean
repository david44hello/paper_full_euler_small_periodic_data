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

theorem Cycle.display_member {F : Scene ℕ} {f : Data} {l : List ℕ} {k : Family}
    {z : Crossings.Front} :
    z ∈ display F f l k ↔ ∃ i ∈ l, (f i).kind = some (k,z.σ) ∧ z.x = F.x i := by
  unfold display
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hz⟩
    refine ⟨i, hi, ?_⟩
    cases h : (f i).kind with
    | none => simp [h] at hz
    | some a =>
      rcases a with ⟨q, s⟩
      by_cases hq : q = k
      · subst q
        have he : (⟨F.x i, s⟩ : Crossings.Front) = z := by
          simpa [h] using hz
        subst z
        exact ⟨rfl, rfl⟩
      · simp [h, hq] at hz
  · rintro ⟨i, hi, hkind, hx⟩
    refine ⟨i, hi, ?_⟩
    rcases z with ⟨x, s⟩
    change x = F.x i at hx
    subst x
    simp [hkind]

end PeriodicEuler
end
end
