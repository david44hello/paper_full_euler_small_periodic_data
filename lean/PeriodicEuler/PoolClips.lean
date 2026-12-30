-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
/-- Two copy numbers suffice for all arrivals in a swept interval.
The index choice may depend on the contact and the strip. -/
theorem pool_clips (x l r : ℝ) (span : r-l < 2) :
    ∃ shift : ℕ → ℤ, ∀ k : ℤ, x+k ∈ Icc l r → ∃ a < 2, shift a = k := by
  let k₀ : ℤ := ⌈l - x⌉
  refine ⟨fun a => k₀ + (a : ℤ), ?_⟩
  intro k hk
  have hlo : k₀ ≤ k := by
    apply Int.ceil_le.mpr
    linarith only [hk.1]
  have hceil : l - x ≤ (k₀ : ℝ) := Int.le_ceil (l - x)
  have hlt : (k : ℝ) < (k₀ : ℝ) + 2 := by
    linarith only [hk.2, span, hceil]
  have hhi : k < k₀ + 2 := by
    exact_mod_cast hlt
  rcases (show k = k₀ ∨ k = k₀ + 1 by omega) with h | h
  · exact ⟨0, by decide, by simp [h]⟩
  · exact ⟨1, by decide, by simp [h]⟩

end PeriodicEuler
end
end
