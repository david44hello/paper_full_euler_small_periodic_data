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

theorem Cycle.TagRows.show_mem {F : Scene ℕ} {l : List ℕ} {f : Data} {id : ℕ → ℕ}
    {q : ℕ} {z : Crossings.Front} :
    (q,z) ∈ showRow F f l id ↔ ∃ i ∈ l, ∃ k : Family, (f i).kind = some (k,z.σ) ∧
      q = id i ∧ z.x = Int.fract (F.x i) := by
  unfold showRow
  constructor
  · intro h
    obtain ⟨i, hi, hmap⟩ := List.mem_filterMap.mp h
    cases hkind : (f i).kind with
    | none =>
      simp [hkind] at hmap
    | some a =>
      simp only [hkind, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨hq, hz⟩ := hmap
      subst z
      exact ⟨i, hi, a.1, hkind, hq.symm, rfl⟩
  · rintro ⟨i, hi, k, hk, hq, hx⟩
    refine List.mem_filterMap.mpr ⟨i, hi, ?_⟩
    simp [hk, hq, ← hx]

end PeriodicEuler
end
end
