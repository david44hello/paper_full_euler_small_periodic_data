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

theorem Cycle.TagRows.id_mem {l : List ℕ} {f : Data} {id : ℕ → ℕ}
    {i : ℕ} (hi : i ∈ l) {a : Family × ℝ} (kind : (f i).kind = some a) :
    id i ∈ Roster.ids (Signed f l id) := by
  unfold Roster.ids Signed
  rw [Multiset.mem_toFinset, Multiset.mem_map]
  refine ⟨(id i, a.2), ?_, rfl⟩
  rw [Multiset.mem_coe, List.mem_filterMap]
  exact ⟨i, hi, by simp [kind]⟩

end PeriodicEuler
end
end
