-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open EntropySlice
/-- Spatial jump graphs have no time atoms, including at either endpoint. -/
theorem EntropySlice.Curves.null_time (C : Curves) (s t r : ℝ) :
    C.measure s t {z | z.1 = r} = 0 := by
  have hpoint : Measurable C.point := by
    exact measurable_fst.prodMk C.measurable_pos
  have hset : MeasurableSet {z : Site | z.1 = r} := by
    change MeasurableSet ((Prod.fst : Site → ℝ) ⁻¹' {r})
    exact measurable_fst (measurableSet_singleton r)
  have hp : C.point ⁻¹' {z : Site | z.1 = r} =
      ({r} : Set ℝ) ×ˢ (univ : Set ℕ) := by
    ext a
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  rw [Curves.measure, Measure.map_apply hpoint hset,
    Measure.restrict_apply (hset.preimage hpoint), hp]
  apply measure_mono_null inter_subset_left
  rw [Measure.prod_prod, measure_singleton, zero_mul]

end PeriodicEuler
end
end
