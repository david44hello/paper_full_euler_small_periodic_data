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
/-- Cutting a common graph representation to a smaller closed time slab. -/
theorem EntropySlice.Curves.restrict_time (C : Curves) {s t T : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ T) :
    C.measure s t = (C.measure 0 T).restrict {z | z.1 ∈ Icc s t} := by
  have hp : Measurable C.point := by
    unfold Curves.point
    exact measurable_fst.prodMk C.measurable_pos
  have htime : MeasurableSet {z : Site | z.1 ∈ Icc s t} :=
    (measurable_fst : Measurable (Prod.fst : Site → ℝ)) measurableSet_Icc
  have hcut : (volume.restrict (Icc (0 : ℝ) T)).restrict (Icc s t) =
      volume.restrict (Icc s t) := by
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hs ht)]
  unfold Curves.measure
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.map_apply hp hA,
    Measure.map_apply hp (hA.inter htime),
    Measure.restrict_apply (hp hA),
    Measure.restrict_apply (hp (hA.inter htime)),
    Measure.prod_apply ((hp hA).inter C.measurable),
    Measure.prod_apply ((hp (hA.inter htime)).inter C.measurable),
    ← hcut, ← lintegral_indicator]
  · refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Icc s t
    · rw [Set.indicator_of_mem hr]
      have heq :
          Prod.mk r ⁻¹' (C.point ⁻¹' (A ∩ {z | z.1 ∈ Icc s t}) ∩ C.active) =
          Prod.mk r ⁻¹' (C.point ⁻¹' A ∩ C.active) := by
        ext n
        simp [Curves.point]
        exact fun _ _ => hr
      rw [heq]
    · rw [Set.indicator_of_notMem hr]
      have heq :
          Prod.mk r ⁻¹' (C.point ⁻¹' (A ∩ {z | z.1 ∈ Icc s t}) ∩ C.active) =
          ∅ := by
        ext n
        simp [Curves.point]
        exact fun _ hsr hrt _ => hr ⟨hsr, hrt⟩
      rw [heq, measure_empty]
  · exact measurableSet_Icc

end PeriodicEuler
end
end
