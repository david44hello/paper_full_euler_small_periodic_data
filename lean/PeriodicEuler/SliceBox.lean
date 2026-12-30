-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

variable {U : Flow} {H : ℝ} {V : Set State} {f : State → ℝ}

/-- A continuous observable on the compact state range is integrable over
each compact spatial window, both in space-time and at every fixed time. -/
theorem Slab.field_integrableOn {W : Set ℝ} (window : IsCompact W)
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (compact : IsCompact V)
    (cont : ContinuousOn f V)
    (meas : Measurable (fun p : ↥(Icc (0 : ℝ) H) × ℝ => U p.1 p.2)) :
    IntegrableOn (Function.uncurry (field U f)) (Icc 0 H ×ˢ W) ∧
      ∀ r ∈ Icc 0 H, IntegrableOn (field U f r) W := by
  obtain ⟨B, bound⟩ := compact.exists_bound_of_continuousOn cont
  have joint : Measurable (fun p : ↥(Icc (0 : ℝ) H) × ℝ => field U f p.1 p.2) :=
    cont.domRestrict.measurable.comp
      (meas.subtype_mk (p := (· ∈ V)) (h := fun p => inside _ p.1.property p.2))
  constructor
  · have rect : IsCompact (Icc 0 H ×ˢ W) := isCompact_Icc.prod window
    refine IntegrableOn.of_bound rect.measure_lt_top ?_ B ?_
    · apply AEMeasurable.aestronglyMeasurable
      apply aemeasurable_restrict_of_measurable_subtype rect.measurableSet
      have proj : Measurable (fun p : ↥(Icc 0 H ×ˢ W) =>
          ((⟨p.val.1, p.property.1⟩ : ↥(Icc 0 H)), p.val.2)) :=
        measurable_subtypeVal.fst.subtype_mk.prodMk measurable_subtypeVal.snd
      exact joint.comp proj
    · filter_upwards [ae_restrict_mem rect.measurableSet] with p hp
      exact bound _ (inside _ hp.1 p.2)
  · intro r hr
    have slice : Measurable (field U f r) :=
      joint.comp (measurable_prodMk_left (x := (⟨r, hr⟩ : ↥(Icc 0 H))))
    exact IntegrableOn.of_bound window.measure_lt_top slice.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => bound _ (inside r hr x))

/-- Space-time and slice integrability on one spatial period. -/
theorem Slab.field_box
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (compact : IsCompact V)
    (smooth : ∀ y ∈ V, ContDiffAt ℝ 1 f y)
    (meas : Measurable (fun p : ↥(Icc (0 : ℝ) H) × ℝ => U p.1 p.2)) :
    Box (field U f) H ∧ ∀ r ∈ Icc 0 H, IntegrableOn (field U f r) (Icc 0 1) :=
  Slab.field_integrableOn isCompact_Icc inside compact
    (fun y hy => (smooth y hy).continuousAt.continuousWithinAt) meas

end PeriodicEuler
end
end
