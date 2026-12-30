-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RectangleTrace
public import PeriodicEuler.RectangleProjection
public import PeriodicEuler.SliceGraphArea
public import PeriodicEuler.SliceSite
public import PeriodicEuler.SliceWithDensity

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory EntropySlice
open scoped Topology ENNReal
namespace RectBV.Data
set_option autoImplicit false

variable {D : Data} {U : Flow} {V : Set State} {H : ℝ} {C : Curves}

private theorem periodic_continuous {u : Profile} (p : Function.Periodic u 1) (x : ℝ) :
    ContinuousAt u (x+1) ↔ ContinuousAt u x := by
  constructor
  · intro h
    have e : u ∘ (fun y => y + 1) = u := funext p
    rw [← e]
    exact h.comp (f := fun y => y+1) (continuousAt_id.add continuousAt_const)
  · intro h
    have e : u ∘ (fun y => y - 1) = u := funext p.sub_eq
    rw [← e]
    exact h.comp_of_eq (f := fun y => y-1) (continuousAt_id.sub continuousAt_const)
      (add_sub_cancel_right x 1)

private theorem period_count {t : ℝ} (sec : D.Section (U t) t) (bv : PeriodBV (U t)) (A : Set Site) :
    (∑' x : ℝ, if (t,x) ∈ siteCover '' A ∧ (t,x) ∈ D.J then (1:ℝ≥0∞) else 0) =
      ∑' x : Position, if (t,x) ∈ A ∧ ¬ ContinuousAt (U t) x then (1:ℝ≥0∞) else 0 := by
  let shift : Position → ℝ := fun x => (x:ℝ) + 1
  have inj : Function.Injective shift := fun _ _ h => Subtype.ext (add_right_cancel h)
  let f : ℝ → ℝ≥0∞ := fun x => if (t,x) ∈ siteCover '' A ∧ (t,x) ∈ D.J then 1 else 0
  have hs : Function.support f ⊆ range shift := by
    intro x hx
    have hm : (t,x) ∈ siteCover '' A := by
      by_contra bad
      exact hx (ite_eq_right (not_and_of_not_left _ bad))
    obtain ⟨z,_,hz⟩ := hm
    exact ⟨z.2,congrArg Prod.snd hz⟩
  rw [← inj.tsum_eq hs]
  refine tsum_congr fun x => ?_
  have hm : siteCover (t,x) ∈ siteCover '' A ↔ (t,x) ∈ A :=
    siteCover_embedding.1.injective.mem_set_image
  change (t,shift x) ∈ siteCover '' A ↔ (t,x) ∈ A at hm
  have hx : shift x ∈ Ioo (0:ℝ) 2 := by
    unfold shift
    constructor <;> linarith [x.property.1,x.property.2]
  simp only [f,hm,(sec.traces bv _ hx).1,shift,periodic_continuous bv.1]

/-- Time times counting measure, including the seam, is the spatial
component of oriented arclength on the second period. -/
theorem Split.area (s : D.Split U V H) (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t))
    (cover : ∀ t ∈ Icc 0 H, C.Covers U t) :
    C.measure 0 H = D.spatial.comap siteCover := by
  apply Measure.ext
  intro A hA
  have e := siteCover_embedding.1
  rw [Curves.measure_apply_slices cover hA,e.comap_apply,
    s.coarea _ (e.measurableSet_image.mpr hA)]
  have sections := s.sections
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at sections
  apply lintegral_congr_ae
  filter_upwards [sections,ae_restrict_mem measurableSet_Icc] with t ht mem
  exact (period_count ht (bv t mem) A).symm

theorem restrict_cover_ae {μ : Measure Point} {p : Point → Prop} (h : ∀ᵐ z ∂μ, p z) :
    ∀ᵐ z ∂μ.comap siteCover, p (siteCover z) := by
  have e := siteCover_embedding.1
  apply e.ae_map_iff.mp
  rw [e.map_comap]
  exact ae_restrict_of_ae h

theorem restrict_cover_disjoint {μ ν : Measure Point} (h : μ ⟂ₘ ν) :
    μ.comap siteCover ⟂ₘ ν.comap siteCover := by
  obtain ⟨A,m,h₁,h₂⟩ := h
  refine ⟨siteCover ⁻¹' A,m.preimage siteCover_embedding.1.measurable,?_,?_⟩
  · rw [siteCover_embedding.1.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) h₁
  · rw [← preimage_compl,siteCover_embedding.1.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) h₂

theorem weighted_cover :
    D.spatial.comap siteCover =
      (D.length.comap siteCover).withDensity (fun z => ENNReal.ofReal (D.nx (siteCover z))) := by
  apply Measure.ext
  intro A hA
  have e := siteCover_embedding.1
  have m := e.measurableSet_image.mpr hA
  have eq : ((D.length.comap siteCover).restrict A).map siteCover =
      D.length.restrict (siteCover '' A) := by
    calc
      _ = ((D.length.comap siteCover).map siteCover).restrict (siteCover '' A) := by
        rw [Measure.restrict_map e.measurable m,e.injective.preimage_image]
      _ = _ := by
        rw [e.map_comap,Measure.restrict_restrict_of_subset (image_subset_range _ _)]
  rw [e.comap_apply,spatial,withDensity_apply _ m,withDensity_apply _ hA]
  rw [← eq,e.lintegral_map]

end RectBV.Data

end PeriodicEuler
end
end
