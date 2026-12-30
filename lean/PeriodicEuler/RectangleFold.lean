-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RectangleDiffuse
public import PeriodicEuler.SliceRamp
public import PeriodicEuler.SliceFold
public import PeriodicEuler.SliceSite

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

open WeakPeriod

/-- A partition of unity on the two periods avoids taking traces of
the diffuse measure at the cut. The limiting period includes 1 and
omits 2. This also retains the full jump at 1. -/
theorem Split.fold (s : D.Split U V H) {φ : ScalarField}
    (test : Test φ) (supportTime : CompactTime φ H) {f g : State → ℝ}
    (sf : ContDiff ℝ 1 f) (lf : ∃ L, LipschitzWith L f)
    (sg : ContDiff ℝ 1 g) (lg : ∃ L, LipschitzWith L g)
    (b : Fields (field U f) (field U g) H) :
    -weakIntegral (field U f) (field U g) φ H =
      (∫ z, φ z.1 z.2 * D.diffuse f g (siteCover z) ∂D.μ.comap siteCover) +
      (∫ z, φ z.1 z.2 * D.density f g (siteCover z) ∂D.length.comap siteCover) := by
  obtain ⟨di,ji,eq⟩ := s.formula f g sf lf sg lg
  obtain ⟨η,smooth,whereX,bound,split,limit⟩ := spatial_cut
  have hd := test_integrable (H := H) (s.precise.mono fun _ hz => hz.1) test di
  have hj := test_integrable (H := H) (s.jumps.mono fun _ hz => hz.1) test ji
  have cut := s.period_limit test smooth bound limit di ji
  rw [← (siteCover_embedding.2.2 _ _ hd).2,← (siteCover_embedding.2.2 _ _ hj).2] at cut
  have shift (z : Site) : φ (siteCover z).1 (siteCover z).2 = φ z.1 z.2 := test.2 _ _
  simp only [shift] at cut
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)) cut
  obtain ⟨A,ha,suba,out⟩ := supportTime
  obtain ⟨B,hb,subb,off⟩ := whereX n
  have hzero := off 0 (fun h => (lt_irrefl _) (subb h).1)
  have htwo := off 2 (fun h => (lt_irrefl _) (subb h).2)
  rw [← fold_cut b test (smooth n) hzero htwo (split n)]
  apply eq
  · exact ((smooth n).comp contDiff_snd).mul test.1
  refine ⟨A,B,ha,hb,suba,subb,?_⟩
  rintro t x (ht|hx)
  · simp only [out t ht x,mul_zero]
  · simp only [off _ hx,zero_mul]

theorem fields {f g : State → ℝ} (h : Domain U V H)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) (sf : Continuous f) (sg : Continuous g)
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) :
    Fields (field U f) (field U g) H := by
  obtain ⟨fi,slices⟩ := Slab.field_integrableOn (W := Icc (0:ℝ) 2) isCompact_Icc inside
    h.compact sf.continuousOn h.measurable
  obtain ⟨gi,times⟩ := Slab.field_integrableOn (W := Icc (0:ℝ) 2) isCompact_Icc inside
    h.compact sg.continuousOn h.measurable
  refine ⟨integrals_of_integrable h.positive.le fi gi slices times,?_⟩
  intro t ht x _
  rw [uIcc_of_le h.positive.le] at ht
  exact ⟨congrArg f ((bv _ ht).1 x),congrArg g ((bv _ ht).1 x)⟩

end RectBV.Data

end PeriodicEuler
end
end
