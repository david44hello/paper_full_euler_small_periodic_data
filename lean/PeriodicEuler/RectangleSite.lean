-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RectangleArea
public import PeriodicEuler.RectangleFold
public import PeriodicEuler.SliceExtension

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

def periodicPart (D : Data) : StateDiffuse where
  μ := D.μ.comap siteCover
  value := D.value ∘ siteCover
  dt := D.dt ∘ siteCover
  dx := D.dx ∘ siteCover

def speed (D : Data) : ScalarField := fun t x => -D.nt (t,x+1) / D.nx (t,x+1)

private theorem pair_eq {f f' g g' : State → ℝ} (pos : 0 < H)
    (hf : EqOn f' f V) (hg : EqOn g' g V)
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (φ : ScalarField) :
    weakIntegral (field U f) (field U g) φ H = weakIntegral (field U f') (field U g') φ H := by
  have agree (t : ℝ) (ht : t ∈ uIcc 0 H) := inside t ((uIcc_of_le pos.le) ▸ ht)
  unfold weakIntegral field
  congr 1
  · apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (· * _) (hf (agree _ ht x)).symm
  apply intervalIntegral.integral_congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg (· * _) (hg (agree _ ht x)).symm

variable (s : D.Split U V H) (h : Domain U V H)
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t))
    (cover : ∀ t ∈ Icc 0 H, C.Covers U t) (pos : ∀ᵐ z ∂D.length, 0 < D.nx z)

include s inside bv pos in
theorem Split.jump_eq {f f' : State → ℝ} (hf : EqOn f' f V) (cont : Continuous f') :
    ∀ᵐ z ∂D.length.comap siteCover, jump (field U f) z =
      f' (D.plus (siteCover z)) - f' (D.minus (siteCover z)) := by
  filter_upwards [restrict_cover_ae s.jumps,restrict_cover_ae (s.all_sections pos)] with z hz sec
  have time : z.1 ∈ Icc 0 H := Ioo_subset_Icc_self hz.1.1
  have hu := bv _ time
  obtain ⟨_,right,left⟩ := ((sec.traces hu _ hz.1.2).2 hz.2.1)
  have values : field U f z.1 = f' ∘ U z.1 := funext fun x => (hf (inside _ time x)).symm
  have r : D.plus (siteCover z) = U z.1 z.2 := right.trans (hu.1 _)
  have l : D.minus (siteCover z) = Function.leftLim (U z.1) z.2 :=
    left.trans (left_periodic hu _)
  rw [jump,values,r,l,leftLim_eq_of_tendsto
    ((cont.tendsto _).comp (Acoustic.tendsto_left hu z.2))]
  rfl

include s h bv inside cover pos in
theorem Split.interior : Interior U V H C D.speed D.periodicPart := by
  have area := (s.area bv cover).trans weighted_cover
  have precise : ∀ᵐ z ∂D.periodicPart.μ, D.periodicPart.value z ∈ V :=
    restrict_cover_ae (s.precise.mono fun _ hz => hz.2)
  constructor
  · rw [area]
    exact (restrict_cover_disjoint s.disjoint).mono_ac
      Measure.AbsolutelyContinuous.rfl (withDensity_absolutelyContinuous _ _)
  · exact precise
  intro f g sf sg
  obtain ⟨F,cF,lF,hF⟩ := compact_smooth_extension h.compact sf
  obtain ⟨G,cG,lG,hG⟩ := compact_smooth_extension h.compact sg
  have ef : EqOn F f V := fun _ hy => (hF _ hy).eq_of_nhds
  have eg : EqOn G g V := fun _ hy => (hG _ hy).eq_of_nhds
  have d : D.periodicPart.part f g =ᵐ[D.periodicPart.μ] D.diffuse F G ∘ siteCover := by
    filter_upwards [precise] with z hz
    rw [StateDiffuse.part,← (hF _ hz).fderiv_eq,← (hG _ hz).fderiv_eq]
    rfl
  have j : ∀ᵐ z ∂D.length.comap siteCover,
      D.nx (siteCover z) * normal D.speed (field U f) (field U g) z =
        D.density F G (siteCover z) := by
    filter_upwards [restrict_cover_ae pos,s.jump_eq inside bv pos ef cF.continuous,
      s.jump_eq inside bv pos eg cG.continuous] with z hz hf hg
    rw [normal,hf,hg,density]
    change D.nx (siteCover z) * (-(-D.nt (siteCover z) / D.nx (siteCover z)) * _ + _) = _
    field_simp
  obtain ⟨di,ji,_⟩ := s.formula F G cF lF cG lG
  have mx := s.measurable.comp siteCover_embedding.1.measurable
  have px := restrict_cover_ae pos
  have nj := integrate_spatial_normal mx px (siteCover_embedding.2.2 _ _ ji).1 j
  refine ⟨(siteCover_embedding.2.2 _ _ di).1.congr d.symm,by rw [area]; exact nj.1,?_⟩
  intro φ test supportTime
  rw [pair_eq h.positive ef eg inside φ,
    s.fold test supportTime cF lF cG lG (fields h bv cF.continuous cG.continuous inside),area]
  apply congrArg₂ (· + ·)
  · exact integral_congr_ae (d.symm.mono fun z hz => congrArg (φ z.1 z.2 * ·) hz)
  symm
  have hj := test_integrable (H := H) (s.jumps.mono fun _ hz => hz.1) test ji
  have hj' : Integrable (fun z => φ z.1 z.2 * D.density F G (siteCover z))
      (D.length.comap siteCover) := by
    refine (siteCover_embedding.2.2 _ _ hj).1.congr (Eventually.of_forall fun z => ?_)
    exact congrArg (· * _) (test.2 _ _)
  refine (integrate_spatial_normal mx px hj' ?_).2
  filter_upwards [j] with z hz
  exact (mul_left_comm _ _ _).trans (congrArg (φ z.1 z.2 * ·) hz)

end RectBV.Data

end PeriodicEuler
end
end
