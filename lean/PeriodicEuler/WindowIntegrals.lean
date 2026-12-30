-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WeakPeriod

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace WeakPeriod

variable {f flux ψ : ScalarField} {T : ℝ}

/-- The time derivative of a test is jointly continuous in time and space. -/
theorem continuous_time_deriv (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (fun z : ℝ × ℝ => deriv (fun r => ψ r z.2) z.1) := by
  have he (z : ℝ × ℝ) : deriv (fun r => ψ r z.2) z.1 =
      fderiv ℝ (Function.uncurry ψ) z (1, 0) := by
    have hline : HasDerivAt (fun r : ℝ => (r, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact ((hψ.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.1 hline).deriv
  simp_rw [he]
  exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The spatial derivative of a test is jointly continuous in time and space. -/
theorem continuous_space_deriv (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (fun z : ℝ × ℝ => deriv (ψ z.1) z.2) := by
  have he (z : ℝ × ℝ) : deriv (ψ z.1) z.2 =
      fderiv ℝ (Function.uncurry ψ) z (0, 1) := by
    have hline : HasDerivAt (fun r : ℝ => (z.1, r)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hψ.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  simp_rw [he]
  exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Both partial derivatives of a globally C¹ test are bounded on the closed
box. The test need not be periodic or vanish at the spatial endpoints. -/
theorem integrableOn_mul_derivs {L : ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L))
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    IntegrableOn (fun z : ℝ × ℝ => f z.1 z.2 * deriv (fun r => ψ r z.2) z.1)
      (Icc 0 T ×ˢ Icc 0 L) ∧
    IntegrableOn (fun z : ℝ × ℝ => f z.1 z.2 * deriv (ψ z.1) z.2)
      (Icc 0 T ×ˢ Icc 0 L) :=
  ⟨hf.mul_continuousOn (continuous_time_deriv hψ).continuousOn (isCompact_Icc.prod isCompact_Icc),
   hf.mul_continuousOn (continuous_space_deriv hψ).continuousOn (isCompact_Icc.prod isCompact_Icc)⟩

/-- Integrate the time derivative term first in time, then in space. -/
theorem timeTerm_intervalIntegrable (hT : 0 ≤ T)
    (hf : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ Icc (0 : ℝ) 2))
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    IntervalIntegrable (timeTerm f ψ T) volume 0 2 := by
  have hi := (integrableOn_mul_derivs hf hψ).1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr
  unfold timeTerm
  simp_rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  exact hi.integral_prod_right

/-- Only the two endpoint traces of the density and all spatial slices of the
flux are needed in addition to spacetime integrability of the density. -/
theorem integrals_of_slices (hT : 0 ≤ T)
    (hf : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ Icc (0 : ℝ) 2))
    (hboundary : ∀ t ∈ ({0, T} : Set ℝ), IntegrableOn (f t) (Icc 0 2))
    (hspace : ∀ t ∈ Icc 0 T, IntegrableOn (flux t) (Icc 0 2)) :
    Integrals f flux T := by
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  constructor
  · intro ψ hψ t ht
    have hx : ContDiff ℝ 1 (ψ t) := hψ.1.comp (contDiff_const.prodMk contDiff_id)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le h02).mpr
      ((hboundary t ht).mul_continuousOn hx.continuous.continuousOn isCompact_Icc)
  · exact fun _ hψ => timeTerm_intervalIntegrable hT hf hψ.1
  · intro ψ hψ t ht
    rw [uIcc_of_le hT] at ht
    have hx : ContDiff ℝ 1 (ψ t) := hψ.1.comp (contDiff_const.prodMk contDiff_id)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le h02).mpr
      ((hspace t ht).mul_continuousOn (hx.continuous_deriv le_rfl).continuousOn isCompact_Icc)

/-- Two-period spacetime and slice integrability imply the test integrability
requirements of the weak formulation. -/
theorem integrals_of_integrable (hT : 0 ≤ T)
    (hf : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ Icc (0 : ℝ) 2))
    (_hflux : IntegrableOn (Function.uncurry flux) (Icc 0 T ×ˢ Icc (0 : ℝ) 2))
    (hf_slice : ∀ t ∈ Icc 0 T, IntegrableOn (f t) (Icc 0 2))
    (hflux_slice : ∀ t ∈ Icc 0 T, IntegrableOn (flux t) (Icc 0 2)) :
    Integrals f flux T := by
  refine integrals_of_slices hT hf (fun t ht => hf_slice t ?_) hflux_slice
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact left_mem_Icc.mpr hT
  · rw [mem_singleton_iff.mp ht]
    exact right_mem_Icc.mpr hT

/-- A measurable density on a compact window is integrable if it is locally
bounded relative to that window. This also applies to individual spatial slices. -/
theorem integrableOn_of_locallyBounded {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {g : X → ℝ} {K : Set X} (hK : IsCompact K)
    (hm : AEStronglyMeasurable g (μ.restrict K))
    (hb : ∀ x ∈ K, ∃ C : ℝ, ∀ᶠ y in 𝓝[K] x, |g y| ≤ C) :
    IntegrableOn g K μ := by
  suffices hi : LocallyIntegrableOn g K μ from hi.integrableOn_isCompact hK
  intro x hx
  have : (𝓝[K] x).IsMeasurablyGenerated := hK.measurableSet.nhdsWithin_isMeasurablyGenerated _
  refine (μ.finiteAt_nhdsWithin x K).integrableAtFilter ⟨K, self_mem_nhdsWithin, hm⟩ ?_
  obtain ⟨C, hC⟩ := hb x hx
  exact ⟨C, eventually_map.mpr (by simpa only [Function.comp_apply, Real.norm_eq_abs] using hC)⟩

/-- Joint measurability and local bounds on the closed box suffice for both
spacetime integrability and integrability of every spatial slice, including
the two traces. -/
theorem integrableOn_box_of_locallyBounded {L : ℝ}
    (hm : Measurable (Function.uncurry f))
    (hb : ∀ z ∈ Icc 0 T ×ˢ Icc 0 L, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[Icc 0 T ×ˢ Icc 0 L] z, |f y.1 y.2| ≤ C) :
    IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L) ∧
    ∀ t ∈ Icc 0 T, IntegrableOn (f t) (Icc 0 L) := by
  constructor
  · exact integrableOn_of_locallyBounded (isCompact_Icc.prod isCompact_Icc)
      hm.aestronglyMeasurable hb
  · intro t ht
    have hs : Measurable (f t) := hm.comp (measurable_const.prodMk measurable_id)
    apply integrableOn_of_locallyBounded isCompact_Icc hs.aestronglyMeasurable
    intro x hx
    obtain ⟨C, hC⟩ := hb (t, x) ⟨ht, hx⟩
    have hmap : Tendsto (fun y : ℝ => (t, y)) (𝓝[Icc 0 L] x)
        (𝓝[Icc 0 T ×ˢ Icc 0 L] (t, x)) :=
      (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
        (fun _ hy => ⟨ht, hy⟩)
    exact ⟨C, hmap.eventually hC⟩

end WeakPeriod
end PeriodicEuler
end
end
