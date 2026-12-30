-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SliceInterior
public import PeriodicEuler.SliceRational
public import PeriodicEuler.SliceEnumerate

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory
open scoped Topology
namespace EntropySlice
set_option autoImplicit false

variable {U : Flow} {V : Set State} {H K s t : ℝ}
    {C : Curves} {speed : ScalarField} {D : StateDiffuse}

open Localize

/-- A single Borel list enumerates the discontinuities of each spatial
slice exactly once, including the jump at the seam. -/
theorem graphs (pos : 0 < H) (sl : Slab U H K)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) :
    ∃ C : Curves, (∀ t ∈ Icc 0 H, C.Covers U t) ∧
      ∀ t n, (t,n) ∈ C.active → t ∈ Icc 0 H := by
  obtain ⟨x,hx,found⟩ := jump_candidates bv (sl.measurable bv)
  let τ : ℝ → ↥(Icc (0:ℝ) H) := fun t =>
    ⟨clampAt 0 H t,le_max_left _ _,max_le pos.le (min_le_right _ _)⟩
  have mt : Measurable τ :=
    ((show Continuous (clampAt 0 H) by unfold clampAt; fun_prop).subtype_mk _).measurable
  let jump (t : ℝ) (p : Position) := U (τ t) p ≠ Function.leftLim (U (τ t)) p
  apply Curves.exists_of_sequence x hx U jump
  · intro n
    have meas := mt.prodMk (measurable_subtypeVal.comp (hx n))
    exact (measurableSet_eq_fun ((sl.measurable bv).comp meas)
      ((sl.measurable_leftLim bv).comp meas)).compl
  intro t ht p
  have eq : (τ t).val = t := clamp_eq ht
  unfold jump
  rw [eq]
  constructor
  · intro h
    refine ⟨?_,found t ht p h⟩
    intro same
    apply h
    apply continuousAt_iff_continuous_left'_right'.mpr
    have left := Acoustic.tendsto_left (bv t ht) p
    exact ⟨by simpa only [ContinuousWithinAt,same] using left,
      ((bv t ht).2.1 p).mono Ioi_subset_Ici_self⟩
  rintro ⟨ne,_⟩ cont
  exact ne (leftLim_eq_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)).symm

end EntropySlice

end PeriodicEuler
end
end
