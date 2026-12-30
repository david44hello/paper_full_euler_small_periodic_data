-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Rectangle

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory
open scoped Topology ENNReal
namespace RectBV
set_option autoImplicit false

theorem coord_lip (i : Fin 3) : LipschitzWith 1 (coord i) := by
  fin_cases i
  · exact LipschitzWith.prod_fst
  · simpa only [one_mul] using! (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp
      (LipschitzWith.prod_snd (α := ℝ))
  · simpa only [one_mul] using! (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp
      (LipschitzWith.prod_snd (α := ℝ))

theorem coord_ne {x y : State} (ne : x ≠ y) :
    ∃ i, coord i x ≠ coord i y := by
  by_contra! h
  exact ne (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

variable {D : Data} {U : Flow} {V : Set State} {H : ℝ}

/-- If each component of the time jump derivative projects to an
absolutely continuous measure, no jump can be hidden in a time-null
exceptional set of sections. -/
theorem Data.Split.transverse (s : D.Split U V H)
    (ac : ∀ i, (D.length.withDensity (D.weight i)).map Prod.fst ≪ volume) :
    ∀ᵐ z ∂D.length, 0 < D.nx z := by
  have good (i : Fin 3) : ∀ᵐ z ∂D.length,
      D.weight i z ≠ 0 → z.1 ∈ Ioo 0 H → D.Section (U z.1) z.1 := by
    apply (ae_withDensity_iff (s.weight_measurable i)).mp
    exact ae_of_ae_map measurable_fst.aemeasurable
      ((ac i).ae_le ((ae_restrict_iff' measurableSet_Ioo).mp s.sections))
  filter_upwards [s.jumps, ae_all_iff.mpr good] with z hz pass
  obtain ⟨⟨ht,hx⟩,mem,ne,nn,unit⟩ := hz
  by_contra! bad
  have zero : D.nx z = 0 := le_antisymm bad nn
  have hn : D.nt z ≠ 0 := by
    intro he
    norm_num [he,zero] at unit
  obtain ⟨i,hi⟩ := coord_ne ne
  have nz : D.weight i z ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (mul_ne_zero hn (sub_ne_zero.mpr hi)))).ne'
  obtain ⟨_,_,sections⟩ := pass i nz ht
  exact (not_lt.mpr bad) ((sections z.2 hx).2 mem).1

theorem Data.Split.spatial_ac (s : D.Split U V H) :
    D.spatial.map Prod.fst ≪ volume := by
  intro A hA
  obtain ⟨B,sub,mb,zero⟩ := exists_measurable_superset_of_null hA
  apply measure_mono_null sub
  rw [Measure.map_apply measurable_fst mb, s.coarea _ (measurable_fst mb)]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  have off : ∀ᵐ t ∂volume, t ∉ B := by simpa [ae_iff] using zero
  filter_upwards [ae_restrict_of_ae off] with t ht
  simp [ht]

theorem Data.Split.all_sections (s : D.Split U V H)
    (pos : ∀ᵐ z ∂D.length, 0 < D.nx z) :
    ∀ᵐ z ∂D.length, D.Section (U z.1) z.1 := by
  have good : ∀ᵐ z ∂D.spatial, z.1 ∈ Ioo 0 H → D.Section (U z.1) z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable
      (s.spatial_ac.ae_le ((ae_restrict_iff' measurableSet_Ioo).mp s.sections))
  filter_upwards [s.jumps,pos,(ae_withDensity_iff s.measurable.ennreal_ofReal).mp good] with z hz hp h
  exact h (ENNReal.ofReal_pos.mpr hp).ne' hz.1.1

end RectBV

end PeriodicEuler
end
end
