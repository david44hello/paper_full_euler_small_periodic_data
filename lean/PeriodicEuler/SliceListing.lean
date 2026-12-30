-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SliceGraphs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace PeriodicEuler
namespace EntropySlice
set_option autoImplicit false

variable {U : Flow} {H K t : ℝ} {C : Curves}

theorem left_periodic {u : Profile} (hu : PeriodBV u) :
    Function.Periodic (Function.leftLim u) 1 := by
  intro x
  have shift : Tendsto (fun y : ℝ => y + 1) (𝓝[<] x) (𝓝[<] (x + 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.add continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact add_lt_add_left (show y < x from hy) _
  exact (leftLim_eq_of_tendsto (((Acoustic.tendsto_left hu (x + 1)).comp shift).congr hu.1)).symm

/-- The sum on a single slice is bounded by its variation. Passing from
[0,1) to the circle sends the seam to the representative 1 in (0,1]. -/
theorem Curves.jump_sum_le (cover : C.Covers U t) (hu : PeriodBV (U t))
    (tv : VarLe (U t) K) :
    (∑' n, ENNReal.ofReal (C.read (fun z => dist (U z.1 z.2)
      (Function.leftLim (U z.1) z.2)) (t, n))) ≤ ENNReal.ofReal K := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg]
  on_goal 2 => exact fun _ _ => indicator_nonneg (fun _ _ => dist_nonneg) _
  apply ENNReal.ofReal_le_ofReal
  let A := s.filter fun n => (t, n) ∈ C.active
  let q : ℕ → Circle := fun n => ((C.pos (t, n) : ℝ) : Circle)
  have mem (n : ℕ) : (C.pos (t, n) : ℝ) ∈ Ico 0 (0 + 1 : ℝ) := by
    simpa only [zero_add] using (C.pos (t, n)).property
  have inj : InjOn q (↑A : Set ℕ) := by
    intro i hi j hj eq
    exact cover.injOn (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem i) (mem j)).mp eq))
  have bound := hu.state_jump_sum tv (A.image q)
  rw [Finset.sum_image inj] at bound
  refine le_trans (le_of_eq ?_) bound
  unfold A
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : (t, n) ∈ C.active
  · rw [read, indicator_of_mem hn, ite_eq_left hn]
    exact (congrArg₂ dist (AddCircle.liftIoc_coe_apply_of_periodic hu.1 0 (C.pos (t, n)))
      (AddCircle.liftIoc_coe_apply_of_periodic (left_periodic hu) 0 (C.pos (t, n)))).symm
  · rw [read, indicator_of_notMem hn, ite_eq_right hn]

open Localize

/-- The graph measure on the slab sees only genuine jumps, and their
spatial sizes are integrable before applying the BV chain rule. -/
theorem graphs_of_slab (pos : 0 < H) (sl : Slab U H K)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) :
    ∃ C : Curves, (∀ t ∈ Icc 0 H, C.Covers U t) ∧
      (∀ t n, (t, n) ∈ C.active → t ∈ Icc 0 H) ∧
      (∀ᵐ z ∂C.measure 0 H, U z.1 z.2 ≠ Function.leftLim (U z.1) z.2) ∧
      Integrable (fun z => dist (U z.1 z.2) (Function.leftLim (U z.1) z.2)) (C.measure 0 H) := by
  obtain ⟨C, cover, domain⟩ := graphs pos sl bv
  let τ : ℝ → ↥(Icc (0 : ℝ) H) := fun t =>
    ⟨clampAt 0 H t, le_max_left _ _, max_le pos.le (min_le_right _ _)⟩
  have mt : Measurable τ :=
    ((show Continuous (clampAt 0 H) by unfold clampAt; fun_prop).subtype_mk _).measurable
  let d := fun z : Site => dist (U z.1 z.2) (Function.leftLim (U z.1) z.2)
  let g := fun z : Site => d (τ z.1, z.2)
  have mg : Measurable g := by
    have m : Measurable (fun z : Site => (τ z.1, (z.2 : ℝ))) :=
      (mt.comp measurable_fst).prodMk (measurable_subtypeVal.comp measurable_snd)
    exact ((sl.measurable bv).comp m).dist ((sl.measurable_leftLim bv).comp m)
  have agree (z : Site) (hz : z.1 ∈ Icc 0 H) : g z = d z := by
    have e : (τ z.1).val = z.1 := clamp_eq hz
    unfold g
    rw [e]
  have hp : Measurable C.point := measurable_fst.prodMk C.measurable_pos
  have good : ∀ᵐ z ∂C.measure 0 H, z.1 ∈ Icc 0 H ∧ g z ≠ 0 := by
    apply (ae_map_iff hp.aemeasurable
      ((measurable_fst measurableSet_Icc).inter (measurableSet_eq_fun mg measurable_const).compl)).mpr
    filter_upwards [ae_restrict_mem C.measurable] with a ha
    have ht := domain a.1 a.2 ha
    refine ⟨ht, ?_⟩
    change g (C.point a) ≠ 0
    rw [agree (C.point a) ht]
    intro zero
    have same : U a.1 (C.pos a) = Function.leftLim (U a.1) (C.pos a) := dist_eq_zero.mp zero
    refine (cover a.1 ht).mapsTo (show a.2 ∈ {n | (a.1, n) ∈ C.active} from ha) ?_
    apply continuousAt_iff_continuous_left'_right'.mpr
    exact ⟨by simpa only [ContinuousWithinAt, same] using Acoustic.tendsto_left (bv a.1 ht) (C.pos a),
      ((bv a.1 ht).2.1 _).mono Ioi_subset_Ici_self⟩
  refine ⟨C, cover, domain, ?_, ?_⟩
  · filter_upwards [good] with z hz
    exact fun e => hz.2 ((agree z hz.1).trans (dist_eq_zero.mpr e))
  refine Integrable.congr (f := g) ?_ (good.mono fun z hz => agree z hz.1)
  apply (integrable_map_measure mg.aestronglyMeasurable hp.aemeasurable).mpr
  apply (integrable_indicator_iff C.measurable).mp
  change Integrable (C.read g) _
  have mr : Measurable (C.read g) := (mg.comp hp).indicator C.measurable
  have nn (a : ℝ × ℕ) : 0 ≤ C.read g a := indicator_nonneg (fun _ _ => dist_nonneg) _
  refine ⟨mr.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall nn),
    lintegral_prod _ mr.ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_)
    (lintegral_const_lt_top (c := ENNReal.ofReal K) ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [lintegral_count]
  have eq (n : ℕ) : C.read g (t, n) = C.read d (t, n) := by
    by_cases hn : (t, n) ∈ C.active
    · rw [Curves.read, Curves.read, indicator_of_mem hn, indicator_of_mem hn]
      exact agree _ ht
    · rw [Curves.read, Curves.read, indicator_of_notMem hn, indicator_of_notMem hn]
  simp_rw [eq]
  exact Curves.jump_sum_le (cover t ht) (bv t ht) (sl.tv t ht)

end EntropySlice
end PeriodicEuler
end
end
