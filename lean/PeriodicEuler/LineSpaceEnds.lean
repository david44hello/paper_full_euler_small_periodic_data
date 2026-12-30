-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PeriodicEuler
open WeakPeriod
namespace LineTest
set_option autoImplicit false

variable {u v ψ : ScalarField} {T : ℝ}

private theorem interior_ae :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 2), x ∈ Ioo (0 : ℝ) 2 := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

/-- Both boundary pairings and the time term have a fixed integrable
factor in space. -/
private theorem Cut.integral_limit (c : Cut) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 2)) :
    Tendsto (fun n => ∫ x in (0 : ℝ)..2, c.η n x * f x) atTop
      (𝓝 (∫ x in (0 : ℝ)..2, f x)) := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← integral_Icc_eq_integral_Ioc]
  refine tendsto_integral_of_dominated_convergence _ ?_ hf.integrable.norm ?_ ?_
  · exact fun n => (c.smooth n).continuous.aestronglyMeasurable.mul hf.1
  · intro n
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (c.range n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (c.range n x).2
  · filter_upwards [interior_ae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [c.fixed x hx] with n hn
    rw [hn.eq_of_nhds, one_mul]

private theorem Cut.pair_limit (c : Cut) (test : LocalTest ψ) {t : ℝ}
    (hi : IntegrableOn (u t) (Icc 0 2)) :
    Tendsto (fun n => localPair u (fun r x => c.η n x * ψ r x) t) atTop
      (𝓝 (localPair u ψ t)) := by
  have hx : ContDiff ℝ 1 (ψ t) := test.1.comp (contDiff_const.prodMk contDiff_id)
  have eq (n : ℕ) (x : ℝ) : u t x * (c.η n x * ψ t x) = c.η n x * (u t x * ψ t x) :=
    mul_left_comm _ _ _
  simp_rw [localPair, eq]
  exact c.integral_limit (hi.mul_continuousOn hx.continuous.continuousOn isCompact_Icc)

private theorem Cut.time_limit (c : Cut) (test : LocalTest ψ) (ht : 0 < T)
    (hi : IntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 2)) :
    Tendsto (fun n => ∫ x in (0 : ℝ)..2, timeTerm u (fun t y => c.η n y * ψ t y) T x)
      atTop (𝓝 (∫ x in (0 : ℝ)..2, timeTerm u ψ T x)) := by
  have eq (n : ℕ) (x : ℝ) :
      timeTerm u (fun t y => c.η n y * ψ t y) T x = c.η n x * timeTerm u ψ T x := by
    have hd : Differentiable ℝ (fun r => ψ r x) :=
      (test.1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    unfold timeTerm
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [deriv_const_mul (c.η n x) (hd t), mul_left_comm]
  simp_rw [eq]
  exact c.integral_limit ((intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (0 : ℝ) ≤ 2)).mp (timeTerm_intervalIntegrable ht.le hi test.1))

/-- The two zero traces give the distance factor in the cutoff bound. -/
private theorem Cut.deriv_bound (c : Cut) (test : LocalTest ψ) (ht : 0 < T) :
    ∃ M : ℝ, ∀ n, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 2,
      ‖deriv (fun y => c.η n y * ψ t y) x‖ ≤ M := by
  have rect : IsCompact (Icc 0 T ×ˢ Icc (0 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := rect.exists_bound_of_continuousOn (continuous_space_deriv test.1).continuousOn
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD (0, 0) ⟨⟨le_rfl, ht.le⟩, le_rfl, by norm_num⟩)
  obtain ⟨C, hC⟩ := c.bound
  refine ⟨D * C + D, ?_⟩
  intro n t htime x hx
  have hd : Differentiable ℝ (ψ t) :=
    (test.1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have slope (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 2) : ‖deriv (ψ t) y‖ ≤ D :=
    hD (t, y) ⟨htime, hy⟩
  have diff (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 2) : ‖ψ t x - ψ t a‖ ≤ D * ‖x - a‖ :=
    (convex_Icc (0 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le (fun y _ => hd y) slope ha hx
  have near : ‖ψ t x‖ ≤ D * min x (2 - x) := by
    rw [mul_min_of_nonneg _ _ hD₀]
    apply le_min
    · simpa only [(test.2 t).1, sub_zero, Real.norm_of_nonneg hx.1] using
        diff 0 (left_mem_Icc.mpr (by norm_num))
    · have right := diff 2 (right_mem_Icc.mpr (by norm_num))
      rw [(test.2 t).2, sub_zero, Real.norm_eq_abs (x - 2), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hx.2)] at right
      exact right
  rw [deriv_fun_mul ((c.smooth n).differentiable one_ne_zero x) (hd x)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left near (norm_nonneg _)).trans ?_
    rw [Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC n x hx) hD₀
  · rw [norm_mul, Real.norm_of_nonneg (c.range n x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (c.range n x).2).trans (slope x hx)

private theorem space_eq (ht : 0 < T)
    (hi : IntegrableOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 2))
    (smooth : ContDiff ℝ 1 (Function.uncurry ψ)) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..2, v t x * deriv (ψ t) x) =
      ∫ z in Icc 0 T ×ˢ Icc (0 : ℝ) 2, v z.1 z.2 * deriv (ψ z.1) z.2 := by
  have hw := (integrableOn_mul_derivs hi smooth).2
  simp_rw [intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
  rw [Measure.volume_eq_prod] at hw ⊢
  exact (setIntegral_prod _ hw).symm

private theorem Cut.space_limit (c : Cut) (test : LocalTest ψ) (ht : 0 < T)
    (hi : IntegrableOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 2)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..2,
      v t x * deriv (fun y => c.η n y * ψ t y) x) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..2, v t x * deriv (ψ t) x)) := by
  have smooth (n : ℕ) : ContDiff ℝ 1 (Function.uncurry (fun t x => c.η n x * ψ t x)) :=
    ((c.smooth n).comp contDiff_snd).mul test.1
  simp_rw [space_eq ht hi (smooth _), space_eq ht hi test.1]
  obtain ⟨M, bound⟩ := c.deriv_bound test ht
  refine tendsto_integral_of_dominated_convergence _ ?_ (hi.integrable.norm.mul_const M) ?_ ?_
  · exact fun n => (integrableOn_mul_derivs hi (smooth n)).2.1
  · intro n
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound n z.1 hz.1 z.2 hz.2) (norm_nonneg _)
  · have interior : ∀ᵐ z ∂volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 2), z.2 ∈ Ioo (0 : ℝ) 2 := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Measure.quasiMeasurePreserving_snd.ae interior_ae
    filter_upwards [interior] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [c.fixed z.2 hz] with n hn
    have eq : (fun y => c.η n y * ψ z.1 y) =ᶠ[𝓝 z.2] ψ z.1 := by
      filter_upwards [hn] with y hy
      rw [hy, one_mul]
    rw [eq.deriv_eq]

/-- Remove spatial cutoffs for a test vanishing at both ends of the window. -/
theorem Window.spatial {u v ψ : ScalarField} {T : ℝ} (h : Window u v T) (ht : 0 < T)
    (test : WeakPeriod.LocalTest ψ) (c : Cut)
    (law : ∀ n, inequality u v (fun t x => c.η n x * ψ t x) T) :
    inequality u v ψ T := by
  have pair (t : ℝ) (htime : t ∈ Icc 0 T) := c.pair_limit test (h.slices t htime)
  exact le_of_tendsto_of_tendsto'
    ((c.time_limit test ht h.density).add (c.space_limit test ht h.flux))
    ((pair T (right_mem_Icc.mpr ht.le)).sub (pair 0 (left_mem_Icc.mpr ht.le))) law

end LineTest
end PeriodicEuler
end
end
