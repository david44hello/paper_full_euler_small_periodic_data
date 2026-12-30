-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

private theorem bv_sub {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (f - g) s := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (iSup_le ?_)
  rintro ⟨n, u, hu, us⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := f) (n := n) hu us)
    (eVariationOn.sum_le (f := g) (n := n) hu us))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => edist_vsub_vsub_le (f (u (i + 1))) (g (u (i + 1))) _ _

private theorem abs_integral_unit_le {g : ℝ → ℝ} {b : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ b) : |∫ x in (0 : ℝ)..1, g x| ≤ b := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := g) (a := 0) (b := 1) (C := b) (fun x hx => by
      rw [Real.norm_eq_abs]
      exact h x (by simpa using uIoc_subset_uIcc hx))

-- Integrate the oscillation bound against the second point over one period.
private theorem abs_le_var_add_mean {g : ℝ → ℝ} {b : ℝ} (hp : Function.Periodic g 1)
    (hi : IntervalIntegrable g volume 0 1) (hv : VarLe g b) (x : ℝ) :
    |g x| ≤ b + |∫ y in (0 : ℝ)..1, g y| := by
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have he : g (Int.fract x) = g x := by
    simpa only [Int.fract, mul_one] using hp.sub_int_mul_eq (x := x) ⌊x⌋
  have h : |∫ y in (0 : ℝ)..1, g x - g y| ≤ b := by
    apply abs_integral_unit_le
    intro y hy
    rw [← Real.dist_eq, ← he]
    exact (edist_le_ofReal hv.1).mp ((eVariationOn.edist_le g hx hy).trans hv.2)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    sub_zero, one_smul] at h
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

/-- Theorem 5.5(i). Convergence of the mean fixes the additive constant in the
variation estimate. Integrability on a period follows from bounded variation. -/
theorem exists_entropyLimit_of_varLe_cauchy (U : Flow)
    (hbv : ∀ t ≥ 0, PeriodBV (field U entropy t))
    {m : ℝ} (hmean : Tendsto (fun t => ∫ x in (0 : ℝ)..1, field U entropy t x) atTop (𝓝 m))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t ≥ T, ∀ s ≥ T,
      VarLe (field U entropy t - field U entropy s) ε) :
    ∃ S, EntropyLimit U S := by
  let f := field U entropy
  change ∀ t ≥ 0, PeriodBV (f t) at hbv
  have hi (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable (f t) volume 0 1 :=
    (hbv t ht).2.2.intervalIntegrable (by simp)
  have hC : UniformCauchySeqOn f atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨T, hT⟩ := hc _ (half_pos hε)
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hmean.cauchySeq _ (half_pos hε)
    refine ⟨max 0 (max T M), ?_⟩
    intro t ht s hs x _
    simp only [max_le_iff] at ht hs
    have hit := hi t ht.1
    have his := hi s hs.1
    rw [Real.dist_eq]
    refine (abs_le_var_add_mean ((hbv t ht.1).1.sub (hbv s hs.1).1)
      (hit.sub his) (hT t ht.2.1 s hs.2.1) x).trans_lt ?_
    simp only [Pi.sub_apply, intervalIntegral.integral_sub hit his, ← Real.dist_eq]
    exact (add_lt_add_of_le_of_lt le_rfl (hM t ht.2.2 s hs.2.2)).trans_eq (add_halves ε)
  choose S hS using fun x : ℝ => cauchySeq_tendsto_of_complete (hC.cauchySeq (mem_univ x))
  have hu : TendstoUniformly f S atTop :=
    tendstoUniformlyOn_univ.mp (hC.tendstoUniformlyOn_of_tendsto fun x _ => hS x)
  -- Fix the first time and pass to the limit in the second by lower semicontinuity.
  have hv (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop, VarLe (f t - S) ε := by
    obtain ⟨T, hT⟩ := hc ε hε
    filter_upwards [eventually_ge_atTop T] with t ht
    refine ⟨hε.le, le_of_not_gt fun h => ?_⟩
    have hl := eVariationOn.lowerSemicontinuous_aux (F := fun s => f t - f s)
      (fun x _ => tendsto_const_nhds.sub (hS x)) h
    obtain ⟨s, hs, hlt⟩ := ((eventually_ge_atTop T).and hl).exists
    exact hlt.not_ge (hT t ht s hs).2
  refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact tendsto_nhds_unique_of_eventuallyEq (hS (x + 1)) (hS x)
      ((eventually_ge_atTop 0).mono fun t ht => (hbv t ht).1 x)
  · intro x
    apply continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Ici
    intro u h
    obtain ⟨t, ht, hu'⟩ := ((eventually_ge_atTop 0).and (hu u h)).exists
    exact ⟨univ, univ_mem, f t, (hbv t ht).2.1 x, fun y _ => hu' y⟩
  · obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop 0).and (hv 1 one_pos)).exists
    have hd : BoundedVariationOn (f t - S) (Icc 0 1) :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
    simpa only [sub_sub_cancel] using bv_sub (hbv t ht).2.2 hd
  · intro ε hε
    filter_upwards [hv ε hε, Metric.tendstoUniformly_iff.mp hu ε hε] with t ht h
    refine ⟨ht, (le_abs_self _).trans (abs_integral_unit_le fun x _ => ?_)⟩
    rw [abs_abs, ← Real.dist_eq, dist_comm]
    exact (h x).le

end PeriodicEuler
end
end
