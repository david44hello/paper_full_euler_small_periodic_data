-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
open FrontConvergence

variable {U : Flow} {H K : ℝ}

private theorem slice_intervalIntegrable {u : Profile} (hu : PeriodBV u) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  hu.1.intervalIntegrable₀ one_ne_zero
    (hu.2.2.intervalIntegrable (by rw [uIcc_of_le zero_le_one])) a b

/-- Each fixed spatial interval meets only finitely many periods. -/
private theorem Slab.continuous_integral_of_le (sl : Slab U H K)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun t : ↥(Icc (0 : ℝ) H) => ∫ x in a..b, U t x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (b - a)
  refine (LipschitzWith.of_dist_le' (K := (N : ℝ) * K) ?_).continuous
  intro s t
  have hs := bv s s.property
  have ht := bv t t.property
  have gap_le : gap 0 1 (U s) (U t) ≤ K * dist s t := by
    change gap 0 1 (U s) (U t) ≤ K * dist (s : ℝ) (t : ℝ)
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact sl.time s t s.property.1 h t.property.2
    · rw [gap_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact sl.time t s t.property.1 h s.property.2
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (slice_intervalIntegrable hs a b)
    (slice_intervalIntegrable ht a b), mul_assoc]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  have h := (gap_periods hs ht hab hN).trans (mul_le_mul_of_nonneg_left gap_le (Nat.cast_nonneg N))
  simpa only [gap, dist_eq_norm] using h

/-- The spatial primitive is continuous in time for fixed endpoint and continuous
in the endpoint for fixed time. These two facts give joint Borel measurability. -/
private theorem Slab.measurable_primitive (sl : Slab U H K)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) :
    Measurable (fun p : ↥(Icc (0 : ℝ) H) × ℝ => ∫ x in (0 : ℝ)..p.2, U p.1 x) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ↥(Icc (0 : ℝ) H)) (y : ℝ) => ∫ x in (0 : ℝ)..y, U t x) ?_ ?_
  · intro y
    rcases le_total 0 y with h | h
    · exact sl.continuous_integral_of_le bv h
    · simp only [intervalIntegral.integral_symm y 0]
      exact (sl.continuous_integral_of_le bv h).neg
  · intro t
    exact (intervalIntegral.continuous_primitive
      (slice_intervalIntegrable (bv t t.property)) 0).measurable

/-- The right spatial averages of a slice converge at every point, including jumps. -/
private theorem tendsto_slice_slope {u : Profile} (hu : PeriodBV u) (x : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ • ((∫ y in (0 : ℝ)..x+h, u y) - ∫ y in (0 : ℝ)..x, u y))
      (𝓝[>] 0) (𝓝 (u x)) := by
  have hm : StronglyMeasurableAtFilter u (𝓝[>] x) :=
    ⟨Ioc x (x+1), Ioc_mem_nhdsGT (lt_add_one x),
      (slice_intervalIntegrable hu x (x+1)).1.aestronglyMeasurable⟩
  have hd : HasDerivWithinAt (fun z => ∫ y in (0 : ℝ)..z, u y) (u x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right (slice_intervalIntegrable hu 0 x)
      hm ((hu.2.1 x).mono Ioi_subset_Ici_self)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  have shift : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝[>] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [add_zero, id_eq] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).const_add x
    · filter_upwards [self_mem_nhdsWithin] with h hh using lt_add_of_pos_right x hh
  simpa only [Function.comp_def, slope_def_module, add_sub_cancel_left] using hd.comp shift

/-- Joint Borel measurability of the right-continuous representative on the
closed time window and the whole spatial covering line. -/
theorem Slab.measurable (sl : Slab U H K) (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) :
    Measurable (fun p : ↥(Icc (0 : ℝ) H) × ℝ => U p.1 p.2) := by
  let F := fun p : ↥(Icc (0 : ℝ) H) × ℝ => ∫ x in (0 : ℝ)..p.2, U p.1 x
  have hF : Measurable F := sl.measurable_primitive bv
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
    (f := fun h p => h⁻¹ • (F (p.1, p.2 + h) - F p)) ?_ ?_
  · intro h
    exact ((hF.comp (measurable_fst.prodMk (measurable_snd.add_const h))).sub hF).const_smul h⁻¹
  · exact tendsto_pi_nhds.mpr fun p => tendsto_slice_slope (bv p.1 p.1.property) p.2

/-- The left trace is the pointwise limit of spatial translates of the same
representative. Periodicity supplies the trace across every seam. -/
theorem Slab.measurable_leftLim (sl : Slab U H K) (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) :
    Measurable (fun p : ↥(Icc (0 : ℝ) H) × ℝ => Function.leftLim (U p.1) p.2) := by
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
    (f := fun h p => U p.1 (p.2 - h)) ?_ ?_
  · intro h
    exact (sl.measurable bv).comp (measurable_fst.prodMk (measurable_snd.sub_const h))
  · refine tendsto_pi_nhds.mpr fun p => ?_
    have shift : Tendsto (fun h : ℝ => p.2 - h) (𝓝[>] 0) (𝓝[<] p.2) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [sub_zero, id_eq] using
          (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).const_sub p.2
      · filter_upwards [self_mem_nhdsWithin] with h hh using sub_lt_self p.2 hh
    exact (Acoustic.tendsto_left (bv p.1 p.1.property) p.2).comp shift

end PeriodicEuler
end
end
