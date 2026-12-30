-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTransfer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open FrontConvergence

private theorem norm_segment_le (f : Profile) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ z in a..b, f z‖ ≤ ∫ z in a..b, ‖f z‖ := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact norm_integral_le_integral_norm _

theorem tendsto_right_average {u : Profile}
    (hi : ∀ a b, IntervalIntegrable u volume a b)
    (p : ℝ) (hp : ContinuousWithinAt u (Ici p) p) :
    Tendsto (fun h : ℝ => h⁻¹ • (∫ z in p..p+h, u z))
      (𝓝[>] 0) (𝓝 (u p)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hd, hnear⟩ :=
    Metric.continuousWithinAt_iff.mp hp (ε / 2) (half_pos hε)
  have ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin, ev] with h hh hδ
  change 0 < h at hh
  have hph : p ≤ p+h := le_add_of_nonneg_right hh.le
  have hc : IntervalIntegrable (fun _ : ℝ => u p) volume p (p+h) :=
    intervalIntegrable_const
  have he : ‖∫ z in p..p+h, u z - u p‖ ≤ h * (ε / 2) := by
    calc
      _ ≤ ∫ z in p..p+h, ‖u z - u p‖ :=
        norm_segment_le (fun z => u z - u p) hph
      _ ≤ ∫ _z in p..p+h, ε / 2 := by
        refine intervalIntegral.integral_mono_on hph
          ((hi p (p+h)).sub hc).norm intervalIntegrable_const ?_
        intro z hz
        rw [← dist_eq_norm]
        apply le_of_lt
        apply hnear
        · exact hz.1
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
          linarith [hz.2]
      _ = _ := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  have heq : (∫ z in p..p+h, u z - u p) =
      (∫ z in p..p+h, u z) - h • u p := by
    rw [intervalIntegral.integral_sub (hi p (p+h)) hc,
      intervalIntegral.integral_const, add_sub_cancel_left]
  calc
    dist (h⁻¹ • (∫ z in p..p+h, u z)) (u p) =
        ‖h⁻¹ • (∫ z in p..p+h, u z - u p)‖ := by
      rw [heq, smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
        dist_eq_norm]
    _ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
      exact (inv_mul_le_iff₀ hh).mpr he
    _ < ε := half_lt_self hε

private theorem right_integral_difference {u : Profile}
    (hi : ∀ a b, IntervalIntegrable u volume a b)
    {x y h : ℝ}
    (hs : IntervalIntegrable (fun z => u (z+h)) volume x y) :
    (∫ z in y..y+h, u z) - (∫ z in x..x+h, u z) =
      ∫ z in x..y, u (z+h) - u z := by
  rw [intervalIntegral.integral_sub hs (hi x y),
    intervalIntegral.integral_comp_add_right]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi x y) (hi y (y+h))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi x (x+h)) (hi (x+h) (y+h))
  rw [sub_eq_sub_iff_add_eq_add]
  exact (add_comm _ _).trans (h₁.trans (h₂.symm.trans (add_comm _ _)))

private theorem right_average_distance {u : Profile} {x y K h : ℝ}
    (hi : ∀ a b, IntervalIntegrable u volume a b)
    (hs : IntervalIntegrable (fun z => u (z+h)) volume x y)
    (le : x ≤ y) (hh : 0 < h)
    (hlip : gap x y (fun z => u (z+h)) u ≤ K*h) :
    dist (h⁻¹ • (∫ z in y..y+h, u z))
      (h⁻¹ • (∫ z in x..x+h, u z)) ≤ K := by
  rw [dist_eq_norm, ← smul_sub, right_integral_difference hi hs,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  apply (inv_mul_le_iff₀ hh).mpr
  calc
    ‖∫ z in x..y, u (z+h) - u z‖ ≤ ∫ z in x..y, ‖u (z+h) - u z‖ :=
      norm_segment_le (fun z => u (z+h) - u z) le
    _ = gap x y (fun z => u (z+h)) u := by
      simp only [gap, dist_eq_norm]
    _ ≤ K*h := hlip
    _ = h*K := mul_comm _ _

/-- A local translation bound on all enlarging intervals controls
pointwise differences between the two right traces. -/
theorem difference_of_shifts {u : Profile} {x y K : ℝ}
    (bv : BoundedVariationOn u univ)
    (right : ∀ x, ContinuousWithinAt u (Ici x) x) (le : x ≤ y)
    (lip : ∀ᶠ h in 𝓝[>] (0:ℝ), gap x y (fun z => u (z+h)) u ≤ K*h) :
    dist (u y) (u x) ≤ K := by
  have hi (a b : ℝ) : IntervalIntegrable u volume a b := by
    exact bv.intervalIntegrable (subset_univ _)
  have hy := tendsto_right_average hi y (right y)
  have hx := tendsto_right_average hi x (right x)
  refine le_of_tendsto (hy.dist hx) ?_
  filter_upwards [lip, self_mem_nhdsWithin] with h hlip hh
  have hs : IntervalIntegrable (fun z => u (z+h)) volume x y := by
    simpa only [add_sub_cancel_right] using (hi (x+h) (y+h)).comp_add_right h
  exact right_average_distance hi hs le hh hlip

end PeriodicEuler
end
end
