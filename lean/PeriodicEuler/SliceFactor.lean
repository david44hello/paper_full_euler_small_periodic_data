-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SliceAction

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace EntropySlice

variable {H : ℝ} {u v φ : ScalarField} {η : ℝ → ℝ}

/-- Multiplying by a C¹ time factor preserves periodic tests. -/
theorem factor_test (test : Test φ) (smooth : ContDiff ℝ 1 η) :
    Test (fun r x => η r * φ r x) := by
  refine ⟨(smooth.comp contDiff_fst).mul test.1, ?_⟩
  intro r x
  exact congrArg (η r * ·) (test.2 r x)

/-- Only the time derivative contributes a term involving the derivative of the factor. -/
private theorem weakRate_factor (v : ScalarField) (test : Test φ) (smooth : ContDiff ℝ 1 η)
    {r : ℝ} (slice : IntegrableOn (u r) (Icc 0 1)) :
    weakRate u v (fun t x => η t * φ t x) r =
      deriv η r * pairing u φ r + η r * weakRate u v φ r := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr slice
  have hx : Continuous (φ r) := test.1.continuous.comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (fun x => deriv (fun t => φ t x) r) :=
    (WeakPeriod.continuous_time_deriv test.1).comp (continuous_const.prodMk continuous_id)
  have it : IntervalIntegrable (weightedTime u φ r) volume 0 1 :=
    hi.mul_continuousOn ht.continuousOn
  have dt (x : ℝ) : weightedTime u (fun t y => η t * φ t y) r x =
      deriv η r * (u r x * φ r x) + η r * weightedTime u φ r x := by
    have diff : Differentiable ℝ (fun t => φ t x) :=
      (test.1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    unfold weightedTime
    rw [deriv_fun_mul (smooth.differentiable one_ne_zero r) (diff r)]
    ring
  have dx (x : ℝ) : weightedSpace v (fun t y => η t * φ t y) r x =
      η r * weightedSpace v φ r x := by
    unfold weightedSpace
    rw [deriv_const_mul_field]
    ring
  simp only [weakRate, dt, dx]
  rw [intervalIntegral.integral_add ((hi.mul_continuousOn hx.continuousOn).const_mul (deriv η r))
    (it.const_mul (η r))]
  simp only [intervalIntegral.integral_const_mul, pairing, mul_add, add_assoc]

/-- Integration by parts moves the derivative of a time factor vanishing at both
endpoints onto the absolutely continuous pairing. -/
theorem factor_eq (pos : 0 < H) (hu : Box u H) (hv : Box v H)
    (slices : ∀ r ∈ Icc 0 H, IntegrableOn (u r) (Icc 0 1)) (test : Test φ)
    (ac : AbsolutelyContinuousOnInterval (pairing u φ) 0 H)
    (smooth : ContDiff ℝ 1 η) (zero : η 0 = 0) (last : η H = 0) :
    -weakIntegral u v (fun r x => η r * φ r x) H =
      ∫ r in (0:ℝ)..H, η r * actionRate u v φ r := by
  have hac : AbsolutelyContinuousOnInterval η 0 H :=
    smooth.contDiffOn.absolutelyContinuousOnInterval
  have expand : weakIntegral u v (fun r x => η r * φ r x) H =
      ∫ r in (0:ℝ)..H, deriv η r * pairing u φ r + η r * weakRate u v φ r := by
    rw [weakIntegral_eq pos hu hv (factor_test test smooth)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pos.le]
    exact fun r hr => weakRate_factor v test smooth (slices r hr)
  have iw := (weakRate_integrable pos hu hv test).continuousOn_mul hac.continuousOn
  rw [expand, intervalIntegral.integral_add
    (hac.intervalIntegrable_deriv.mul_continuousOn ac.continuousOn) iw]
  simp only [actionRate, mul_sub]
  rw [intervalIntegral.integral_sub (ac.intervalIntegrable_deriv.continuousOn_mul hac.continuousOn) iw,
    hac.integral_mul_deriv_eq_deriv_mul ac, zero, last]
  ring

end EntropySlice
end PeriodicEuler
end
end
