-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler
open WeakPeriod
namespace LineTest
set_option autoImplicit false

variable {u v ψ : ScalarField} {T : ℝ} {η : ℝ → ℝ}

private def rate (u v ψ : ScalarField) (t : ℝ) :=
  (∫ x in (0:ℝ)..2, weightedTime u ψ t x) + ∫ x in (0:ℝ)..2, weightedSpace v ψ t x

/-- Use Fubini on the rectangle to integrate both terms in space first. -/
private theorem rate_integral (h : Window u v T) (ht : 0 < T)
    (smooth : ContDiff ℝ 1 (Function.uncurry ψ)) :
    IntervalIntegrable (rate u v ψ) volume 0 T ∧
      localIntegral u v ψ T = ∫ r in (0:ℝ)..T, rate u v ψ r := by
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have bt := (integrableOn_mul_derivs h.density smooth).1
  have bx := (integrableOn_mul_derivs h.flux smooth).2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at bt bx
  have it : IntervalIntegrable (fun r => ∫ x in (0:ℝ)..2, weightedTime u ψ r x) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    simp_rw [intervalIntegral.integral_of_le h₂, ← integral_Icc_eq_integral_Ioc]
    exact bt.integral_prod_left
  have ix : IntervalIntegrable (fun r => ∫ x in (0:ℝ)..2, weightedSpace v ψ r x) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    simp_rw [intervalIntegral.integral_of_le h₂, ← integral_Icc_eq_integral_Ioc]
    exact bx.integral_prod_left
  refine ⟨it.add ix, ?_⟩
  unfold rate localIntegral timeTerm
  rw [intervalIntegral.integral_add it ix]
  unfold weightedTime weightedSpace
  congr 1
  simp_rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le h₂,
    ← integral_Icc_eq_integral_Ioc]
  exact (integral_integral_swap bt).symm

private theorem rate_factor (v : ScalarField) (test : LocalTest ψ) (smooth : ContDiff ℝ 1 η)
    {r : ℝ} (slice : IntegrableOn (u r) (Icc 0 2)) :
    rate u v (fun t x => η t * ψ t x) r =
      deriv η r * localPair u ψ r + η r * rate u v ψ r := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 2)).mpr slice
  have hx : Continuous (ψ r) := test.1.continuous.comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (fun x => deriv (fun t => ψ t x) r) :=
    (continuous_time_deriv test.1).comp (continuous_const.prodMk continuous_id)
  have it : IntervalIntegrable (weightedTime u ψ r) volume 0 2 :=
    hi.mul_continuousOn ht.continuousOn
  have dt (x : ℝ) : weightedTime u (fun t y => η t * ψ t y) r x =
      deriv η r * (u r x * ψ r x) + η r * weightedTime u ψ r x := by
    have diff : Differentiable ℝ (fun t => ψ t x) :=
      (test.1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    unfold weightedTime
    rw [deriv_fun_mul (smooth.differentiable one_ne_zero r) (diff r)]
    ring
  have dx (x : ℝ) : weightedSpace v (fun t y => η t * ψ t y) r x =
      η r * weightedSpace v ψ r x := by
    unfold weightedSpace
    rw [deriv_const_mul_field]
    ring
  simp only [rate, dt, dx]
  rw [intervalIntegral.integral_add ((hi.mul_continuousOn hx.continuousOn).const_mul (deriv η r))
    (it.const_mul (η r))]
  simp only [intervalIntegral.integral_const_mul, localPair, mul_add, add_assoc]

/-- Transfer the cutoff derivative to the absolutely continuous scalar pairing. -/
private theorem factor_eq (h : Window u v T) (ht : 0 < T) (test : LocalTest ψ)
    (smooth : ContDiff ℝ 1 η) (zero : η 0 = 0) (last : η T = 0) :
    localIntegral u v (fun t x => η t * ψ t x) T =
      ∫ r in (0:ℝ)..T, η r * (rate u v ψ r - deriv (localPair u ψ) r) := by
  have ac := h.moving ψ test
  have hac : AbsolutelyContinuousOnInterval η 0 T :=
    smooth.contDiffOn.absolutelyContinuousOnInterval
  have product : ContDiff ℝ 1 (Function.uncurry (fun t x => η t * ψ t x)) :=
    (smooth.comp contDiff_fst).mul test.1
  have expand : localIntegral u v (fun t x => η t * ψ t x) T =
      ∫ r in (0:ℝ)..T, deriv η r * localPair u ψ r + η r * rate u v ψ r := by
    rw [(rate_integral h ht product).2]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.le]
    exact fun r hr => rate_factor v test smooth (h.slices r hr)
  have iw := (rate_integral h ht test.1).1.continuousOn_mul hac.continuousOn
  rw [expand, intervalIntegral.integral_add
    (hac.intervalIntegrable_deriv.mul_continuousOn ac.continuousOn) iw]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub iw (ac.intervalIntegrable_deriv.continuousOn_mul hac.continuousOn),
    hac.integral_mul_deriv_eq_deriv_mul ac, zero, last]
  ring

/-- Recover both time traces from the interior law on the spatial interval [0,2]. -/
theorem Window.endpoints (h : Window u v T) (ht : 0 < T) (test : WeakPeriod.LocalTest ψ)
    (law : inner u v ψ T) : inequality u v ψ T := by
  obtain ⟨c⟩ := EntropySlice.TimeCut.exists_cut le_rfl ht.le le_rfl
  obtain ⟨ir, eq⟩ := rate_integral h ht test.1
  have ac := h.moving ψ test
  have lim := c.time_limit le_rfl ht.le le_rfl (ir.sub ac.intervalIntegrable_deriv)
  unfold inequality
  apply sub_nonpos.mp
  rw [eq, ← ac.integral_deriv_eq_sub, ← intervalIntegral.integral_sub ir ac.intervalIntegrable_deriv]
  refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
  obtain ⟨A, _, sub, away⟩ := c.support n
  have zero := away 0 (fun bad => (lt_irrefl _) (sub bad).1)
  have last := away T (fun bad => (lt_irrefl _) (sub bad).2)
  rw [← factor_eq h ht test (c.smooth n) zero last]
  exact law _ (c.smooth n) (fun r => (c.bound n r).1) (c.support n)

end LineTest
end PeriodicEuler
end
end
