-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Rectangle

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace RectBV
set_option autoImplicit false

/-- For a spatial profile held fixed on a time interval, pairing with the time
derivative of a test gives the difference of its endpoint pairings. -/
theorem frozen_pair {a b : ℝ} (ab : a ≤ b) (u : ℝ → ℝ)
    (hu : IntegrableOn u (Icc (0:ℝ) 2)) (ψ : ScalarField)
    (smooth : ContDiff ℝ 1 (Function.uncurry ψ)) :
    IntervalIntegrable (fun t => ∫ x in (0:ℝ)..2, u x * deriv (fun r => ψ r x) t) volume a b ∧
      (∫ t in a..b, ∫ x in (0:ℝ)..2, u x * deriv (fun r => ψ r x) t) =
        (∫ x in (0:ℝ)..2, u x * ψ b x) - (∫ x in (0:ℝ)..2, u x * ψ a x) := by
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have frozen : IntegrableOn (fun z : ℝ × ℝ => u z.2) (Icc a b ×ˢ Icc (0:ℝ) 2) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have one : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc a b)) := integrable_const _
    simpa only [one_mul] using one.mul_prod hu
  have joint := frozen.mul_continuousOn (WeakPeriod.continuous_time_deriv smooth).continuousOn
    (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at joint
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le ab).mpr
    simp_rw [intervalIntegral.integral_of_le h₂, ← integral_Icc_eq_integral_Ioc]
    exact joint.integral_prod_left
  have endpoint (t : ℝ) : IntervalIntegrable (fun x => u x * ψ t x) volume 0 2 := by
    have hx : Continuous (ψ t) := smooth.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr hu).mul_continuousOn hx.continuousOn
  calc
    _ = ∫ x in (0:ℝ)..2, ∫ t in a..b, u x * deriv (fun r => ψ r x) t := by
      simp_rw [intervalIntegral.integral_of_le ab, intervalIntegral.integral_of_le h₂,
        ← integral_Icc_eq_integral_Ioc]
      exact integral_integral_swap joint
    _ = ∫ x in (0:ℝ)..2, u x * ψ b x - u x * ψ a x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      have ht : ContDiff ℝ 1 (fun t => ψ t x) := smooth.comp (contDiff_id.prodMk contDiff_const)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
        (fun t _ => ht.differentiable one_ne_zero t)
        ((ht.continuous_deriv le_rfl).intervalIntegrable _ _), mul_sub]
    _ = _ := intervalIntegral.integral_sub (endpoint b) (endpoint a)

end RectBV
end PeriodicEuler
end
end
