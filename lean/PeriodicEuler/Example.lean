-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasExample
public import PeriodicEuler.Contact

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace PeriodicEuler

/-- A periodic entropy oscillation with no velocity or pressure jump. -/
def contactProfile (a : ℝ) : Profile := fun x => (0, exp (-1), a * sin (2 * π * x))

theorem contactProfile_periodic (a : ℝ) : Function.Periodic (contactProfile a) 1 := by
  intro x
  simp [contactProfile, mul_add, sin_add_two_pi]

theorem contactProfile_nonconstant {a : ℝ} (ha : 0 < a) : contactProfile a (1/4) ≠ contactProfile a 0 := by
  intro h
  have := congrArg entropy h
  change a * sin (2 * π * (1/4)) = a * sin (2 * π * 0) at this
  rw [show 2 * π * (1/4) = π / 2 by ring, sin_pi_div_two, mul_zero, sin_zero, mul_zero, mul_one] at this
  exact ha.ne' this

theorem contactProfile_small {a : ℝ} (ha : 0 ≤ a) :
    Small expGasBase (contactProfile a) (a * (2 * π)) := by
  have hπ : 0 < 2 * π := by positivity
  have hm : 0 ≤ a * (2 * π) := mul_nonneg ha hπ.le
  have hl : LipschitzWith ⟨a * (2 * π),hm⟩ (contactProfile a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [contactProfile, Prod.dist_eq, dist_self, max_eq_right (mul_nonneg ha (abs_nonneg _)),
      Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ha]
    have h := Real.abs_sin_sub_sin_le (2 * π * x) (2 * π * y)
    rw [← mul_sub, abs_mul, abs_of_pos hπ] at h
    exact (mul_le_mul_of_nonneg_left h ha).trans_eq (mul_assoc _ _ _).symm
  have hvar : eVariationOn (contactProfile a) (Icc 0 1) ≤ ENNReal.ofReal (a * (2 * π)) := by
    have h := hl.lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_id (Icc (0 : ℝ) 1))
    simpa [Function.comp_def, eVariationOn_id_Icc, ENNReal.ofReal_eq_coe_nnreal hm] using! h
  refine ⟨⟨contactProfile_periodic a, fun x => hl.continuous.continuousWithinAt,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar⟩, ?_, hm,hvar⟩
  intro x
  simp only [expGasBase, contactProfile, Prod.dist_eq, dist_self, max_eq_right (mul_nonneg ha (abs_nonneg _)),
    Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left ((abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])) ha

theorem contactProfile_solution {a : ℝ} (ha : 0 ≤ a) :
    GlobalBound expGas (contactProfile a) (fun _ => contactProfile a) (a * (2 * π)) ∧
      LongTime (fun _ => contactProfile a) 1 := by
  have hs := contactProfile_small ha
  have hv : ∀ x, velocity (contactProfile a x) = 0 := fun _ => rfl
  have hp : ∀ x, pressure (contactProfile a x) = exp (-1) := fun _ => rfl
  refine ⟨stationary_global (contact_solution hs.1 hv hp ?_ ?_ ?_) hs.2.2,
          contact_long hs.1 hv hp zero_le_one⟩
  · intro x
    exact (expGas_regular_of_pressure (z := contactProfile a x)
      ⟨exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)⟩).at_base
  · change IntegrableOn (fun _ : ℝ => -log (exp (-1))) (Icc 0 1)
    exact integrableOn_const
  · apply Continuous.integrableOn_Icc
    simp only [Function.comp_def, Gas.energyAt, Gas.volumeAt, expGas, contactProfile,
      entropy, velocity, pressure]
    fun_prop

end PeriodicEuler
end
end
