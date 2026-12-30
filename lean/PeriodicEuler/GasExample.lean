-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Constant

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

/-- A separable internal energy with pressure independent of entropy. -/
def expGas : Gas where
  energy z := Real.exp (-z.1) + Real.exp z.2
  vol z := -Real.log z.1

/-- The state with zero velocity, unit specific volume and zero entropy. -/
def expGasBase : State := (0, Real.exp (-1), 0)

theorem expGas_base_volume : expGas.volumeAt expGasBase = 1 := by
  change -Real.log (Real.exp (-1)) = 1
  rw [Real.log_exp, neg_neg]

theorem expGas_strictConvexOn : StrictConvexOn ℝ univ expGas.energy := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨v, S⟩ _ ⟨w, T⟩ _ hne a b ha hb hab
  change Real.exp (-(a • v + b • w)) + Real.exp (a • S + b • T) <
    a • (Real.exp (-v) + Real.exp S) + b • (Real.exp (-w) + Real.exp T)
  rw [neg_add, ← smul_neg, ← smul_neg, smul_add, smul_add, add_add_add_comm]
  -- At least one coordinate gives a strict inequality.
  by_cases hv : v = w
  · have hST : S ≠ T := fun h => hne (Prod.ext hv h)
    exact add_lt_add_of_le_of_lt
      (convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab)
      (strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hST ha hb hab)
  · have hneg : -v ≠ -w := fun h => hv (neg_inj.mp h)
    exact add_lt_add_of_lt_of_le
      (strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hneg ha hb hab)
      (convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab)

private theorem hasDerivAt_exp_neg (v : ℝ) :
    HasDerivAt (fun w => Real.exp (-w)) (-Real.exp (-v)) v := by
  simpa only [mul_neg_one] using (hasDerivAt_neg' v).exp

theorem expGas_temperature (v S : ℝ) :
    deriv (fun s => expGas.energy (v, s)) S = Real.exp S := by
  change deriv (fun s => Real.exp (-v) + Real.exp s) S = Real.exp S
  rw [deriv_const_add, Real.deriv_exp]

theorem expGas_pressure (v S : ℝ) : expGas.p v S = Real.exp (-v) := by
  change -deriv (fun w => Real.exp (-w) + Real.exp S) v = Real.exp (-v)
  rw [deriv_add_const, (hasDerivAt_exp_neg v).deriv, neg_neg]

theorem expGas_pressure_deriv (S : ℝ) :
    deriv (fun v => expGas.p v S) = fun v => -Real.exp (-v) := by
  simp only [expGas_pressure]
  exact funext fun v => (hasDerivAt_exp_neg v).deriv

theorem expGas_pressure_deriv_deriv (v S : ℝ) :
    deriv (deriv (fun w => expGas.p w S)) v = Real.exp (-v) := by
  rw [expGas_pressure_deriv]
  exact (hasDerivAt_exp_neg v).neg.deriv.trans (neg_neg _)

/-- The inverse pressure chart has positive volume throughout the strip 0 < p < 1. -/
theorem expGas_regular_of_pressure {z : State} (hp : pressure z ∈ Ioo (0 : ℝ) 1) :
    expGas.Regular z := by
  refine ⟨neg_pos.mpr (Real.log_neg hp.1 hp.2), ?_, ?_⟩
  · refine ⟨univ, isOpen_univ, mem_univ _, ?_, expGas_strictConvexOn, ?_, ?_⟩
    · exact (contDiff_fst.neg.exp.add contDiff_snd.exp).contDiffOn
    · rintro ⟨v, S⟩ _
      rw [expGas_temperature, expGas_pressure_deriv_deriv, expGas_pressure_deriv]
      exact ⟨Real.exp_pos _, neg_lt_zero.mpr (Real.exp_pos _), Real.exp_pos _⟩
    · have hnear : ∀ᶠ y in 𝓝 (pressure z, entropy z), y.1 ∈ Ioo (0 : ℝ) 1 :=
        continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp)
      filter_upwards [hnear] with y hy
      refine ⟨mem_univ _, neg_pos.mpr (Real.log_neg hy.1 hy.2), ?_⟩
      rw [expGas_pressure]
      change Real.exp (- -Real.log y.1) = y.1
      rw [neg_neg, Real.exp_log hy.1]
  · exact (continuousAt_fst.log hp.1.ne').neg

theorem expGas_regular : expGas.Regular expGasBase :=
  expGas_regular_of_pressure ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr neg_one_lt_zero⟩

theorem expGas_constant_solution :
    GlobalBound expGas (fun _ => expGasBase) (fun _ _ => expGasBase) 0 :=
  constant_solution expGas_regular.at_base

end PeriodicEuler
end
end
