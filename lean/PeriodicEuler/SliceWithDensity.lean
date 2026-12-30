-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped ENNReal

theorem integrate_spatial_normal {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → ℝ} (ma : Measurable a) (pa : ∀ᵐ z ∂μ, 0 < a z)
    (ib : Integrable b μ) (eq : ∀ᵐ z ∂μ, a z * c z = b z) :
    Integrable c (μ.withDensity (fun z => ENNReal.ofReal (a z))) ∧
    (∫ z, c z ∂μ.withDensity (fun z => ENNReal.ofReal (a z))) = ∫ z, b z ∂μ := by
  have hm : Measurable (fun z => ENNReal.ofReal (a z)) :=
    ma.ennreal_ofReal
  have hf : ∀ᵐ z ∂μ, ENNReal.ofReal (a z) < ∞ :=
    Eventually.of_forall fun z => by simp
  have hn : ∀ᵐ z ∂μ, ENNReal.ofReal (a z) ≠ ∞ :=
    hf.mono fun _ h => h.ne
  have hc : AEStronglyMeasurable c μ := by
    refine (ib.aemeasurable.div ma.aemeasurable).aestronglyMeasurable.congr ?_
    filter_upwards [pa, eq] with z hz he
    change b z / a z = c z
    exact (div_eq_iff hz.ne').2 (by rw [mul_comm, he])
  have heq : (fun z => (ENNReal.ofReal (a z)).toReal • c z) =ᵐ[μ] b := by
    filter_upwards [pa, eq] with z hz he
    simpa only [ENNReal.toReal_ofReal hz.le, smul_eq_mul] using he
  have hi : Integrable (fun z => c z * (ENNReal.ofReal (a z)).toReal) μ := by
    refine ib.congr ?_
    filter_upwards [pa, eq] with z hz he
    rw [ENNReal.toReal_ofReal hz.le, mul_comm, he]
  constructor
  · rw [integrable_withDensity_iff] <;>
      assumption
  · rw [integral_withDensity_eq_integral_toReal_smul] <;>
      first | exact integral_congr_ae heq | assumption

end PeriodicEuler
end
end
