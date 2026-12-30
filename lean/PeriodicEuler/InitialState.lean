-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.EnergyChart
public import PeriodicEuler.RightData

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace PeriodicEuler

/-- Start with an energy and a base specific volume, velocity and entropy.
After the pressure chart is constructed, the Cauchy and planar BV inputs
give the global theorem for arbitrary positive mass periods. The initial
profile may be given with any point values satisfying the bounds. -/
theorem globalFromEnergy (e : ℝ × ℝ → ℝ) (v u S : ℝ) (hv : 0 < v)
    (V : Set (ℝ × ℝ)) (hV : IsOpen V) (ha : (v,S) ∈ V)
    (he : ContDiffOn ℝ ∞ e V) (hc : StrictConvexOn ℝ V e)
    (hsign : ∀ z ∈ V, 0 < deriv (fun s => e (z.1,s)) z.2 ∧
      deriv (fun w => -deriv (fun x => e (x,z.2)) w) z.1 < 0 ∧
      0 < deriv (deriv (fun w => -deriv (fun x => e (x,z.2)) w)) z.1) :
    let b : State := (u,-deriv (fun w => e (w,S)) v,S)
    ∃ G : Gas, G.energy = e ∧ G.volumeAt b = v ∧ G.Regular b ∧
      (CauchyTheory G b → RectBV.Theory →
      ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ P > 0, ∀ δ ≤ d, ∀ a : Profile,
        Function.Periodic a P → (∀ x, dist (a x) b ≤ δ) →
        eVariationOn a (Icc 0 P) ≤ ENNReal.ofReal δ →
        ∃ U : Flow, U 0 =ᵐ[volume] a ∧
          GlobalBoundAt P G (Function.rightLim a) U (C*δ) ∧ LongTimeAt P U C) := by
  intro b
  obtain ⟨G,eq,init,gas⟩ := energy_chart e v u S hv V hV ha he hc hsign
  refine ⟨G,eq,init,gas,?_⟩
  intro line bv
  obtain ⟨d,C,hd,hC,solve⟩ := globalEulerAt gas line bv
  refine ⟨d,C,hd,hC,?_⟩
  intro P hP δ hδ a per close variation
  obtain ⟨data,ae⟩ := right_data hP per close ⟨dist_nonneg.trans (close 0),variation⟩
  obtain ⟨U,bound,long⟩ := solve P hP δ hδ _ data
  exact ⟨U,by rw [bound.1.1]; exact ae,bound,long⟩

end PeriodicEuler
end
end
