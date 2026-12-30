-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CauchyLine

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

theorem right_trace_borel : Cauchy.BorelFromLine := by
  intro H K U bv right time
  have integrable (t : ↥(Icc (0:ℝ) H)) (a b : ℝ) :
      IntervalIntegrable (U t) volume a b := (bv _ t.property).intervalIntegrable (subset_univ _)
  let F := fun p : ↥(Icc (0:ℝ) H) × ℝ => ∫ x in (0:ℝ)..p.2, U p.1 x
  have cont (a b : ℝ) (le : a ≤ b) :
      Continuous (fun t : ↥(Icc (0:ℝ) H) => ∫ x in a..b, U t x) := by
    refine (LipschitzWith.of_dist_le' (K := K) ?_).continuous
    intro s t
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (integrable s a b) (integrable t a b)]
    refine (intervalIntegral.norm_integral_le_integral_norm le).trans ?_
    change _ ≤ K * dist (s:ℝ) (t:ℝ)
    rw [Real.dist_eq]
    simpa only [gap,dist_eq_norm] using time _ s.property _ t.property a b le
  have joint : Measurable F := by
    refine measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ↥(Icc (0:ℝ) H)) y => ∫ x in (0:ℝ)..y, U t x) ?_ ?_
    · intro y
      rcases le_total 0 y with h|h
      · exact cont 0 y h
      simp only [intervalIntegral.integral_symm y 0]
      exact (cont y 0 h).neg
    exact fun t => (intervalIntegral.continuous_primitive (integrable t) 0).measurable
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (f := fun h p => h⁻¹ • (F (p.1,p.2+h) - F p)) ?_ ?_
  · intro h
    exact ((joint.comp (measurable_fst.prodMk (measurable_snd.add_const h))).sub
      joint).const_smul h⁻¹
  refine tendsto_pi_nhds.mpr fun p =>
    (tendsto_right_average (integrable p.1) p.2 (right _ p.1.property _)).congr ?_
  intro h
  unfold F
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable p.1 0 p.2)
    (integrable p.1 p.2 (p.2+h)),add_sub_cancel_left]

/-- The invariant set, test endpoints, fan bounds and right-continuous
representatives have all been supplied from the Cauchy input. -/
theorem CauchyTheory.standard (src : CauchyTheory G base) (gas : G.Regular base) :
    StandardLine G base :=
  src.standard_of_borel gas right_trace_borel

end PeriodicEuler
end
end
