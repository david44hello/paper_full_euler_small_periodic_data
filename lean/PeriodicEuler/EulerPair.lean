-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Thermodynamics
public import PeriodicEuler.LocalProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Budget
open scoped ContDiff

/-- The differential of the entropy in conserved variables annihilates
every direction of the flux. -/
theorem Gas.Regular.line_entropy {G : Gas} {base : State} (gas : G.Regular base) :
    ∃ S : State → ℝ, ∃ r > (0:ℝ), StrictConcaveOn ℝ (closedBall (conserved G base) r) S ∧
      ∀ᶠ x in 𝓝 base, S (conserved G x) = entropy x ∧
        conserved G x ∈ ball (conserved G base) r ∧ ContDiffAt ℝ ∞ S (conserved G x) ∧
        ∀ a b : ℝ, fderiv ℝ S (conserved G x)
          (-a, b, pressure x * a + velocity x * b) = 0 := by
  obtain ⟨c⟩ := gas.exists_entropyChart
  refine ⟨c.S, c.r, c.radius_pos, c.concave, ?_⟩
  have hl : LipschitzOnWith ⟨c.L, c.bounds.positive.le⟩ (conserved G) c.domain :=
    LipschitzOnWith.of_dist_le_mul c.bounds.forward
  have hc : ContinuousAt (conserved G) base :=
    (hl.continuousOn base (mem_of_mem_nhds c.near)).continuousAt c.near
  have hb : (conserved G) ⁻¹' ball (conserved G base) c.r ∈ 𝓝 base :=
    hc.preimage_mem_nhds (ball_mem_nhds _ c.radius_pos)
  filter_upwards [c.near, hb, gas.eventually_regular] with x hx hball hreg
  have hq := c.image hx
  have hs := c.represents x hx
  refine ⟨hs, hball, c.smooth _ hq, ?_⟩
  intro a b
  have ht := c.temperature_pos (conserved G x) hq
  have hp : G.p (conserved G x).1 (c.S (conserved G x)) = pressure x := by
    rw [hs]
    exact hreg.at_base.2
  have hg := c.gibbs (conserved G x) hq
    (-a, b, pressure x * a + velocity x * b)
  apply mul_left_cancel₀ (ne_of_gt ht)
  rw [mul_zero, hg, hp]
  change pressure x * a + velocity x * b + pressure x * (-a) - velocity x * b = 0
  ring

end PeriodicEuler
end
end
