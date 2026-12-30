-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cauchy
public import PeriodicEuler.EulerGenuine
public import PeriodicEuler.EulerSymbol
public import PeriodicEuler.EulerPair

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

open scoped ContDiff

/-- Hypotheses for small-variation Cauchy theory, in smooth local
coordinates. The three characteristic directions are (1,-c,0),
(0,0,1) and (1,c,0). The middle speed is identically zero.
The concave companion observable has zero flux. -/
structure EulerFields (G : Gas) (base : State) : Prop where
  system : ∀ᶠ z in 𝓝 base,
    InChart G z ∧ ContDiffAt ℝ ∞ (conserved G) z ∧
    Function.Injective (fderiv ℝ (conserved G) z) ∧
    ContDiffAt ℝ ∞ G.soundSpeed z ∧ 0 < G.soundSpeed z ∧
    (∀ w : State, fderiv ℝ lineFlux z w =
      fderiv ℝ (conserved G) z (w.2.1, G.soundSpeed z ^ 2 * w.1, 0)) ∧
    0 < fderiv ℝ G.soundSpeed z (1,G.soundSpeed z,0) ∧
    fderiv ℝ G.soundSpeed z (1,-G.soundSpeed z,0) < 0
  companion : ∃ S : State → ℝ, ∃ r > (0:ℝ),
    StrictConcaveOn ℝ (closedBall (conserved G base) r) S ∧
      ∀ᶠ x in 𝓝 base, S (conserved G x) = entropy x ∧
        conserved G x ∈ ball (conserved G base) r ∧ ContDiffAt ℝ ∞ S (conserved G x) ∧
        ∀ a b : ℝ, fderiv ℝ S (conserved G x)
          (-a,b,pressure x * a + velocity x * b) = 0

theorem Gas.Regular.fields (gas : G.Regular base) : EulerFields G base := by
  refine ⟨?_,gas.line_entropy⟩
  filter_upwards [gas.eventually_regular] with z h
  obtain ⟨smooth,inj,eq⟩ := h.line_symbol
  exact ⟨h.at_base,smooth,inj,h.soundSpeed_smooth,h.soundSpeed_pos,eq,h.line_genuine⟩

/-- Published line theory specialized to a system in Euler coordinates.
The chart, characteristic conditions and entropy requirements in
`EulerFields` are verified from the gas law. The input includes the
elementary Riemann problem for this same Cauchy solution. -/
def CauchyTheory (G : Gas) (base : State) : Prop :=
  EulerFields G base → ∃ r₀ > (0:ℝ), ∀ R ∈ Ioc (0:ℝ) r₀,
    ∃ a : Cauchy G base R, Nonempty a.Elementary

end PeriodicEuler
end
end
