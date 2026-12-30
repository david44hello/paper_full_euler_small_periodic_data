-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTest
public import PeriodicEuler.LineRiemann
public import PeriodicEuler.LineLaw
public import PeriodicEuler.ShockSpeed

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

/-- Interior form of the line equations on a test rectangle. The time
and space endpoints are excluded. For entropy the test is nonnegative. -/
structure InteriorLaws (G : Gas) (U : Flow) (T : ℝ) : Prop where
  mass : ∀ ψ, LineTest.supported ψ T →
    WeakPeriod.localIntegral (field U G.volumeAt) (field U (fun q => -velocity q)) ψ T = 0
  momentum : ∀ ψ, LineTest.supported ψ T →
    WeakPeriod.localIntegral (field U velocity) (field U pressure) ψ T = 0
  energy : ∀ ψ, LineTest.supported ψ T →
    WeakPeriod.localIntegral (field U G.energyAt) (field U (fun q => pressure q * velocity q)) ψ T = 0
  entropyLaw : ∀ ψ, LineTest.supported ψ T → (∀ t x, 0 ≤ ψ t x) →
    WeakPeriod.localIntegral (field U entropy) (fun _ _ => 0) ψ T ≤ 0

/-- Small BV Cauchy theory on the line for compact perturbations.
Neither the set of reachable profiles nor a distinguished invariant
domain is specified. The variation estimate is relative to the
initial variation in conserved coordinates. -/
structure Cauchy (G : Gas) (base : State) (R : ℝ) where
  S : Profile → Flow
  δ : ℝ
  speed : ℝ
  M : ℝ
  radius : 0 < δ
  nonneg : 0 ≤ speed
  one : 1 ≤ M
  initial : ∀ u, LineStart G base δ u → S u 0 = u
  right : ∀ u, LineStart G base δ u → ∀ t ≥ 0, ∀ x, ContinuousWithinAt (S u t) (Ici x) x
  range : ∀ u, LineStart G base δ u → ∀ t ≥ 0, ∀ x, S u t x ∈ closedBall base R
  tails : ∀ u, LineStart G base δ u → ∀ t ≥ 0,
    ∃ l r : ℝ, l ≤ r ∧ ∀ x, x ∉ Icc l r → S u t x = base
  tv : ∀ u, LineStart G base δ u → ∀ t ≥ 0, eVariationOn (conservedProfile G (S u t)) univ ≤
    ENNReal.ofReal M * eVariationOn (conservedProfile G u) univ
  shift : ∀ u, LineStart G base δ u → ∀ r : ℝ, ∀ t ≥ 0,
    S (fun x => u (x+r)) t = fun x => S u t (x+r)
  compose : ∀ u, LineStart G base δ u → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    LineStart G base δ (S u s) → S (S u s) t = S u (s+t)
  time : ∀ u, LineStart G base δ u → ∀ s ≥ 0, ∀ t ≥ 0, ∀ a b : ℝ, a ≤ b →
    gap a b (conservedProfile G (S u s)) (conservedProfile G (S u t)) ≤ M * |s-t|
  stability : ∀ u, LineStart G base δ u → ∀ v, LineStart G base δ v →
    ∀ l r t : ℝ, 0 ≤ t → l ≤ r →
      gap l r (conservedProfile G (S u t)) (conservedProfile G (S v t)) ≤
        M * gap (l-speed*t) (r+speed*t) (conservedProfile G u) (conservedProfile G v)
  laws : ∀ u, LineStart G base δ u → ∀ T > 0, InteriorLaws G (S u) T

namespace Cauchy
open PrefixLink.CrossingGeometry (Family)
open LaunchSpeeds (characteristic)
open EntropyProduction (RankineHugoniot)

/-- Short-time solution at an isolated cut and the elementary Lax
wave laws for the two-state solver. The discontinuity condition
requires the strict shock speed inequalities. -/
structure Elementary (a : Cauchy G base R) where
  fan : State → State → Profile
  right : ∀ l ∈ closedBall base R, ∀ r ∈ closedBall base R, ∀ x,
    ContinuousWithinAt (fan l r) (Ici x) x
  diagonal : ∀ u ∈ closedBall base R, ∀ z, fan u u z = u
  consistent : ∀ u, LineStart G base a.δ u → ∀ F : Finset ℝ, 0 ∈ F →
    (∀ x y, x ≤ y → (∀ r ∈ F, r ∉ Ioc x y) → u x = u y) →
    (∀ z ∈ F, z ≠ 0 → 1 ≤ |z|) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x : ℝ, x ∈ Ioo (-(1/2)) (1/2) →
      a.S u t x = fan (Function.leftLim u 0) (u 0) (x/t)
  radius : ℝ
  positive : 0 < radius
  shock : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius, ∀ s,
    RankineHugoniot G l r s →
    ((s < 0 ∧ -G.soundSpeed r < s ∧ s < -G.soundSpeed l) ∨
      (0 < s ∧ G.soundSpeed r < s ∧ s < G.soundSpeed l)) → fan l r = jump l r s
  contact : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius,
    velocity l = velocity r → pressure l = pressure r → fan l r = jump l r 0
  rare : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius, ∀ k : Family,
    velocity l < velocity r → entropy r = entropy l →
    (let I := ∫ p in pressure l..pressure r, (G.soundSpeed (velocity base,p,entropy l))⁻¹
     (k = .slow ∧ pressure r < pressure l ∧ I = -(velocity r - velocity l)) ∨
     (k = .fast ∧ pressure l < pressure r ∧ I = velocity r - velocity l)) →
    (∀ z, z < characteristic G k l → fan l r z = l) ∧
    (∀ z, characteristic G k r < z → fan l r z = r)

end Cauchy

end PeriodicEuler
end
end
