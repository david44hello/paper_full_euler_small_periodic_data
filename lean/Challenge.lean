-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.List.Sigma
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Order.Separable

@[expose] public section
noncomputable section
set_option autoImplicit false

section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

/-- Velocity, pressure and entropy in the mass coordinate. -/
abbrev State := ℝ × ℝ × ℝ

abbrev Profile := ℝ → State

abbrev Flow := ℝ → Profile

abbrev ScalarField := ℝ → ℝ → ℝ

def velocity (U : State) := U.1

def pressure (U : State) := U.2.1

def entropy (U : State) := U.2.2

/-- The specific volume is given in local pressure and entropy coordinates. -/
structure Gas where
  energy : ℝ × ℝ → ℝ
  vol : ℝ × ℝ → ℝ

def Gas.p (G : Gas) (v S : ℝ) := -deriv (fun z => G.energy (z,S)) v

def Gas.volumeAt (G : Gas) (U : State) := G.vol (pressure U, entropy U)

def Gas.energyAt (G : Gas) (U : State) :=
  G.energy (G.volumeAt U, entropy U) + velocity U ^ 2 / 2

/-- Local gas conditions and an inverse chart for the state coordinates. -/
structure Gas.Regular (G : Gas) (base : State) : Prop where
  positive : 0 < G.volumeAt base
  localLaw : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (G.volumeAt base, entropy base) ∈ V ∧
    ContDiffOn ℝ ∞ G.energy V ∧ StrictConvexOn ℝ V G.energy ∧
    (∀ z ∈ V, 0 < deriv (fun S => G.energy (z.1,S)) z.2 ∧
      deriv (fun v => G.p v z.2) z.1 < 0 ∧
      0 < deriv (deriv (fun v => G.p v z.2)) z.1) ∧
    ∀ᶠ z in 𝓝 (pressure base, entropy base),
      (G.vol z,z.2) ∈ V ∧ 0 < G.vol z ∧ G.p (G.vol z) z.2 = z.1
  chart : ContinuousAt G.vol (pressure base, entropy base)

/-- Use the right-continuous representative. The jump across the seam is counted. -/
def PeriodBV {X : Type*} [MetricSpace X] (f : ℝ → X) : Prop :=
  Function.Periodic f 1 ∧ (∀ x, ContinuousWithinAt f (Ici x) x) ∧
    BoundedVariationOn f (Icc 0 1)

def VarLe {X : Type*} [MetricSpace X] (f : ℝ → X) (b : ℝ) : Prop :=
  0 ≤ b ∧ eVariationOn f (Icc 0 1) ≤ ENNReal.ofReal b

def Small (base : State) (u : Profile) (δ : ℝ) : Prop :=
  PeriodBV u ∧ (∀ x, dist (u x) base ≤ δ) ∧ VarLe u δ

def Test (φ : ScalarField) : Prop :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ ∀ t, Function.Periodic (φ t) 1

def pairing (f φ : ScalarField) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f t x * φ t x

def weakIntegral (f flux φ : ScalarField) (T : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T, f t x * deriv (fun r => φ r x) t) +
  (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, flux t x * deriv (φ t) x)

def Conserves (f flux : ScalarField) (T : ℝ) : Prop :=
  ∀ φ, Test φ → pairing f φ T - pairing f φ 0 = weakIntegral f flux φ T

def field (U : Flow) (f : State → ℝ) : ScalarField := fun t x => f (U t x)

/-- The three conservation laws and nonnegative entropy production tested
on the cylinder up to time T, including both boundary traces. -/
def Balance (G : Gas) (U : Flow) (T : ℝ) : Prop :=
  Conserves (field U G.volumeAt) (field U (fun z => -velocity z)) T ∧
  Conserves (field U velocity) (field U pressure) T ∧
  Conserves (field U G.energyAt) (field U (fun z => pressure z * velocity z)) T ∧
  ∀ φ, Test φ → (∀ t x, 0 ≤ φ t x) →
    weakIntegral (field U entropy) (fun _ _ => 0) φ T ≤
      pairing (field U entropy) φ T - pairing (field U entropy) φ 0

def InChart (G : Gas) (z : State) : Prop :=
  0 < G.volumeAt z ∧ G.p (G.volumeAt z) (entropy z) = pressure z

/-- Space-time integrability prevents undefined integral values from
entering the conservation laws. -/
def LocalFields (G : Gas) (U : Flow) (T : ℝ) : Prop :=
  ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)),
    IntegrableOn (Function.uncurry (field U f)) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Icc 0 T, IntegrableOn (field U f t) (Icc 0 1)

def EntropySolution (G : Gas) (u : Profile) (U : Flow) : Prop :=
  U 0 = u ∧ ∀ t : ℝ, 0 ≤ t → PeriodBV (U t) ∧ (∀ x, InChart G (U t x)) ∧
    LocalFields G U t ∧ Balance G U t

def GlobalBound (G : Gas) (u : Profile) (U : Flow) (b : ℝ) : Prop :=
  EntropySolution G u U ∧ ∀ t : ℝ, 0 ≤ t → VarLe (U t) b

/-- A uniform bound on the downward jumps of velocity, including the case
when there are no shocks. -/
def ShockDecay (U : Flow) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x : ℝ,
    Function.leftLim (field U velocity t) x - field U velocity t x ≤ ε

def EntropyLimit (U : Flow) (S : ℝ → ℝ) : Prop :=
  PeriodBV S ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    VarLe (field U entropy t - S) ε ∧
      (∫ x in (0 : ℝ)..1, |field U entropy t x - S x|) ≤ ε

def ConvergesToConstant (U : Flow) : Prop :=
  ∃ z : State, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x : ℝ, dist (U t x) z ≤ ε

def LongTime (U : Flow) (C : ℝ) : Prop :=
  ∃ S : ℝ → ℝ, EntropyLimit U S ∧ ShockDecay U ∧
    let K := (eVariationOn S (Icc 0 1)).toReal
    (∀ t : ℝ, 0 < t →
      VarLe (field U velocity t) (C * (K + 1/t)) ∧
      VarLe (field U pressure t) (C * (K + 1/t)) ∧
      VarLe (field U entropy t - S) (C * (K + 1/t)^2)) ∧
    (K = 0 → ConvergesToConstant U)

def CombinedClaim (G : Gas) (base : State) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ δ : ℝ, δ ≤ d →
    ∀ u : Profile, Small base u δ →
      ∃ U : Flow, GlobalBound G u U (C * δ) ∧ LongTime U C
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Budget
section Slices
variable {q p : Profile} {S : State → ℝ} {qbar : State} {C d : ℝ}
  {L : State →L[ℝ] ℝ}
end Slices

def conserved (G : Gas) (z : State) : State :=
  (G.volumeAt z, velocity z, G.energyAt z)

def periodEntropy (U : Flow) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, entropy (U t x)
end Budget
end PeriodicEuler
end

section
open MeasureTheory Filter Set
namespace PeriodicEuler

/-- The fields of a candidate trajectory are constrained only up to the times
reached by local existence and restart. -/
def RegularTime (G : Gas) (U : Flow) (t : ℝ) : Prop :=
  PeriodBV (U t) ∧ (∀ x, InChart G (U t x)) ∧ LocalFields G U t ∧ Balance G U t

def WaveBounds (A K : ℝ → ℝ) (a k t : ℝ) : Prop := A t ≤ a ∧ K t ≤ k

structure Controlled (G : Gas) (U : Flow) (A K : ℝ → ℝ) (a k T : ℝ) : Prop where
  valid : ∀ t ∈ Icc 0 T, RegularTime G U t
  start : WaveBounds A K a k 0
  bounds : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds A K a k t
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
variable {u : Profile} {v p : ℝ}

theorem PeriodBV.entropy_profile (hu : PeriodBV u) : PeriodBV (entropy ∘ u) := by sorry
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open Finset (range sum_range_succ range_zero sum_empty mul_sum)
namespace PeriodicEuler

/-- Least nonnegative essential upper bound. It is zero on a null set.
No measurability of the function is required. -/
structure IsPeak (g : ℝ → ℝ) (I : Set ℝ) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  upper : ∀ᵐ t : ℝ, t ∈ I → g t ≤ p
  least : ∀ b : ℝ, 0 ≤ b → (∀ᵐ t : ℝ, t ∈ I → g t ≤ b) → p ≤ b

def peak (g : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sInf {p : ℝ | 0 ≤ p ∧ ∀ᵐ t : ℝ, t ∈ I → g t ≤ p}

def window (D : Set ℝ) (x y : ℝ) := D ∩ Icc x y
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

def variation (f : ℝ → ℝ) : ℝ := (eVariationOn f (Icc 0 1)).toReal
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

def RightL1 (U : Flow) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Tendsto
    (fun s => eLpNorm (U s - U t) 1 (volume.restrict (Icc (0 : ℝ) 1))) (𝓝[>] t) (𝓝 0)

def RatesAt (U : Flow) (S : ℝ → ℝ) (a b t : ℝ) : Prop :=
  VarLe (field U velocity t) a ∧ VarLe (field U pressure t) a ∧
    VarLe (field U entropy t - S) b
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
variable {ι α : Type*} {x y d : ι → ℝ} {B M N e : ℝ}

/-- Cubic concentration at threshold B. The index type labels all candidate
intervals, I gives their underlying sets, and d gives their lengths. -/
def cubeConcentration (I : ι → Set α) (d x : ι → ℝ) (B : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ s : Finset ι, (s : Set ι).PairwiseDisjoint I ∧
    (∀ i ∈ s, B * d i ≤ x i) ∧ ∑ i ∈ s, x i ^ 3 = q}
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler

abbrev Circle := AddCircle (1 : ℝ)

/-- Intervals of the unit circle, allowing either convention at the two
endpoints and allowing a lift that crosses the seam. -/
structure Arc where
  lift : Set ℝ
  connected : OrdConnected lift
  short : ∀ x ∈ lift, ∀ y ∈ lift, x - y ≤ 1
  measurable : MeasurableSet ((fun x : ℝ => (x : Circle)) '' lift)

def Arc.carrier (j : Arc) : Set Circle := (fun x : ℝ => (x : Circle)) '' j.lift

def Arc.length (j : Arc) : ℝ := volume.real j.lift

/-- A nonnegative wave measure on one period. -/
abbrev WaveMass := FiniteMeasure Circle

def WaveMass.size (μ : WaveMass) := (μ : Measure Circle).real univ

def WaveMass.amount (μ : WaveMass) (j : Arc) := (μ : Measure Circle).real j.carrier

def concentration (μ : WaveMass) (B : ℝ) :=
  cubeConcentration Arc.carrier Arc.length (WaveMass.amount μ) B

structure Waves where
  w : WaveMass
  z : WaveMass

def Waves.total (W : Waves) := WaveMass.size W.w + WaveMass.size W.z

def Waves.clusters (W : Waves) (B : ℝ) := concentration W.w B + concentration W.z B

def clusterSize (W : ℝ → Waves) (B t : ℝ) := (W t).clusters B
end PeriodicEuler
end

section
open MeasureTheory Filter Set
namespace PeriodicEuler

def soundMass (W : ℝ → Waves) (t : ℝ) := (W t).total
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

/-- The representative in (0,1], including 1 for the seam. -/
def periodLift (x : Circle) : ℝ := AddCircle.equivIoc (1 : ℝ) 0 x

def periodClamp (x : ℝ) : ℝ := min (max x 0) 1
variable {f : ℝ → ℝ}

theorem PeriodBV.clampBV (hf : PeriodBV f) : BoundedVariationOn (f ∘ periodClamp) univ := by sorry

/-- Signed Stieltjes measure on the circle. Constant extension is used only
to construct the measure on the line before restricting to one period. -/
def PeriodBV.circleDerivative (hf : PeriodBV f) : SignedMeasure Circle :=
  (hf.clampBV.vectorMeasure.restrict (Ioc 0 1)).map (fun x : ℝ => (x : Circle))
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Acoustic

/-- Total variation of a signed wave, in the type used for cluster estimates. -/
def mass (μ : SignedMeasure Circle) : WaveMass := ⟨μ.totalVariation, inferInstance⟩

def clip (x : ℝ) := min (max x 0) 1

theorem clipped_bv {X : Type*} [MetricSpace X] {f : ℝ → X} (hf : PeriodBV f) :
    BoundedVariationOn (f ∘ clip) univ := by sorry

/-- Extend by constants outside the period, take the real Stieltjes
derivative, and push only (0,1] to the circle. The atom at 1 is retained. -/
def derivative {f : ℝ → ℝ} (hf : PeriodBV f) : SignedMeasure Circle :=
  ((clipped_bv hf).vectorMeasure.restrict (Ioc 0 1)).map (fun r : ℝ => (r : Circle))

/-- The sum of point masses of the indicated strengths. -/
def atoms (a : Circle → ℝ) : SignedMeasure Circle := Measure.count.withDensityᵥ a

/-- Remove every point mass, leaving the continuous part (including any
singular continuous component). -/
def diffuse (μ : SignedMeasure Circle) : SignedMeasure Circle :=
  μ - atoms (fun q => μ {q})
variable {u : Profile}

theorem velocity_bv (hu : PeriodBV u) : PeriodBV (velocity ∘ u) := by sorry

theorem pressure_bv (hu : PeriodBV u) : PeriodBV (pressure ∘ u) := by sorry

def du (hu : PeriodBV u) : SignedMeasure Circle := derivative (velocity_bv hu)

def dp (hu : PeriodBV u) : SignedMeasure Circle := derivative (pressure_bv hu)

/-- An ordinary time slice. Only one family needs an explicit summability
hypothesis. Balance is checked on a single system of representatives. -/
structure Slice (u : Profile) where
  bv : PeriodBV u
  invSpeed : Circle → ℝ
  integrable : (diffuse (dp bv)).Integrable invSpeed
  β : Circle → ℝ
  α : Circle → ℝ
  summable_w : Summable β
  balance : ∀ x ∈ Ioc (0 : ℝ) 1,
    β x + α x = velocity (u x) - velocity (Function.leftLim u x)
namespace Slice
variable (S : Slice u)

/-- The diffuse pressure derivative multiplied by the reciprocal sound speed. -/
def pressureTerm : SignedMeasure Circle :=
  (diffuse (dp S.bv)).withDensity S.invSpeed (ContinuousLinearMap.mul ℝ ℝ)

/-- The w-family has the positive pressure sign and the outgoing β atom. -/
def μw : SignedMeasure Circle :=
  (1 / 2 : ℝ) • (diffuse (du S.bv) + S.pressureTerm) + atoms S.β

/-- The z-family has the negative pressure sign and the outgoing α atom. -/
def μz : SignedMeasure Circle :=
  (1 / 2 : ℝ) • (diffuse (du S.bv) - S.pressureTerm) + atoms S.α

def waves : Waves := ⟨mass S.μw, mass S.μz⟩
end Slice

/-- For a right-continuous BV profile of period one, strengths bounded
on (0,1] by a nonnegative constant times the size of the jump are
absolutely summable. -/
theorem summable_of_jump_bound (hu : PeriodBV u) {a : Circle → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (ha : ∀ x ∈ Ioc (0 : ℝ) 1, |a x| ≤ K * dist (u x) (Function.leftLim u x)) :
    Summable a := by sorry

/-- The right-continuous state as a function on the circle. -/
def trace (u : Profile) : Circle → State := AddCircle.liftIoc 1 0 u

/-- For a right-continuous BV profile of period one, a speed continuous
on the profile's range and bounded away from zero there by a positive
lower bound has integrable reciprocal against the diffuse pressure measure. -/
theorem integrable_invSpeed (hu : PeriodBV u) {c : State → ℝ} {c₀ : ℝ}
    (hc : ContinuousOn c (range u)) (hc₀ : 0 < c₀) (hl : ∀ x, c₀ ≤ c (u x)) :
    (diffuse (dp hu)).Integrable (fun q => (c (trace u q))⁻¹) := by sorry

/-- Build the two families directly from a Riemann solver. The common
velocity vStar after z and before w records that the contact does not
change velocity. The bound is needed only for w on actual trace pairs.
No derivative or measure estimate is required of the solver. -/
def Slice.ofRiemann (hu : PeriodBV u) (c : State → ℝ) (vStar : State → State → ℝ)
    {c₀ K : ℝ} (hc : ContinuousOn c (range u)) (hc₀ : 0 < c₀) (hl : ∀ x, c₀ ≤ c (u x))
    (hK : 0 ≤ K)
    (hw : ∀ x ∈ Ioc (0 : ℝ) 1, |velocity (u x) - vStar (Function.leftLim u x) (u x)| ≤
      K * dist (u x) (Function.leftLim u x)) : Slice u where
  bv := hu
  invSpeed q := (c (trace u q))⁻¹
  integrable := integrable_invSpeed hu hc hc₀ hl
  β := AddCircle.liftIoc 1 0 (fun x => velocity (u x) - vStar (Function.leftLim u x) (u x))
  α := AddCircle.liftIoc 1 0 (fun x =>
    vStar (Function.leftLim u x) (u x) - velocity (Function.leftLim u x))
  summable_w := by
    apply summable_of_jump_bound hu hK
    intro x hx
    rw [AddCircle.liftIoc_zero_coe_apply hx]
    exact hw x hx
  balance := by
    intro x hx
    rw [AddCircle.liftIoc_zero_coe_apply hx, AddCircle.liftIoc_zero_coe_apply hx]
    exact sub_add_sub_cancel _ _ _
end Acoustic
end PeriodicEuler
end

section
open MeasureTheory Set Real
namespace PeriodicEuler
namespace WeakPeriod

def LocalTest (φ : ScalarField) :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ ∀ t, φ t 0 = 0 ∧ φ t 2 = 0

def localPair (f ψ : ScalarField) (t : ℝ) :=
  ∫ x in (0:ℝ)..2, f t x * ψ t x

def timeTerm (f ψ : ScalarField) (T x : ℝ) :=
  ∫ t in (0:ℝ)..T, f t x * deriv (fun r => ψ r x) t

def localIntegral (f flux ψ : ScalarField) (T : ℝ) :=
  (∫ x in (0:ℝ)..2, timeTerm f ψ T x) +
  (∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..2, flux t x * deriv (ψ t) x)

/-- These are integrability and periodicity requirements on the cylinder,
independent of the weak equation. -/
structure Integrals (f flux : ScalarField) (T : ℝ) : Prop where
  boundary : ∀ ψ, LocalTest ψ → ∀ t ∈ ({0,T} : Set ℝ),
    IntervalIntegrable (fun x => f t x * ψ t x) volume 0 2
  time : ∀ ψ, LocalTest ψ → IntervalIntegrable (timeTerm f ψ T) volume 0 2
  space : ∀ ψ, LocalTest ψ → ∀ t ∈ uIcc 0 T,
    IntervalIntegrable (fun x => flux t x * deriv (ψ t) x) volume 0 2
end WeakPeriod
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PeriodicEuler
namespace Localize
variable {u v : Profile} {base : State} {δ a b : ℝ}

/-- The small-data class used only on the covering line. -/
structure LineData (base : State) (ρ : ℝ) (f : Profile) : Prop where
  right : ∀ x, ContinuousWithinAt f (Ici x) x
  near : ∀ x, dist (f x) base ≤ ρ
  variation : eVariationOn f univ ≤ ENNReal.ofReal ρ
  tails : ∃ l r : ℝ, l ≤ r ∧ ∀ x, x ∉ Icc l r → f x = base

/-- E2/E3 inputs on the line. The predicate `line` selects trajectories of
the standard line semigroup. Existence is needed only for constant tails.
Finite speed and the initial condition are stated up to spatial null sets.
The trace, BV and chart conditions refer to the chosen representatives. -/
structure LineSolver (G : Gas) (base : State) where
  radius : ℝ
  radius_pos : 0 < radius
  speed : ℝ
  speed_nonneg : 0 ≤ speed
  line : Flow → Prop
  solve : ∀ f, LineData base radius f → ∃ V, line V ∧ V 0 =ᵐ[volume] f
  right : ∀ {V}, line V → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ContinuousWithinAt (V t) (Ici x) x
  bv : ∀ {V}, line V → ∀ t ∈ Icc (0 : ℝ) 1, BoundedVariationOn (V t) univ
  chart : ∀ {V}, line V → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, InChart G (V t x)
  translate : ∀ {V}, line V → ∀ d : ℝ, line (fun t x => V t (x + d))
  finiteSpeed : ∀ {V W}, line V → line W → ∀ a b : ℝ, a < b →
    EqOn (V 0) (W 0) (Ioo a b) → ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ᵐ x : ℝ, x ∈ Ioo (a + speed*t) (b - speed*t) → V t x = W t x
namespace LineSolver
variable {G : Gas} (L : LineSolver G base) {U V W : Flow} {t x : ℝ}

/-- Two periods starting at y use the data on [y-c-1,y+2+c+1].
The spare unit on each side keeps the endpoints strictly inside the cone. -/
def periods : ℕ := ⌈2 * L.speed + 4⌉₊

def smallRadius : ℝ := L.radius / ((L.periods : ℝ) + 2)

/-- A spatial section of the open cone from (a,b). -/
def cone (a b t : ℝ) : Set ℝ := Ioo (a + L.speed*t) (b - L.speed*t)

/-- A candidate can use a different extension, cutoff and cone at every
space-time point. It need only be represented there by a line trajectory whose
initial interval of agreement contains the backward cone in its interior. -/
def Patched (u : Profile) (U : Flow) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∃ V, L.line V ∧ ∃ a b,
    EqOn (V 0) u (Ioo a b) ∧ x ∈ L.cone a b t ∧ U t x = V t x
variable {L}

/-- The optional time-translation input is used only to compare a restart
with an existing patch. Only the remaining part of a line run must be realized. -/
def Resumable (L : LineSolver G base) : Prop :=
  ∀ {W}, L.line W → ∀ s ∈ Icc (0 : ℝ) 1, ∃ R, L.line R ∧
    EqOn R (fun t => W (s+t)) (Icc 0 (1-s))
end LineSolver
end Localize
end PeriodicEuler
end

section
open Set MeasureTheory
namespace PeriodicEuler
namespace WeakPeriod

/-- Local weak balance on two space periods, with zero test values
on both lateral boundaries. Periodicity is not part of the input. -/
def Law (f flux : ScalarField) (T : ℝ) : Prop :=
  Integrals f flux T ∧ ∀ ψ, LocalTest ψ →
    localPair f ψ T - localPair f ψ 0 = localIntegral f flux ψ T

structure LocalLaws (G : Gas) (V : Flow) (T : ℝ) : Prop where
  fields : LocalFields G V T
  mass : Law (field V G.volumeAt) (field V (fun v => -velocity v)) T
  momentum : Law (field V velocity) (field V pressure) T
  energy : Law (field V G.energyAt) (field V (fun v => pressure v * velocity v)) T
  entropy_integrals : Integrals (field V entropy) (fun _ _ => 0) T
  entropy_law : ∀ ψ, LocalTest ψ → (∀ t x, 0 ≤ ψ t x) →
    localIntegral (field V entropy) (fun _ _ => 0) ψ T ≤
      localPair (field V entropy) ψ T - localPair (field V entropy) ψ 0
end WeakPeriod
end PeriodicEuler
end

section
open Set
namespace PeriodicEuler
namespace Maximal
variable {G : Gas} {base : State} {L : Localize.LineSolver G base}
  {u v w : Profile} {U V W : Flow} {s t r q δ : ℝ} {R : Set ℝ}

/-- The graph of all finite runs, recording both time and endpoint profile.
Smallness is tested at the start of each step, never at its endpoint. -/
inductive Reach (L : Localize.LineSolver G base) (u : Profile) : ℝ → Profile → Prop
  | start : Reach L u 0 u
  | step {s : ℝ} {v : Profile} {δ : ℝ} {V : Flow} {r : ℝ}
      (prev : Reach L u s v) (small : Small base v δ) (bound : δ ≤ L.smallRadius)
      (patch : L.Patched v V) (hr : r ∈ Icc (0 : ℝ) 1) : Reach L u (s+r) (V r)
namespace Reach
end Reach

/-- The restriction of U to R has exactly the graph of finite continuations.
Thus R includes every time attainable by any choice of admissible restarts. -/
structure Trajectory (L : Localize.LineSolver G base) (u : Profile)
    (U : Flow) (R : Set ℝ) : Prop where
  graph : ∀ {t v}, Reach L u t v ↔ t ∈ R ∧ U t = v
end Maximal
end PeriodicEuler
end

section
open Set MeasureTheory Filter
open scoped Topology
namespace PeriodicEuler

/-- The E2 and E3 line hypotheses used for localization. Neither
periodic existence nor continuation on the circle is an input. -/
structure LineInput (G : Gas) (base : State) extends Localize.LineSolver G base where
  resume : toLineSolver.Resumable
  weak : ∀ V, line V → ∀ t ∈ Icc (0 : ℝ) 1, WeakPeriod.LocalLaws G V t
  rightL1 : ∀ V, line V → ∀ t ∈ Ico (0 : ℝ) 1,
    Tendsto (fun s => eLpNorm (V s - V t) 1 (volume.restrict (Icc (0:ℝ) 1)))
      (𝓝[>] t) (𝓝 0)
variable {G : Gas} {base : State} {L : LineInput G base} {u : Profile} {U : Flow}
  {R : Set ℝ} {δ s t : ℝ}

/-- The exterior of the maximal interval is a convention for a total
Lean function. No estimate below requires bounds on an unreached slice. -/
structure MaximalFlow (L : LineInput G base) (u : Profile) (U : Flow) (R : Set ℝ) : Prop where
  graph : Maximal.Trajectory L.toLineSolver u U R
  domain : ∀ t, PeriodBV (U t) ↔ t ∈ R
  regular : ∀ t ∈ R, RegularTime G U t
end PeriodicEuler
end

section
open Set
namespace PeriodicEuler
namespace Interaction
variable {L δ x y : ℝ}

/-- The shock size vanishes identically on rarefactions. -/
def shock (x : ℝ) := max (-x) 0
end Interaction
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace Sampling
variable {α : Type*} [MeasurableSpace α] {μ ν : SignedMeasure α}
  {W : Measure α} [IsFiniteMeasure W] {C ε e : ℝ} {J : Set α}
section Solver
variable {Ω : Set State} {F : State × State → ℝ} {L u v w q : ℝ} {x a b y : State}

structure Solver (Ω : Set State) (F : State × State → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  convex : Convex ℝ Ω
  diagonal : ∀ a ∈ Ω, F (a, a) = 0
  diff : ∀ p ∈ Ω ×ˢ Ω, DifferentiableAt ℝ F p
  lip : ∀ p ∈ Ω ×ˢ Ω, ∀ q ∈ Ω ×ˢ Ω, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖
end Solver
end Sampling
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace FrontConvergence

/-- Spatial L¹ distance for ordered endpoints. -/
def gap (a b : ℝ) (u v : Profile) : ℝ := ∫ x in a..b, dist (u x) (v x)
variable {u v w : Profile} {a b B D C ε p h l r : ℝ}

/-- A single jump travelling at speed s, in similarity coordinates. -/
def jump (left right : State) (s : ℝ) : Profile :=
  fun z => if z < s then left else right
end FrontConvergence
end PeriodicEuler
end

section
open MeasureTheory Set
namespace PeriodicEuler

/-- The solver is evaluated on the left and right states in that order.
The entropy traces are taken immediately before and after the contact. -/
structure RiemannSolver where
  speed : State → ℝ
  vStar : State → State → ℝ
  sLeft : State → State → ℝ
  sRight : State → State → ℝ
namespace RiemannSolver
variable (R : RiemannSolver)

def α (l r : State) : ℝ := R.vStar l r - velocity l

def β (l r : State) : ℝ := velocity r - R.vStar l r

def k (l r : State) : ℝ := R.sRight l r - R.sLeft l r

def sz (l r : State) : ℝ := R.sLeft l r - entropy l

def sw (l r : State) : ℝ := entropy r - R.sRight l r

/-- An isentropic rarefaction or a shock with the cubic entropy estimate. -/
structure Increment (D σ s : ℝ) : Prop where
  shock : σ < 0 → |s| ≤ D * |σ|^3
  rare : 0 ≤ σ → s = 0

/-- The one linear velocity bound suffices since α + β is the velocity jump.
The lower speed bound is required only along the profile. -/
structure OnProfile (u : Profile) (B D : ℝ) : Prop where
  bv : PeriodBV u
  continuous : ContinuousOn R.speed (range u)
  positive : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, c₀ ≤ R.speed (u x)
  hB : 0 ≤ B
  bound : ∀ x ∈ Ioc (0 : ℝ) 1,
    |R.β (Function.leftLim u x) (u x)| ≤ B * dist (u x) (Function.leftLim u x)
  hD : 0 ≤ D
  z : ∀ x ∈ Ioc (0 : ℝ) 1, Increment D (R.α (Function.leftLim u x) (u x))
    (R.sz (Function.leftLim u x) (u x))
  w : ∀ x ∈ Ioc (0 : ℝ) 1, Increment D (R.β (Function.leftLim u x) (u x))
    (R.sw (Function.leftLim u x) (u x))

/-- Use the same representatives in (0,1] as the circle derivative. -/
def jump (u : Profile) (g : State → State → ℝ) (q : Circle) : ℝ :=
  g (Function.leftLim u (periodLift q)) (u (periodLift q))

/-- Total entropy change due to the two sound waves alone. -/
def defect (u : Profile) (q : Circle) : ℝ :=
  jump u R.sz q + jump u R.sw q
namespace OnProfile
variable {R : RiemannSolver} {u : Profile} {B D : ℝ} (h : R.OnProfile u B D)

def acoustic : Acoustic.Slice u :=
  Acoustic.Slice.ofRiemann h.bv R.speed R.vStar h.continuous
    h.positive.choose_spec.1 h.positive.choose_spec.2 h.hB h.bound

def waves : Waves := h.acoustic.waves

/-- Subtract the signed defects even when their sum cancels the contact. -/
def μc : SignedMeasure Circle :=
  h.bv.entropy_profile.circleDerivative - Acoustic.atoms (R.defect u)

def K : ℝ := h.μc.totalVariation.real univ
end OnProfile
end RiemannSolver
end PeriodicEuler
end

section
open Set
namespace PeriodicEuler
namespace RiemannSolver

/-- Extend by zero only on profiles for which no solver bounds are available. -/
def measurements (R : RiemannSolver) (u : Profile) : Waves × ℝ := by
  classical
  exact if h : ∃ B D, R.OnProfile u B D then
    let hu := h.choose_spec.choose_spec
    (hu.waves, hu.K)
  else (⟨0, 0⟩, 0)

def W (R : RiemannSolver) (U : Flow) (t : ℝ) : Waves := (R.measurements (U t)).1

def K (R : RiemannSolver) (U : Flow) (t : ℝ) : ℝ := (R.measurements (U t)).2
end RiemannSolver
end PeriodicEuler
end

section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace PeriodicEuler

/-- Local estimates on a Riemann solver between two states. Neither the
formation of the wave measures nor a bound on the variation of the
solution is part of this condition. -/
structure SolverEstimates (R : RiemannSolver) (V : Set State) (B J M D : ℝ) : Prop where
  closed : IsClosed V
  continuous : ContinuousOn R.speed V
  positive : ∃ c > 0, ∀ x ∈ V, c ≤ R.speed x
  lower : ∀ x ∈ V, J⁻¹ ≤ (R.speed x)⁻¹
  upper : ∀ x ∈ V, (R.speed x)⁻¹ ≤ M
  linear : ∀ x ∈ V, ∀ y ∈ V, |R.β x y| ≤ B * dist y x
  pressure : ∀ x ∈ V, ∀ y ∈ V, |PeriodicEuler.pressure y - PeriodicEuler.pressure x| ≤
    J * (|R.β x y| + |R.α x y|)
  z : ∀ x ∈ V, ∀ y ∈ V, RiemannSolver.Increment D (R.α x y) (R.sz x y)
  w : ∀ x ∈ V, ∀ y ∈ V, RiemannSolver.Increment D (R.β x y) (R.sw x y)
  nonneg : 0 ≤ B
end PeriodicEuler
end

section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
variable {G : Gas} {base : State}

/-- Lagrangian sound speed in the pressure chart. -/
def Gas.soundSpeed (G : Gas) (x : State) : ℝ :=
  Real.sqrt (-deriv (fun v => G.p v (entropy x)) (G.volumeAt x))
namespace Gas.Regular
end Gas.Regular
namespace LocalProfile

/-- Pressure and entropy jumps are oriented from left to right. We use
the forward z-curve through the left datum and the backward w-curve
through the right datum. The coefficient may have either sign. -/
structure Curve (base : State) (slope : ℝ) where
  dp : ℝ × State → ℝ
  smooth : ContDiffAt ℝ 1 dp (0, base)
  zero : ∀ᶠ x in 𝓝 base, dp (0, x) = 0
  tangent : HasDerivAt (fun t => dp (t, base)) slope 0
  factor : ℝ × State → ℝ
  cont : ContinuousAt factor (0, base)
variable {m : ℝ}

def Curve.ds (a : Curve base m) (σ : ℝ) (x : State) : ℝ :=
  Interaction.shock σ ^ 3 * a.factor (σ, x)

/-- The two pressure tangents are the signed sound speeds. -/
structure Curves (G : Gas) (base : State) where
  z : Curve base (-G.soundSpeed base)
  w : Curve base (G.soundSpeed base)
namespace Curves
variable (a : Curves G base)

/-- The input for an already chosen solver consists of identities and
selection of the small branch. No differentiability or estimates on the
solver are required. -/
structure Solves (R : RiemannSolver) : Prop where
  speed : R.speed =ᶠ[𝓝 base] G.soundSpeed
  small : Tendsto (Function.uncurry R.β) (𝓝 (base, base)) (𝓝 0)
  pressure_jump : ∀ᶠ q : State × State in 𝓝 (base, base),
    pressure q.2 - pressure q.1 = a.z.dp (R.α q.1 q.2, q.1) + a.w.dp (R.β q.1 q.2, q.2)
  z_jump : ∀ᶠ q : State × State in 𝓝 (base, base),
    R.sz q.1 q.2 = a.z.ds (R.α q.1 q.2) q.1
  w_jump : ∀ᶠ q : State × State in 𝓝 (base, base),
    R.sw q.1 q.2 = a.w.ds (R.β q.1 q.2) q.2
end Curves
end LocalProfile
end PeriodicEuler
end

section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

/-- The slope separation, the speed and the entropy factors on the
physical box for the one-step estimate. -/
structure MeasuredBox (F : RiemannSolver) (base : State) where
  radius : ℝ
  positive : 0 < radius
  B : ℝ
  J : ℝ
  M : ℝ
  D : ℝ
  slope : ℝ
  one : 1 ≤ J
  nonneg : 0 ≤ D
  solver : SolverEstimates F (closedBall base radius) B J M D
  separated : ∀ x ∈ closedBall base radius, ∀ y ∈ closedBall base radius,
    ∃ d e : ℝ, 0 ≤ d ∧ 0 ≤ e ∧ 2 ≤ slope * (d + e) ∧
      pressure y - pressure x = e * F.β x y - d * F.α x y
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
namespace EntropyProduction

/-- The three Euler jump conditions in mass coordinates. -/
structure RankineHugoniot (G : Gas) (L R : State) (s : ℝ) : Prop where
  mass : s * (G.volumeAt R - G.volumeAt L) = velocity L - velocity R
  momentum : s * (velocity R - velocity L) = pressure R - pressure L
  energy : s * (G.energyAt R - G.energyAt L) =
    pressure R * velocity R - pressure L * velocity L
variable {G : Gas} {base L R : State} {s : ℝ}
section Scalar
variable {e p : ℝ → ℝ} {a b : ℝ}
end Scalar

/-- Uniform signed cubic identity. Neither the shock family nor bounds on
its speed are part of the input. -/
structure ProductionLaw (G : Gas) (V : Set State) (c C : ℝ) : Prop where
  positive : 0 < c
  upper_pos : 0 < C
  factor : ∀ {L R : State} {s : ℝ}, L ∈ V → R ∈ V → RankineHugoniot G L R s →
    ∃ k ∈ Icc c C, -s * (entropy R - entropy L) = k * (velocity L - velocity R) ^ 3
end EntropyProduction
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
namespace EntropySlice
open Budget EntropyProduction

abbrev Position := Ico (0 : ℝ) 1

abbrev Site := ℝ × Position
section Separation
end Separation
namespace Curves
end Curves

abbrev Variables := (ℝ × ℝ) × (ℝ × ℝ)

abbrev Observable := Variables → ℝ

structure Diffuse where
  μ : Measure Site
  value : Site → Variables
  dt : Site → Variables
  dx : Site → Variables
  range : Set Variables

def lift (G : Gas) (y : State) : Variables :=
  ((G.volumeAt y, entropy y), velocity y, pressure y)

def V : Observable := fun q => q.1.1

def S : Observable := fun q => q.1.2

def p : Observable := fun q => q.2.2

def T (G : Gas) (q : Variables) := deriv (fun y => G.energy (q.1.1, y)) q.1.2

/-- Conditions on the compact range used in the BV chain rule. The
pressure identity is needed only at diffuse precise values. -/
structure Thermo (G : Gas) (D : Diffuse) : Prop where
  smooth : ∀ q ∈ D.range, ContDiffAt ℝ 1 G.energy q.1
  positive : ∀ q ∈ D.range, 0 < T G q
  chart : ∀ᵐ z ∂D.μ, G.p (V (D.value z)) (S (D.value z)) = p (D.value z)
end EntropySlice
end PeriodicEuler
end

section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
namespace PhysicalTimes
open EntropyProduction EntropySlice
section Tests
end Tests
variable {G : Gas}
section Waves
variable {R : RiemannSolver} {l r : State} {s : ℝ}

/-- Classification in the actual solver coordinates. The stationary
case allows a nonzero entropy jump, and the zero case allows any speed. -/
inductive Single (R : RiemannSolver) (l r : State) (s : ℝ) : Prop
  | zero (same : l = r) (z : R.α l r = 0) (contact : R.k l r = 0) (w : R.β l r = 0)
  | contact (stationary : s = 0) (vel : velocity r = velocity l)
      (press : pressure r = pressure l) (jump : entropy r ≠ entropy l)
      (z : R.α l r = 0) (k : R.k l r = entropy r - entropy l) (w : R.β l r = 0)
  | z (neg : s < 0) (drop : velocity r < velocity l)
      (strength : R.α l r = velocity r - velocity l) (k : R.k l r = 0) (w : R.β l r = 0)
  | w (pos : 0 < s) (drop : velocity r < velocity l)
      (z : R.α l r = 0) (k : R.k l r = 0) (strength : R.β l r = velocity r - velocity l)
variable {u : Profile} {B d : ℝ}
end Waves
section ShockUniqueness
variable {base : State}
end ShockUniqueness
section Curves
variable {base : State} {a : LocalProfile.Curves G base} {R : RiemannSolver}

/-- Right end of the outgoing z curve through a prescribed left state. -/
def zEnd (a : LocalProfile.Curves G base) (q : ℝ × State) : State :=
  (velocity q.2 + q.1, pressure q.2 + a.z.dp q, entropy q.2 + a.z.ds q.1 q.2)

/-- Left end of the backward w curve through a prescribed right state. -/
def wStart (a : LocalProfile.Curves G base) (q : ℝ × State) : State :=
  (velocity q.2 - q.1, pressure q.2 - a.w.dp q, entropy q.2 - a.w.ds q.1 q.2)

/-- The physical content of the input curves. Only their own negative
branches have to solve RH. Exhaustion of admissible jumps is a theorem. -/
structure HugoniotCurves (a : LocalProfile.Curves G base) : Prop where
  z : ∀ᶠ q : ℝ × State in 𝓝 (0,base), q.1 < 0 →
    ∃ s < 0, RankineHugoniot G q.2 (zEnd a q) s
  w : ∀ᶠ q : ℝ × State in 𝓝 (0,base), q.1 < 0 →
    ∃ s > 0, RankineHugoniot G (wStart a q) q.2 s

/-- All local estimates and the jump classification on one closed ball. -/
structure Local (G : Gas) (R : RiemannSolver) (Ω : Set State) (c C B J M d : ℝ) : Prop where
  regular : ∀ x ∈ Ω, G.Regular x
  thermo : ∀ D : Diffuse, D.range ⊆ lift G '' Ω → (∀ᵐ z ∂D.μ, D.value z ∈ D.range) →
    Thermo G D
  law : ProductionLaw G Ω c C
  solver : SolverEstimates R Ω B J M d
  nonneg : 0 ≤ d
  classify : ∀ l ∈ Ω, ∀ r ∈ Ω, ∀ s, RankineHugoniot G l r s →
    velocity r ≤ velocity l → Single R l r s
end Curves
end PhysicalTimes
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace Sampling
open Acoustic
variable {x t y : ℝ}
variable {u : Profile}
variable {Ω : Set State} {F : State × State → ℝ} {L : ℝ}

/-- Diagonal derivative in the second state. Coefficients for the three
families are (1/2, ±1/2, 0) and (0, 0, 1). -/
def Diagonal (R : RiemannSolver) (Ω : Set State) (F : State × State → ℝ)
    (a b c : ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ w : State, fderiv ℝ F (p,p) (0, w) =
    a * velocity w + b * (R.speed p)⁻¹ * pressure w + c * entropy w
namespace Component
end Component

/-- Local solver hypotheses, uniform over the chart. The inverse bound
converts strengths into state distance, including at a compound jump. -/
structure RiemannChart (R : RiemannSolver) (Ω : Set State) (L K : ℝ) : Prop where
  w : Solver Ω (Function.uncurry R.β) L
  z : Solver Ω (Function.uncurry R.α) L
  contact : Solver Ω (Function.uncurry R.k) L
  dw : Diagonal R Ω (Function.uncurry R.β) (1/2) (1/2) 0
  dz : Diagonal R Ω (Function.uncurry R.α) (1/2) (-(1/2)) 0
  dc : Diagonal R Ω (Function.uncurry R.k) 0 0 1
  nonneg : 0 ≤ K
  inverse : ∀ p ∈ Ω, ∀ r ∈ Ω, dist p r ≤ K * (|R.β p r| + |R.α p r| + |R.k p r|)
end Sampling
end PeriodicEuler
end

section
open Filter Set Metric Asymptotics
open scoped Topology NNReal
namespace PeriodicEuler
variable {base : State} {G : Gas}
namespace LocalProfile.Curve
variable {m : ℝ} (b : Curve base m)
end LocalProfile.Curve
namespace LocalProfile.Curves
variable {a : Curves G base} {R : RiemannSolver}

/-- The two fixed-state tangents in `Curve` also hold at each nearby state,
with the sound speed evaluated at that state. -/
def Tangents (a : Curves G base) : Prop :=
  ∀ᶠ x in 𝓝 base, HasDerivAt (fun t => a.z.dp (t, x)) (-G.soundSpeed x) 0 ∧
    HasDerivAt (fun t => a.w.dp (t, x)) (G.soundSpeed x) 0
end LocalProfile.Curves
end PeriodicEuler
end

section
open Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
namespace WaveSplice
open Interaction
section Splice
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {b c : ℝ × E → ℝ}

/-- The pressure drop in the direction away from the prescribed state.
Use the shock factor c for compression and the rarefaction factor b otherwise. -/
def drop (b c : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  q.1 * (if q.1 < 0 then c q else b q)
end Splice
end WaveSplice
end PeriodicEuler
end

section
open Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
namespace WaveSplice
open Interaction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end WaveSplice
variable {G : Gas} {base : State}
open EntropyProduction

/-- Smooth pressure coefficients on both sides of zero. The extensions
obey their respective laws even for strengths of the opposite sign.
The z entropy factor is the positive coefficient on the shock branch. -/
def LocalProfile.Curves.SmoothBranches (a : LocalProfile.Curves G base) : Prop :=
  ∃ b c : ℝ × State → ℝ,
    ContDiffAt ℝ ∞ b (0,base) ∧ ContDiffAt ℝ ∞ c (0,base) ∧
    (∀ᶠ x in 𝓝 base, b (0,x) = G.soundSpeed x) ∧
    (∀ᶠ x in 𝓝 base, c (0,x) = G.soundSpeed x) ∧
    a.z.dp = -WaveSplice.drop b c ∧ a.w.dp = WaveSplice.drop b c ∧
    a.w.factor = -a.z.factor ∧
    (∀ᶠ q : ℝ × State in 𝓝 (0,base),
      (∫ p in pressure q.2..pressure q.2 - q.1 * b q,
        (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1) ∧
    ∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 < c q ∧ 0 < a.z.factor q ∧
      RankineHugoniot G q.2
        (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * a.z.factor q)
        (-c q) ∧
      RankineHugoniot G
        (velocity q.2 - q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * a.z.factor q)
        q.2 (c q)
end PeriodicEuler
end

section
open Filter
open scoped Topology
namespace PeriodicEuler
namespace PrefixLink
namespace CrossingGeometry
open scoped Classical

inductive Family
  | fast | contact | slow
end CrossingGeometry
end PrefixLink
end PeriodicEuler
end

section
open Metric Set MeasureTheory Filter
open scoped Topology ContDiff
namespace PeriodicEuler

/-- The same physical solver supplies the jump laws, the pressure
slopes, the signed sampling estimates, and the trace classification.
All statements are local, including agreement with the sound speed. -/
structure GasSolver (G : Gas) (base : State) where
  curves : LocalProfile.Curves G base
  hugoniot : PhysicalTimes.HugoniotCurves curves
  rare : ∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 ≤ q.1 →
    (∫ p in pressure q.2..pressure q.2 + curves.z.dp q,
      (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 ∧
    (∫ p in pressure q.2 - curves.w.dp q..pressure q.2,
      (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = q.1
  tangent : curves.Tangents
  smooth : curves.SmoothBranches
  factorZ : ContDiffAt ℝ ∞ curves.z.factor (0,base)
  factorW : ContDiffAt ℝ ∞ curves.w.factor (0,base)
  F : RiemannSolver
  solves : curves.Solves F
  box : MeasuredBox F base
  radius : ℝ
  positive : 0 < radius
  inside : radius ≤ box.radius
  speed : ∀ y ∈ closedBall base radius, F.speed y = G.soundSpeed y
  L : ℝ
  K : ℝ
  sampling : Sampling.RiemannChart F (closedBall base radius) L K
  c : ℝ
  C : ℝ
  B : ℝ
  J : ℝ
  M : ℝ
  D : ℝ
  one : 1 ≤ J
  cube : 1 ≤ D
  estimates : PhysicalTimes.Local G F (closedBall base radius) c C B J M D
end PeriodicEuler
end

section
open Set Metric Filter
open scoped Topology
namespace PeriodicEuler
namespace LaunchSpeeds
open PrefixLink.CrossingGeometry Family
open scoped Classical

def characteristic (G : Gas) (a : Family) (y : State) : ℝ :=
  match a with
  | slow => -G.soundSpeed y
  | contact => 0
  | fast => G.soundSpeed y
end LaunchSpeeds
end PeriodicEuler
end

section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory
open scoped Topology ENNReal
namespace RectBV

abbrev Point := ℝ × ℝ

def box (H : ℝ) := Ioo (0:ℝ) H ×ˢ Ioo (0:ℝ) 2

def support (ψ : ScalarField) (a b : ℝ) : Prop :=
  ∃ A B : Set ℝ, IsCompact A ∧ IsCompact B ∧ A ⊆ Ioo a b ∧ B ⊆ Ioo 0 2 ∧
    ∀ t x, t ∉ A ∨ x ∉ B → ψ t x = 0

/-- Upper bound in the dual definition of the variation of the
distributional time derivative of one scalar component. -/
def timeTest (u : ScalarField) (a b M : ℝ) : Prop :=
  ∀ ψ : ScalarField, ContDiff ℝ 1 (Function.uncurry ψ) → support ψ a b →
    (∀ t x, |ψ t x| ≤ 1) →
    |∫ t in a..b, ∫ x in (0:ℝ)..2, u t x * deriv (fun r => ψ r x) t| ≤ M

def coord : Fin 3 → State → ℝ := ![velocity, pressure, entropy]

/-- Input data for the directional BV criterion. Pointwise variation
of the spatial sections bounds their essential variation. -/
structure Domain (U : Flow) (V : Set State) (H : ℝ) : Prop where
  positive : 0 < H
  compact : IsCompact V
  inside : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc (0:ℝ) 2, U t x ∈ V
  measurable : Measurable (fun z : ↥(Icc (0:ℝ) H) × ℝ => U z.1 z.2)
  space : ∃ K : ℝ, ∀ t ∈ Icc 0 H, eVariationOn (U t) (Icc 0 2) ≤ ENNReal.ofReal K
  time : ∃ M : ℝ, ∀ i, timeTest (field U (coord i)) 0 H M

/-- Common jump data and diffuse derivative for the state. Length
denotes Euclidean arclength on the jump set. The normal is oriented
to have nonnegative spatial component. -/
structure Data where
  μ : Measure Point
  value : Point → State
  dt : Point → State
  dx : Point → State
  J : Set Point
  length : Measure Point
  plus : Point → State
  minus : Point → State
  nt : Point → ℝ
  nx : Point → ℝ
namespace Data
variable (D : Data)

def diffuse (f g : State → ℝ) (z : Point) :=
  fderiv ℝ f (D.value z) (D.dt z) + fderiv ℝ g (D.value z) (D.dx z)

def density (f g : State → ℝ) (z : Point) :=
  D.nt z * (f (D.plus z) - f (D.minus z)) + D.nx z * (g (D.plus z) - g (D.minus z))

def weight (i : Fin 3) (z : Point) :=
  ENNReal.ofReal |D.nt z * (coord i (D.plus z) - coord i (D.minus z))|

def spatial := D.length.withDensity (fun z => ENNReal.ofReal (D.nx z))

/-- Spatial sections and side traces of the precise representative
as in the slicing theorem. The representative need agree with the
given function only almost everywhere in space. -/
def Section (u : Profile) (t : ℝ) : Prop :=
  ∃ v : Profile, v =ᵐ[volume.restrict (Ioo (0:ℝ) 2)] u ∧
    ∀ x ∈ Ioo (0:ℝ) 2, ((t,x) ∈ D.J ↔ ¬ ContinuousAt v x) ∧
      ((t,x) ∈ D.J → 0 < D.nx (t,x) ∧ D.plus (t,x) ≠ D.minus (t,x) ∧
        Tendsto v (𝓝[>] x) (𝓝 (D.plus (t,x))) ∧
        Tendsto v (𝓝[<] x) (𝓝 (D.minus (t,x))))

/-- Distributional derivative of a pair of Lipschitz C¹ observables.
Only tests supported in the open rectangle occur. -/
def Formula (U : Flow) (H : ℝ) : Prop :=
  ∀ f g : State → ℝ, ContDiff ℝ 1 f → (∃ L, LipschitzWith L f) →
    ContDiff ℝ 1 g → (∃ L, LipschitzWith L g) →
    Integrable (D.diffuse f g) D.μ ∧ Integrable (D.density f g) D.length ∧
      ∀ ψ : ScalarField, ContDiff ℝ 1 (Function.uncurry ψ) → support ψ 0 H →
        -WeakPeriod.localIntegral (field U f) (field U g) ψ H =
          (∫ z, ψ z.1 z.2 * D.diffuse f g z ∂D.μ) +
          (∫ z, ψ z.1 z.2 * D.density f g z ∂D.length)

/-- Slicing, Volpert chain rule and the coarea formula for projection
onto the time axis. The bound for one jump column follows from the
variation of the corresponding scalar derivative on the open strip. -/
structure Split (U : Flow) (V : Set State) (H : ℝ) : Prop where
  disjoint : D.μ ⟂ₘ D.length
  precise : ∀ᵐ z ∂D.μ, z ∈ box H ∧ D.value z ∈ V
  jumps : ∀ᵐ z ∂D.length, z ∈ box H ∧ z ∈ D.J ∧ D.plus z ≠ D.minus z ∧
    0 ≤ D.nx z ∧ D.nt z ^ 2 + D.nx z ^ 2 = 1
  measurable : Measurable D.nx
  weight_measurable : ∀ i, Measurable (D.weight i)
  time : ∀ (i : Fin 3) (a b M : ℝ), 0 ≤ a → a ≤ b → b ≤ H →
    timeTest (field U (coord i)) a b M →
    D.length.withDensity (D.weight i) (Prod.fst ⁻¹' Ioo a b) ≤ ENNReal.ofReal M
  sections : ∀ᵐ t ∂volume.restrict (Ioo 0 H), D.Section (U t) t
  coarea : ∀ A : Set Point, MeasurableSet A →
    D.spatial A = ∫⁻ t in Icc 0 H, ∑' x : ℝ,
      if (t,x) ∈ A ∧ (t,x) ∈ D.J then (1 : ℝ≥0∞) else 0
  formula : D.Formula U H
end Data

/-- The only BV input on the plane. See the guide for correspondence
with Ambrosio, Fusco and Pallara, Chapters 2 and 3. -/
def Theory : Prop :=
  ∀ (U : Flow) (V : Set State) (H : ℝ), Domain U V H → ∃ D : Data, D.Split U V H
end RectBV
end PeriodicEuler
end

section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory WeakPeriod
open scoped Topology
namespace LineTest

def supported (φ : ScalarField) (T : ℝ) :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ RectBV.support φ 0 T
end LineTest
end PeriodicEuler
end

section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize FrontConvergence Budget MeasureTheory
open scoped Topology
variable {G : Gas} {base : State} {R C : ℝ}

/-- The norm and the variation in the line estimates are measured in
the conserved variables (specific volume, momentum, total energy).
A constant far state need not have integrable norm on the whole line. -/
def conservedProfile (G : Gas) (u : Profile) := conserved G ∘ u

/-- Compact perturbations of the far state, with right traces fixed. -/
def LineStart (G : Gas) (base : State) (δ : ℝ) (u : Profile) : Prop :=
  (∀ x, ContinuousWithinAt u (Ici x) x) ∧
  (∀ x, dist (u x) base ≤ δ) ∧
  eVariationOn (conservedProfile G u) univ ≤ ENNReal.ofReal δ ∧
  (∃ l r : ℝ, l ≤ r ∧ ∀ x, x ∉ Icc l r → u x = base)
end PeriodicEuler
end

section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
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

section
open MeasureTheory Set
namespace PeriodicEuler
open Budget

/-- Supremum of the gains in mean entropy, measured from the initial slice. -/
def entropyGainSup (U : Flow) (I : Set ℝ) : ℝ :=
  sSup ((fun t => periodEntropy U t - periodEntropy U 0) '' I)

/-- The unit windows include both endpoints. A null window has peak zero. -/
def unitPeaks (W : ℝ → Waves) (B : ℝ) (D : Set ℝ) (n : ℕ) : ℝ :=
  peak (clusterSize W B) (window D n (n + 1))
end PeriodicEuler
end

section
open Set MeasureTheory Filter Metric
namespace PeriodicEuler
open Budget

/-- The interior estimate holds for almost every t with 1 ≤ t and
t+1 in D. The sums use peak windows in D and the supremum of entropy
gain on I. Both budgets include the cubic acoustic cap a³. -/
structure ClusterEstimates (U : Flow) (W : ℝ → Waves) (B C C' a k δ : ℝ)
    (D I : Set ℝ) : Prop where
  interior : ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ∈ D →
    ∃ P, IsPeak (clusterSize W B) (window D (t-1) (t+1)) P ∧
      clusterSize W B t ≤ C * (periodEntropy U (t+1) - periodEntropy U t) +
        C * (k+a^2)^3 * P
  peaks : ∀ n : ℕ, IsPeak (clusterSize W B) (window D n (n+1)) (unitPeaks W B D n)
  empty : ∀ n : ℕ, volume (window D n (n+1)) = 0 → unitPeaks W B D n = 0
  summable : Summable (unitPeaks W B D)
  sharp : (∑' n, unitPeaks W B D n) ≤ C * (entropyGainSup U I + a^3)
  budget : C * (entropyGainSup U I + a^3) ≤ C' * (δ^2 + a^3)
end PeriodicEuler
end

section
open MeasureTheory Filter Set Metric
namespace PeriodicEuler

/-- At a compound jump both wave strengths are measured by the full
Riemann solution, even when the two velocity increments cancel. -/
def CompoundDecay (F : RiemannSolver) (U : Flow) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ x : ℝ,
    |F.β (Function.leftLim (U t) x) (U t x)| +
      |F.α (Function.leftLim (U t) x) (U t x)| ≤ ε

/-- The entropy limit, the variation ceiling, and the rates refer to
the same representative of the limiting entropy. -/
structure LongEstimates (U : Flow) (S : ℝ → ℝ) (C E δ : ℝ) : Prop where
  limit : EntropyLimit U S
  ceiling : variation S ≤ variation (field U entropy 0) + E*δ^2
  rates : ∀ t > 0, RatesAt U S (C * (variation S + 1/t)) (C * (variation S + 1/t)^2) t
  constant : variation S = 0 → ConvergesToConstant U
  initial : variation (field U entropy 0) = 0 → ∀ t > 0,
    variation (field U velocity t) + variation (field U pressure t) ≤ 2*(C*E)*(δ^2+1/t)
variable {G : Gas} {base : State}

/-- Uniform conclusions along a specified trajectory of the chosen
line solver, including the all-time global bound. -/
structure AsymptoticsOn (m : GasSolver G base) (u : Profile) (U : Flow) (r C E δ : ℝ) : Prop where
  global : GlobalBound G u U (C*δ)
  confined : ∀ t ≥ 0, ∀ x, U t x ∈ closedBall base r
  time : RightL1 U
  shocks : CompoundDecay m.F U
  decay : ShockDecay U
  entropy : ∃ S, LongEstimates U S C E δ
end PeriodicEuler
end

section
open MeasureTheory Set Filter Metric
namespace PeriodicEuler
open Budget
variable {G : Gas} {base : State}
namespace Neighbourhood
end Neighbourhood

/-- The state neighbourhood γ is fixed before B. The maximal flow
must satisfy the stated controls with nonnegative caps adding to at
most η. The initial distances must be bounded by both γ and δ. -/
def ClusterOn (L : LineInput G base) (F : RiemannSolver) (γ B : ℝ) : Prop :=
  ∃ C C' η : ℝ, 0 < C ∧ 0 < C' ∧ 0 < η ∧
    ∀ a k δ, 0 ≤ a → 0 ≤ k → a+k ≤ η →
    ∀ u : Profile, (∀ x, dist (u x) base ≤ γ) → (∀ x, dist (u x) base ≤ δ) → ∀ U R, MaximalFlow L u U R →
      (∀ T > 0, Controlled G U (soundMass (F.W U)) (F.K U) a k T →
        ClusterEstimates U (F.W U) B C C' a k δ (Icc 0 T) (Ico 0 T)) ∧
      ((∀ T ≥ 0, Controlled G U (soundMass (F.W U)) (F.K U) a k T) →
        ClusterEstimates U (F.W U) B C C' a k δ (Ici 0) (Ici 0))
end PeriodicEuler
end

section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler
open Budget
open scoped ContDiff

def lineFlux (z : State) : State := (-velocity z, pressure z, pressure z * velocity z)
end PeriodicEuler
end

section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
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

/-- Published line theory specialized to a system in Euler coordinates.
The chart, characteristic conditions and entropy requirements in
`EulerFields` are verified from the gas law. The input includes the
elementary Riemann problem for this same Cauchy solution. -/
def CauchyTheory (G : Gas) (base : State) : Prop :=
  EulerFields G base → ∃ r₀ > (0:ℝ), ∀ R ∈ Ioc (0:ℝ) r₀,
    ∃ a : Cauchy G base R, Nonempty a.Elementary
end PeriodicEuler
end

open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
variable {G : Gas} {base : State}

/-- Every unit line run used in the periodic construction is an actual
orbit of one Cauchy solver with the elementary Riemann property. -/
def FromCauchy (L : LineInput G base) : Prop :=
  ∃ R > (0:ℝ), ∃ q : Cauchy G base R, Nonempty q.Elementary ∧
    ∀ V, L.line V → LineStart G base q.δ (V 0) ∧
      ∀ t ∈ Icc (0:ℝ) 1, V t = q.S (V 0) t

/-- For Small data at scale δ, the initial slice qualifies for a short
step. Any reached slice with combined mass at most ε qualifies as well.
The constants are fixed before the density threshold B ≥ 1. -/
def ShortEntropyOn (L : LineInput G base) (F : RiemannSolver) (δ ε c₀ C : ℝ) : Prop :=
  ∀ u : Profile, Small base u δ → ∀ U S, MaximalFlow L u U S →
    soundMass (F.W U) 0 + F.K U 0 ≤ ε ∧
    ∀ t ∈ S, soundMass (F.W U) t + F.K U t ≤ ε →
      ∀ B ≥ (1:ℝ), Icc t (t + c₀ / B) ⊆ S ∧
        ∀ v ∈ Icc t (t + c₀ / B),
          VarLe (field U entropy v - field U entropy t) (C * clusterSize (F.W U) B t)

/- The five applications below use Gas.Regular. It requires positive
specific volume at the base and a smooth strictly convex energy locally,
with positive temperature, negative first and positive second pressure
derivatives in volume at fixed entropy and a continuous local inverse
volume chart. Small means right-continuous BV data of period one with
both supremum distance and total variation bounded by the given small
nonnegative size. Global bounds apply for t ≥ 0 and rate bounds for t > 0. -/

/-- Global existence and the large-time bounds of Theorems 1.1, 5.4 and
5.5 for Small data and a regular gas given the Cauchy and planar BV theories. -/
theorem globalEuler (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    CombinedClaim G base := by sorry

/-- Theorems 4.1, 5.4 and 5.5 and Corollary 4.2 for a regular gas given
the Cauchy and planar BV theories. One solver and initial neighbourhood
work for all B ≥ B₀ ≥ 1. ClusterOn requires the B-dependent wave controls.
The global conclusion for Small data uses a single entropy limit. -/
theorem periodicEuler (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      ∃ γ > (0:ℝ), γ ≤ r ∧ ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn L m.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow L u U (Ici 0) ∧ AsymptoticsOn m u U r C E δ := by sorry

/-- Given gas regularity and the Cauchy and planar BV theories,
Small data give a global trajectory. Its quadratic peak sum is for
B ≥ B₀ and δ ≤ dB(B). The short step has its own data and wave thresholds. -/
theorem globalClusters (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      (∃ d ε c₀ H : ℝ, 0 < d ∧ d ≤ r ∧ d ≤ L.smallRadius ∧ 0 < ε ∧ 0 < c₀ ∧ 0 < H ∧
        ShortEntropyOn L m.F d ε c₀ H) ∧
      ∃ γ > (0:ℝ), γ ≤ r ∧ ∃ B₀ ≥ (1:ℝ), (∀ B ≥ B₀, ClusterOn L m.F γ B) ∧
      ∃ d C E A : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧ 0 < A ∧
      ∃ dB c c' : ℝ → ℝ,
      (∀ B ≥ B₀, 0 < dB B ∧ dB B ≤ d ∧ 0 < c B ∧ 0 < c' B) ∧
      ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
        ∃ U : Flow, MaximalFlow L u U (Ici 0) ∧ AsymptoticsOn m u U r C E δ ∧
          (∀ t ≥ 0, WaveBounds (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) t) ∧
          (∀ T ≥ 0, Controlled G U (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) T) ∧
          ∀ B ≥ B₀, δ ≤ dB B →
            ClusterEstimates U (m.F.W U) B (c B) (c' B) (A*δ) (A*δ) δ (Ici 0) (Ici 0) ∧
            (∑' n, unitPeaks (m.F.W U) B (Ici 0) n) ≤ c' B * (1 + A^3) * δ^2 := by sorry

/-- Lemma 4.8 for a regular gas given the Cauchy theory. For Small data
at the stated scale, every reached time with combined wave mass at most
ε admits the closed step of length c₀/B, for all B ≥ 1. This includes
a starting sound mass of zero. -/
theorem shortEntropy (gas : G.Regular base) (line : CauchyTheory G base) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      ∃ δ ε c₀ C : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ u : Profile, Small base u δ →
        ∃ U S, MaximalFlow L u U S ∧ soundMass (m.F.W U) 0 + m.F.K U 0 ≤ ε ∧
          ∀ t ∈ S, ∀ a k : ℝ, a+k ≤ ε →
            WaveBounds (soundMass (m.F.W U)) (m.F.K U) a k t →
            ∀ B ≥ (1:ℝ), Icc t (t + c₀ / B) ⊆ S ∧
              ∀ v ∈ Icc t (t + c₀ / B),
                VarLe (field U entropy v - field U entropy t)
                  (C * clusterSize (m.F.W U) B t) := by sorry

open Budget

/-- Entropy variation created by shocks (Proposition 5.1) for a regular gas
given the Cauchy and planar BV theories. For Small data one maximal
solution has the large-time estimates and both production bounds. On a finite
window the entropy supremum excludes the right endpoint, but the variation
estimate includes it. All constants precede the data and the time horizon. -/
theorem createdEntropy (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      ∃ d C E A C₁ C₂ : ℝ, 0 < d ∧ d ≤ r ∧ 0 < C ∧ 0 < E ∧ 0 < A ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
        ∃ U : Flow, MaximalFlow L u U (Ici 0) ∧ AsymptoticsOn m u U r C E δ ∧
          (∀ t ≥ 0, WaveBounds (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) t) ∧
          0 ≤ entropyGainSup U (Ici 0) ∧
          C₁ * (entropyGainSup U (Ici 0) + A^3 * δ^3) ≤ C₂ * δ^2 ∧
          (∀ t ≥ 0, VarLe (field U entropy t - field U entropy 0)
            (C₁ * (entropyGainSup U (Ici 0) + A^3 * δ^3))) ∧
          ∀ T > 0, 0 ≤ entropyGainSup U (Ico 0 T) ∧
            entropyGainSup U (Ico 0 T) ≤ entropyGainSup U (Ici 0) ∧
            C₁ * (entropyGainSup U (Ico 0 T) + A^3 * δ^3) ≤ C₂ * δ^2 ∧
            ∀ t ∈ Icc 0 T, VarLe (field U entropy t - field U entropy 0)
              (C₁ * (entropyGainSup U (Ico 0 T) + A^3 * δ^3)) := by sorry

end PeriodicEuler
end
end
