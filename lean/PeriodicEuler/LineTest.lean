-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Rectangle
public import PeriodicEuler.SliceBox

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory WeakPeriod
open scoped Topology
namespace LineTest
set_option autoImplicit false

def CompactSpace (φ : ScalarField) :=
  ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (0:ℝ) 2 ∧ ∀ t x, x ∉ K → φ t x = 0

def inequality (u v ψ : ScalarField) (T : ℝ) :=
  localIntegral u v ψ T ≤ localPair u ψ T - localPair u ψ 0

def supported (φ : ScalarField) (T : ℝ) :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ RectBV.support φ 0 T

def inner (u v ψ : ScalarField) (T : ℝ) :=
  ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → (∀ t, 0 ≤ η t) →
    (∃ A : Set ℝ, IsCompact A ∧ A ⊆ Ioo (0:ℝ) T ∧ ∀ t ∉ A, η t = 0) →
    localIntegral u v (fun t x => η t * ψ t x) T ≤ 0

structure Window (u v : ScalarField) (T : ℝ) : Prop where
  density : IntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 2)
  flux : IntegrableOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 2)
  slices : ∀ t ∈ Icc 0 T, IntegrableOn (u t) (Icc 0 2)
  traces : ∀ t ∈ Icc 0 T, IntegrableOn (v t) (Icc 0 2)
  moving : ∀ ψ, LocalTest ψ → AbsolutelyContinuousOnInterval (localPair u ψ) 0 T

/-- Spatial cutoff on the open interval. The distance to its two
ends is enough to absorb the growth of the derivative. -/
structure Cut where
  η : ℕ → ℝ → ℝ
  smooth : ∀ n, ContDiff ℝ 1 (η n)
  support : ∀ n, ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (0:ℝ) 2 ∧ ∀ x ∉ K, η n x = 0
  range : ∀ n x, η n x ∈ Icc (0:ℝ) 1
  bound : ∃ C : ℝ, ∀ n, ∀ x ∈ Icc (0:ℝ) 2, |deriv (η n) x| * min x (2-x) ≤ C
  fixed : ∀ x ∈ Ioo (0:ℝ) 2, ∀ᶠ n in atTop, η n =ᶠ[𝓝 x] fun _ => 1

end LineTest

end PeriodicEuler
end
end
