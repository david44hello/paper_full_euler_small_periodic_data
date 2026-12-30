-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineRecovery
public import PeriodicEuler.LocalContinuity
public import PeriodicEuler.LocalFinite
public import PeriodicEuler.LineFanData
public import PeriodicEuler.PhysicalPath

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize FrontConvergence Budget MeasureTheory
open scoped Topology
set_option autoImplicit false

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

/-- Local balances against tests vanishing at the two spatial ends.
The integrability of their terms is derived from the chart bounds. -/
structure LineBalance (G : Gas) (U : Flow) (T : ℝ) : Prop where
  mass : ∀ ψ, WeakPeriod.LocalTest ψ →
    WeakPeriod.localPair (field U G.volumeAt) ψ T - WeakPeriod.localPair (field U G.volumeAt) ψ 0 =
      WeakPeriod.localIntegral (field U G.volumeAt) (field U (fun q => -velocity q)) ψ T
  momentum : ∀ ψ, WeakPeriod.LocalTest ψ →
    WeakPeriod.localPair (field U velocity) ψ T - WeakPeriod.localPair (field U velocity) ψ 0 =
      WeakPeriod.localIntegral (field U velocity) (field U pressure) ψ T
  energy : ∀ ψ, WeakPeriod.LocalTest ψ →
    WeakPeriod.localPair (field U G.energyAt) ψ T - WeakPeriod.localPair (field U G.energyAt) ψ 0 =
      WeakPeriod.localIntegral (field U G.energyAt) (field U (fun q => pressure q * velocity q)) ψ T
  entropyLaw : ∀ ψ, WeakPeriod.LocalTest ψ → (∀ t x, 0 ≤ ψ t x) →
    WeakPeriod.localIntegral (field U entropy) (fun _ _ => 0) ψ T ≤
      WeakPeriod.localPair (field U entropy) ψ T - WeakPeriod.localPair (field U entropy) ψ 0

/-- The restrictions of a small-variation semigroup to unit time.
All states are expressed using the chart of the gas. The semigroup
uses the same invariant domain at every time and spatial translate. -/
structure SmallSemigroup (G : Gas) (base : State) (R : ℝ) where
  dom : Set Profile
  S : Profile → Flow
  δ : ℝ
  speed : ℝ
  M : ℝ
  radius : 0 < δ
  nonneg : 0 ≤ speed
  bound : 0 ≤ M
  small : ∀ u, LineStart G base δ u → u ∈ dom
  right : ∀ u ∈ dom, ∀ x, ContinuousWithinAt u (Ici x) x
  inside : ∀ u ∈ dom, ∀ x, u x ∈ closedBall base R
  tv : ∀ u ∈ dom, eVariationOn (conservedProfile G u) univ ≤ ENNReal.ofReal M
  initial : ∀ u ∈ dom, S u 0 = u
  invariant : ∀ u ∈ dom, ∀ t ∈ Icc (0:ℝ) 1, S u t ∈ dom
  compose : ∀ u ∈ dom, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ 1 → S (S u s) t = S u (s+t)
  shift : ∀ u ∈ dom, ∀ r : ℝ, (fun x => u (x+r)) ∈ dom ∧
    ∀ t ∈ Icc (0:ℝ) 1, S (fun x => u (x+r)) t = fun x => S u t (x+r)
  time : ∀ u ∈ dom, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ a b : ℝ, a ≤ b →
    gap a b (conservedProfile G (S u s)) (conservedProfile G (S u t)) ≤ M * |s-t|
  stability : ∀ u ∈ dom, ∀ v ∈ dom, ∀ a b t : ℝ, t ∈ Icc (0:ℝ) 1 →
    a + speed*t ≤ b - speed*t →
    gap (a+speed*t) (b-speed*t) (conservedProfile G (S u t)) (conservedProfile G (S v t)) ≤
      M * gap a b (conservedProfile G u) (conservedProfile G v)
  measurable : ∀ u ∈ dom, ∀ T ∈ Icc (0:ℝ) 1,
    Measurable (fun p : ↥(Icc (0:ℝ) T) × ℝ => S u p.1 p.2)
  solution : ∀ u ∈ dom, ∀ T ∈ Icc (0:ℝ) 1, LineBalance G (S u) T

namespace SmallSemigroup
variable (a : SmallSemigroup G base R)

/-- Extend constantly to negative times and times after one. This gives
a representative for which covariance is literal on the whole time axis. -/
def path (u : Profile) : Flow := fun t => a.S u (clampAt 0 1 t)

def member (P : Flow) : Prop := ∃ u ∈ a.dom, P = a.path u

theorem path_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (u : Profile) : a.path u t = a.S u t := by
  rw [path,clamp_eq ht]

theorem at_start {u : Profile} (hu : u ∈ a.dom) : a.path u 0 = u := by
  rw [a.path_eq ⟨le_rfl,zero_le_one⟩,a.initial u hu]

theorem path_mem {P : Flow} (hP : a.member P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : P t ∈ a.dom := by
  obtain ⟨u,hu,rfl⟩ := hP
  rw [a.path_eq ht]
  exact a.invariant _ hu _ ht

theorem resumption {P : Flow} (hP : a.member P) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ Q, a.member Q ∧ EqOn Q (fun t => P (s+t)) (Icc 0 (1-s)) := by
  obtain ⟨u,hu,rfl⟩ := hP
  refine ⟨a.path (a.S u s),⟨_,a.invariant _ hu _ hs,rfl⟩,?_⟩
  intro t ht
  have h : s+t ≤ 1 := (le_sub_iff_add_le'.mp ht.2)
  change a.path _ _ = a.path _ _
  rw [a.path_eq ⟨ht.1,ht.2.trans (sub_le_self _ hs.1)⟩,
    a.path_eq ⟨add_nonneg hs.1 ht.1,h⟩,a.compose _ hu s t hs.1 ht.1 h]

theorem translate {P : Flow} (hP : a.member P) (r : ℝ) :
    a.member (fun t x => P t (x+r)) := by
  obtain ⟨u,hu,rfl⟩ := hP
  obtain ⟨ok,eq⟩ := a.shift u hu r
  refine ⟨_,ok,funext fun t => ?_⟩
  exact (eq _ ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩).symm

end SmallSemigroup

end PeriodicEuler
end
end
