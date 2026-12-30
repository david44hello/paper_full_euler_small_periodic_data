-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTimeEnds
public import PeriodicEuler.LineSpaceEnds
public import PeriodicEuler.LineSpaceCut
public import PeriodicEuler.LinePairAC
public import PeriodicEuler.Cauchy

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

open WeakPeriod
namespace LineTest
variable {u v ψ : ScalarField} {T : ℝ}

/-- Interior entropy inequalities pass first to time traces for a
fixed spatial cutoff, and then to all tests vanishing at the ends. -/
theorem Window.transfer (w : Window u v T) (ht : 0 < T) (test : LocalTest ψ)
    (p : Prop) (sign : p → ∀ t x, 0 ≤ ψ t x)
    (law : ∀ φ, supported φ T → (p → ∀ t x, 0 ≤ φ t x) → localIntegral u v φ T ≤ 0) :
    inequality u v ψ T := by
  obtain ⟨c⟩ := exists_cut
  apply w.spatial ht test c
  intro n
  obtain ⟨B,hb,ib,out⟩ := c.support n
  have zero := out 0 (fun h => (lt_irrefl _) (ib h).1)
  have last := out 2 (fun h => (lt_irrefl _) (ib h).2)
  let φ : ScalarField := fun t x => c.η n x * ψ t x
  have loc : LocalTest φ :=
    ⟨((c.smooth n).comp contDiff_snd).mul test.1,fun t => by simp [φ,zero,last]⟩
  apply w.endpoints ht loc
  rintro η smooth hn ⟨A,ha,ia,off⟩
  apply law
  · refine ⟨(smooth.comp contDiff_fst).mul loc.1,A,B,ha,hb,ia,ib,?_⟩
    rintro t x (h|h)
    · simp only [off t h,zero_mul]
    · simp only [φ,out x h,zero_mul,mul_zero]
  exact fun h t x => mul_nonneg (hn t) (mul_nonneg (c.range n x).1 (sign h t x))

theorem Window.balance (w : Window u v T) (ht : 0 < T)
    (law : ∀ φ, supported φ T → localIntegral u v φ T = 0) (ψ : ScalarField) (test : LocalTest ψ) :
    localPair u ψ T - localPair u ψ 0 = localIntegral u v ψ T := by
  have bound (φ : ScalarField) (h : LocalTest φ) :=
    w.transfer ht h False (fun e => e.elim) (fun g hg _ => (law g hg).le)
  have h : LocalTest (fun t x => -ψ t x) :=
    ⟨test.1.neg,fun t => by simp only [(test.2 t).1,(test.2 t).2,neg_zero,and_self]⟩
  have n := bound _ h
  have dx (t : ℝ) : deriv (fun x => -ψ t x) = fun x => -deriv (ψ t) x := by
    funext x
    have d : Differentiable ℝ (ψ t) :=
      (test.1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    exact (d x).hasDerivAt.neg.deriv
  have dt (x : ℝ) (t : ℝ) :
      deriv (fun r => -ψ r x) t = -deriv (fun r => ψ r x) t := by
    have d : Differentiable ℝ (fun r => ψ r x) :=
      (test.1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    exact (d t).hasDerivAt.neg.deriv
  simp only [inequality, localPair, localIntegral, timeTerm, dx, dt, mul_neg,
    intervalIntegral.integral_neg] at n
  refine le_antisymm ?_ (bound ψ test)
  unfold localPair localIntegral timeTerm
  linarith only [n]

theorem window_of_bounds {U : Flow} {V : Set State} {K : ℝ} {f g : State → ℝ} (ht : 0 ≤ T)
    (bv : ∀ t ∈ Icc 0 T, BoundedVariationOn (U t) univ)
    (time : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, gap 0 2 (U s) (U t) ≤ K * |s-t|)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ V) (compact : IsCompact V)
    (meas : Measurable (fun p : ↥(Icc (0:ℝ) T) × ℝ => U p.1 p.2))
    (sf : ∀ y ∈ V, ContDiffAt ℝ 1 f y) (sg : ∀ y ∈ V, ContDiffAt ℝ 1 g y) :
    Window (field U f) (field U g) T := by
  have obs {a : State → ℝ} (sa : ∀ y ∈ V, ContDiffAt ℝ 1 a y) :=
    Slab.field_integrableOn (W := Icc (0:ℝ) 2) isCompact_Icc inside compact
      (f := a) (fun y hy => (sa y hy).continuousAt.continuousWithinAt) meas
  obtain ⟨i,j⟩ := obs sf
  obtain ⟨k,l⟩ := obs sg
  exact ⟨i,k,j,l,fun _ h => pairing ht bv time inside compact sf h⟩

end LineTest

/-- Recover the conservation laws and the sign up to and including
both time endpoints from the distributional source formulation. -/
theorem InteriorLaws.restore {U : Flow} {T K : ℝ} {V : Set State} (ht : 0 ≤ T)
    (laws : 0 < T → InteriorLaws G U T)
    (bv : ∀ t ∈ Icc 0 T, BoundedVariationOn (U t) univ)
    (time : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, gap 0 2 (U s) (U t) ≤ K * |s-t|)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ V) (compact : IsCompact V)
    (meas : Measurable (fun p : ↥(Icc (0:ℝ) T) × ℝ => U p.1 p.2))
    (smooth : ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)), ∀ x ∈ V, ContDiffAt ℝ 1 f x) :
    LineBalance G U T := by
  rcases ht.eq_or_lt with e|pos
  · subst T
    constructor <;> intros <;> simp [localIntegral,timeTerm]
  have obs {f g : State → ℝ} := LineTest.window_of_bounds (f := f) (g := g)
    pos.le bv time inside compact meas
  have vel := smooth velocity (by simp)
  have pres := smooth pressure (by simp)
  have mass := obs (smooth G.volumeAt (by simp)) (g := fun z => -velocity z)
    (fun y hy => (vel y hy).neg)
  have energy := obs (smooth G.energyAt (by simp))
    (smooth (fun z => pressure z * velocity z) (by simp))
  have ent := obs (smooth entropy (by simp)) (g := fun _ => 0)
    (fun _ _ => contDiffAt_const)
  exact ⟨mass.balance pos (laws pos).mass, (obs vel pres).balance pos (laws pos).momentum,
    energy.balance pos (laws pos).energy,
    fun _ test sign => ent.transfer pos test True (fun _ => sign)
      (fun φ h m => (laws pos).entropyLaw φ h (m trivial))⟩

end PeriodicEuler
end
end
