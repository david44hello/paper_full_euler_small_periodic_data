-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WeakPeriod

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open WeakPeriod

private theorem slice_fold_deriv {g f : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hf : Differentiable ℝ f)
    (he : ∀ y ∈ Icc (0 : ℝ) 1, g y + g (y + 1) = f y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv g x + deriv g (x + 1) = deriv f x := by
  have htrans : HasDerivAt (fun y : ℝ => y + 1) 1 x :=
    (hasDerivAt_id' x).add_const (1 : ℝ)
  have hshift : HasDerivAt (fun y : ℝ => g (y + 1))
      (deriv g (x + 1)) x := by
    simpa only [Function.comp_def, mul_one] using
      ((hg (x + 1)).hasDerivAt.comp x htrans)
  have hsum : HasDerivAt (fun y => g y + g (y + 1))
      (deriv g x + deriv g (x + 1)) x :=
    (hg x).hasDerivAt.add hshift
  have hw : HasDerivWithinAt f (deriv g x + deriv g (x + 1))
      (Icc (0 : ℝ) 1) x := by
    apply hsum.hasDerivWithinAt.congr
    · intro y hy
      exact (he y hy).symm
    · exact (he x hx).symm
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) x :=
    uniqueDiffOn_Icc zero_lt_one x hx
  exact (hw.derivWithin hu).symm.trans
    ((hf x).hasDerivAt.hasDerivWithinAt.derivWithin hu)

theorem WeakPeriod.fold_cut {u v φ : ScalarField} {H : ℝ} {η : ℝ → ℝ}
    (b : Fields u v H) (test : Test φ)
    (smooth : ContDiff ℝ 1 η) (left : η 0 = 0) (right : η 2 = 0)
    (split : ∀ x ∈ Icc (0:ℝ) 1, η x + η (x+1) = 1) :
    localIntegral u v (fun t x => η x * φ t x) H = weakIntegral u v φ H := by
  let ψ : ScalarField := fun t x => η x * φ t x
  have hψ : LocalTest ψ := by
    constructor
    · have hη : ContDiff ℝ 1 (fun p : ℝ × ℝ => η p.2) :=
        smooth.comp contDiff_snd
      exact hη.mul test.1
    · intro t
      simp [ψ, left, right]
  have hφtime (x : ℝ) : Differentiable ℝ (fun r => φ r x) := by
    have h : Differentiable ℝ (fun r : ℝ => (r, x)) := by
      fun_prop
    exact (test.1.differentiable (by simp)).comp h
  have hφspace (t : ℝ) : Differentiable ℝ (φ t) := by
    have h : Differentiable ℝ (fun x : ℝ => (t, x)) := by
      fun_prop
    exact (test.1.differentiable (by simp)).comp h
  have htime (x : ℝ) :
      timeTerm u ψ H x =
        η x * (∫ t in (0 : ℝ)..H, u t x * deriv (fun r => φ r x) t) := by
    unfold timeTerm
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change u t x * deriv (fun r => η x * φ r x) t =
      η x * (u t x * deriv (fun r => φ r x) t)
    have hd : HasDerivAt (fun r => η x * φ r x)
        (η x * deriv (fun r => φ r x) t) t :=
      (hφtime x t).hasDerivAt.const_mul (η x)
    rw [hd.deriv, mul_left_comm]
  change localIntegral u v ψ H = weakIntegral u v φ H
  unfold localIntegral weakIntegral
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply WeakPeriod.fold (b.time ψ hψ)
    intro x hx
    have hp : (fun r => φ r (x + 1)) = (fun r => φ r x) := by
      funext r
      exact test.2 r x
    have hi :
        (∫ t in (0 : ℝ)..H, u t (x + 1) * deriv (fun r => φ r (x + 1)) t) =
        (∫ t in (0 : ℝ)..H, u t x * deriv (fun r => φ r x) t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      change u t (x + 1) * deriv (fun r => φ r (x + 1)) t =
        u t x * deriv (fun r => φ r x) t
      rw [(b.periodic t ht x hx).1, hp]
    rw [htime x, htime (x + 1), hi, ← add_mul, split x hx, one_mul]
  · apply intervalIntegral.integral_congr
    intro t ht
    apply WeakPeriod.fold (b.space ψ hψ t ht)
    intro x hx
    have hdψ : Differentiable ℝ (ψ t) :=
      (smooth.differentiable (by simp)).mul (hφspace t)
    have he (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
        ψ t y + ψ t (y + 1) = φ t y := by
      change η y * φ t y + η (y + 1) * φ t (y + 1) = φ t y
      rw [test.2 t y, ← add_mul, split y hy, one_mul]
    have hd := slice_fold_deriv hdψ (hφspace t) he hx
    change v t x * deriv (ψ t) x + v t (x + 1) * deriv (ψ t) (x + 1) =
      v t x * deriv (φ t) x
    rw [(b.periodic t ht x hx).2, ← mul_add, hd]

end PeriodicEuler
end
end
