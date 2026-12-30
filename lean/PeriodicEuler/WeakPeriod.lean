-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace PeriodicEuler
namespace WeakPeriod

/-- A nonnegative cutoff on the two consecutive periods. -/
def cutoff (x : ℝ) := (1 - Real.cos (Real.pi * x)) / 2
def lift (φ : ScalarField) : ScalarField := fun t x => cutoff x * φ t x

theorem partition (x : ℝ) : cutoff x + cutoff (x + 1) = 1 := by
  unfold cutoff
  rw [mul_add,mul_one,Real.cos_add_pi]
  ring

theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)

theorem lifted {φ : ScalarField} (h : Test φ) : LocalTest (lift φ) := by
  constructor
  · change ContDiff ℝ 1 (fun z : ℝ × ℝ => cutoff z.2 * Function.uncurry φ z)
    exact ContDiff.mul (by unfold cutoff; fun_prop) h.1
  · intro t
    simp [lift,cutoff,mul_comm Real.pi (2:ℝ), Real.cos_two_pi]

theorem split_value {φ : ScalarField} (h : Test φ) (t x : ℝ) :
    lift φ t x + lift φ t (x+1) = φ t x := by
  unfold lift
  rw [h.2 t x, ← add_mul, partition, one_mul]

theorem split_dx {φ : ScalarField} (h : Test φ) (t x : ℝ) :
    deriv (lift φ t) x + deriv (lift φ t) (x+1) = deriv (φ t) x := by
  have hx : ContDiff ℝ 1 (lift φ t) :=
    (lifted h).1.comp (contDiff_const.prodMk contDiff_id)
  have hf := hx.differentiable one_ne_zero
  have hg : Differentiable ℝ (fun x => lift φ t (x+1)) :=
    hf.comp (differentiable_id.add_const _)
  rw [← deriv_comp_add_const (lift φ t) 1 x,← deriv_add (hf x) (hg x),
    show lift φ t + (fun z => lift φ t (z+1)) = φ t from funext (split_value h t)]

/-- Fold an integrable density on two periods without any issue at the
common endpoint. -/
theorem fold {g h : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 2)
    (he : ∀ x ∈ Icc (0:ℝ) 1, g x + g (x+1) = h x) :
    (∫ x in (0:ℝ)..2, g x) = ∫ x in (0:ℝ)..1, h x := by
  have h₀ := hi.mono_set (show uIcc (0:ℝ) 1 ⊆ uIcc 0 2 by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have h₁ := hi.mono_set (show uIcc (1:ℝ) 2 ⊆ uIcc 0 2 by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2), uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact Icc_subset_Icc zero_le_one le_rfl)
  have h₁' : IntervalIntegrable (fun x => g (x+1)) volume 0 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h₁.comp_add_right 1
  have hs : (∫ x in (0:ℝ)..1, h x) = ∫ x in (0:ℝ)..1, g x + g (x+1) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => (he x hx).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, hs,
    intervalIntegral.integral_add h₀ h₁', intervalIntegral.integral_comp_add_right]
  norm_num

structure Fields (f flux : ScalarField) (T : ℝ) : Prop extends Integrals f flux T where
  periodic : ∀ t ∈ uIcc 0 T, ∀ x ∈ Icc (0:ℝ) 1,
    f t (x+1) = f t x ∧ flux t (x+1) = flux t x

variable {f flux φ : ScalarField} {T : ℝ}

theorem Fields.pair (b : Fields f flux T) (h : Test φ) (t : ℝ) (ht : t ∈ ({0,T} : Set ℝ)) :
    localPair f (lift φ) t = pairing f φ t := by
  apply fold (b.boundary _ (lifted h) _ ht)
  intro x hx
  have ht' : t ∈ uIcc 0 T := by
    rcases Set.mem_insert_iff.mp ht with he|he
    · rw [he]; exact left_mem_uIcc
    · rw [mem_singleton_iff.mp he]; exact right_mem_uIcc
  rw [(b.periodic t ht' x hx).1, ← mul_add, split_value h]

theorem Fields.weak (b : Fields f flux T) (h : Test φ) :
    localIntegral f flux (lift φ) T = weakIntegral f flux φ T := by
  unfold localIntegral weakIntegral
  congr 1
  · apply fold (b.time _ (lifted h))
    intro x hx
    have ident (y : ℝ) : timeTerm f (lift φ) T y = cutoff y * timeTerm f φ T y := by
      have hφ : Differentiable ℝ (fun t => φ t y) :=
        (h.1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
      unfold timeTerm lift
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [deriv_const_mul (cutoff y) (hφ t)]
      ring
    have he : timeTerm f φ T (x+1) = timeTerm f φ T x := by
      unfold timeTerm
      have hp : (fun r => φ r (x+1)) = (fun r => φ r x) := funext (fun t => h.2 t x)
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hp,(b.periodic t ht x hx).1]
    change _ = timeTerm f φ T x
    rw [ident x,ident (x+1),he,← add_mul,partition,one_mul]
  · apply intervalIntegral.integral_congr
    intro t ht
    apply fold (b.space _ (lifted h) _ ht)
    intro x hx
    rw [(b.periodic t ht x hx).2, ← mul_add, split_dx h]

theorem conservation (b : Fields f flux T)
    (law : ∀ ψ, LocalTest ψ → localPair f ψ T - localPair f ψ 0 = localIntegral f flux ψ T) :
    Conserves f flux T := by
  intro φ hφ
  rw [← b.pair hφ T (by simp), ← b.pair hφ 0 (by simp), ← b.weak hφ]
  exact law _ (lifted hφ)

theorem inequality (b : Fields f flux T)
    (law : ∀ ψ, LocalTest ψ → (∀ t x, 0 ≤ ψ t x) →
      localIntegral f flux ψ T ≤ localPair f ψ T - localPair f ψ 0)
    (hφ : Test φ) (hn : ∀ t x, 0 ≤ φ t x) :
    weakIntegral f flux φ T ≤ pairing f φ T - pairing f φ 0 := by
  rw [← b.pair hφ T (by simp), ← b.pair hφ 0 (by simp), ← b.weak hφ]
  exact law _ (lifted hφ) (fun t x => mul_nonneg (cutoff_nonneg x) (hn t x))

end WeakPeriod
end PeriodicEuler
end
end
