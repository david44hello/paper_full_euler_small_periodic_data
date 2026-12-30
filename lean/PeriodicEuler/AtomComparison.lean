-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Limits

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace RunInput.AtomComparison

/-! The pressure defect on the exact slice in Lemma 3.4. The identity
off the jump set and the estimate at a single jump enter separately. -/

variable {v : Limits.Slice} {μ : Limits.Sound} {C H : ℝ} {J : Set ℝ}

/-- Spend two powers of the jump strength against the uniform cap,
leaving one power to sum against the local variation. -/
theorem singleton_of_cubic (hC : 0 ≤ C)
    (cubic : ∀ x : ℝ, |μ true {x} - μ false {x} - v.integral v.S {x}| ≤
      C * (|μ true {x}| + |μ false {x}|)^3)
    (cap : ∀ x : ℝ, |μ true {x}| + |μ false {x}| ≤ H) :
    ∀ x : ℝ, |μ true {x} - μ false {x} - v.integral v.S {x}| ≤
      C * H^2 * Limits.V μ {x} := by
  intro x
  have hn := add_nonneg (abs_nonneg (μ true {x})) (abs_nonneg (μ false {x}))
  have hv : |μ true {x}| + |μ false {x}| ≤ Limits.V μ {x} :=
    add_le_add (Limits.abs_le_tv _ (measurableSet_singleton x))
      (Limits.abs_le_tv _ (measurableSet_singleton x))
  refine (cubic x).trans ?_
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (cap x) 2) hC)
    hv hn (mul_nonneg hC (sq_nonneg H))

private theorem sum_singletons (ν : SignedMeasure ℝ) {s : Set ℝ} (hs : s.Countable) :
    HasSum (fun x : s => ν {x.val}) (ν s) := by
  let : Countable s := hs.to_subtype
  have h := VectorMeasure.hasSum_of_disjoint_iUnion (v := ν) (f := fun x : s => {x.val})
    (fun _ => measurableSet_singleton _)
    (fun _ _ hne => disjoint_singleton.mpr fun he => hne (Subtype.ext he))
  rwa [iUnion_of_singleton_coe] at h

/-- The signed defect is concentrated on the countable set of jump sites.
Sum there, retaining only the variation inside the test set. -/
theorem bound (hC : 0 ≤ C) (hint : Integrable (v.integrand v.S) v.W)
    (hJ : J.Countable)
    (off : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Jᶜ →
      v.integral v.S A = μ true A - μ false A)
    (atom : ∀ x : ℝ, |μ true {x} - μ false {x} - v.integral v.S {x}| ≤
      C * H^2 * Limits.V μ {x})
    (A : Set ℝ) (hA : MeasurableSet A) :
    |μ true A - μ false A - v.integral v.S A| ≤ C * H^2 * Limits.V μ A := by
  let d : SignedMeasure ℝ := μ true - μ false - v.W.withDensityᵥ (v.integrand v.S)
  have eval {B : Set ℝ} (hB : MeasurableSet B) :
      d B = μ true B - μ false B - v.integral v.S B := by
    unfold d
    rw [sub_apply, sub_apply,
      withDensityᵥ_apply hint hB, Limits.Slice.integral]
  have hs : (A ∩ J).Countable := hJ.mono inter_subset_right
  have hz : d (A \ J) = 0 := by
    have hm := hA.diff hJ.measurableSet
    rw [eval hm, off _ hm (sdiff_subset_compl ..), sub_self]
  have hd : d A = d (A ∩ J) := by
    have h := VectorMeasure.of_add_of_sdiff (v := d) hs.measurableSet hA inter_subset_left
    rw [sdiff_self_inter, hz, add_zero] at h
    exact h.symm
  have mass (ν : SignedMeasure ℝ) :
      HasSum (fun x : ↥(A ∩ J) => Limits.tv ν {x.val}) (Limits.tv ν (A ∩ J)) := by
    simpa only [Limits.tv, Measure.toSignedMeasure_apply, measurableSet_singleton,
      hs.measurableSet, ite_true] using sum_singletons ν.totalVariation.toSignedMeasure hs
  have mono (ν : SignedMeasure ℝ) : Limits.tv ν (A ∩ J) ≤ Limits.tv ν A :=
    measureReal_mono (μ := ν.totalVariation) inter_subset_left
  rw [← eval hA, hd, ← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (mono (μ true)) (mono (μ false)))
    (mul_nonneg hC (sq_nonneg H)))
  refine (sum_singletons d hs).norm_le_of_bounded
    (((mass (μ true)).add (mass (μ false))).mul_left (C * H^2)) ?_
  intro x
  rw [Real.norm_eq_abs, eval (measurableSet_singleton _)]
  exact atom x

/-- The zero-error interval estimate in the form of `RunInput.Pressure.diff`. -/
theorem diff (hC : 0 ≤ C) (hint : Integrable (v.integrand v.S) v.W)
    (hJ : J.Countable)
    (off : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Jᶜ →
      v.integral v.S A = μ true A - μ false A)
    (atom : ∀ x : ℝ, |μ true {x} - μ false {x} - v.integral v.S {x}| ≤
      C * H^2 * Limits.V μ {x}) :
    ∀ x y : ℝ, x < y → y - x ≤ 1 →
      |μ true (Ioc x y) - μ false (Ioc x y) - v.integral v.S (Ioc x y)| ≤
        C * H^2 * Limits.V μ (Ioc x y) + 0 := by
  intro x y _ _
  rw [add_zero]
  exact bound hC hint hJ off atom _ measurableSet_Ioc

end RunInput.AtomComparison
end PeriodicEuler
end
end
