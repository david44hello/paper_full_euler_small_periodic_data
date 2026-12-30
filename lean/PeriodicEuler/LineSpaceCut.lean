-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTest

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PeriodicEuler
namespace LineTest
set_option autoImplicit false

-- The product of the endpoint distances is smooth and dominates their minimum.
private def scale (n : ℕ) (x : ℝ) : ℝ := (n : ℝ) * (x * (2 - x)) - 1

private lemma scale_smooth (n : ℕ) : ContDiff ℝ 1 (scale n) := by
  unfold scale
  fun_prop

private lemma scale_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (scale n) ((n : ℝ) * (2 - 2 * x)) x := by
  have h := hasDerivAt_id' x
  convert ((h.mul (h.const_sub 2)).const_mul (n : ℝ)).sub_const 1 using 1
  · rfl
  · ring

-- In the transition region, n times the distance to the nearer end is at most 2.
private lemma scale_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2)
    (hs : scale n x ≤ 1) :
    |(n : ℝ) * (2 - 2 * x)| * min x (2 - x) ≤ 4 := by
  have hd : min x (2 - x) ≤ x * (2 - x) := by
    rcases le_total x 1 with h | h
    · exact (min_le_left _ _).trans (le_mul_of_one_le_right hx.1 (by linarith))
    · exact (min_le_right _ _).trans (le_mul_of_one_le_left (sub_nonneg.mpr hx.2) h)
  have hd' : (n : ℝ) * min x (2 - x) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)).trans
    unfold scale at hs
    linarith
  have ha : |2 - 2 * x| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hx.1, hx.2])
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), mul_right_comm]
  exact (mul_le_mul hd' ha (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Smooth spatial cutoffs that are locally one at each interior point for all
large indices, with a uniform distance-weighted derivative bound. -/
theorem exists_cut : Nonempty Cut := by
  let η (n : ℕ) := Real.smoothTransition ∘ scale n
  have smooth : ContDiff ℝ 1 Real.smoothTransition := by
    apply Real.smoothTransition.contDiff
  have plateau (n : ℕ) (x : ℝ) (hx : 1 < scale n x) :
      η n =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(scale_smooth n).continuous.continuousAt.eventually (lt_mem_nhds hx)]
      with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  refine ⟨⟨η, fun n => smooth.comp (scale_smooth n), ?_, ?_, ?_, ?_⟩⟩
  · intro n
    -- The closed superlevel set stays strictly inside both endpoints.
    let K := {x : ℝ | 0 ≤ scale n x}
    have inside : K ⊆ Ioo (0 : ℝ) 2 := by
      intro x hx
      change 0 ≤ (n : ℝ) * (x * (2 - x)) - 1 at hx
      have hp : 0 < x * (2 - x) :=
        pos_of_mul_pos_right (by linarith : 0 < (n : ℝ) * (x * (2 - x))) (Nat.cast_nonneg n)
      exact ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg (x - 2)]⟩
    have closed : IsClosed K := isClosed_le continuous_const (scale_smooth n).continuous
    refine ⟨K, isCompact_Icc.of_isClosed_subset closed (inside.trans Ioo_subset_Icc_self),
      inside, ?_⟩
    intro x hx
    exact Real.smoothTransition.zero_of_nonpos (le_of_not_ge hx)
  · intro n x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (smooth.continuous_deriv le_rfl).continuousOn
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
    refine ⟨M * 4, ?_⟩
    intro n x hx
    rcases le_or_gt (scale n x) 1 with hs | hs
    · have hl : -1 ≤ scale n x := by
        unfold scale
        linarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
      have hb := hM (scale n x) ⟨hl, hs⟩
      rw [Real.norm_eq_abs] at hb
      have hη := ((smooth.differentiable one_ne_zero (scale n x)).hasDerivAt.comp x
        (scale_deriv n x)).deriv
      unfold η
      rw [hη, abs_mul, mul_assoc]
      exact mul_le_mul hb (scale_bound n hx hs)
        (mul_nonneg (abs_nonneg _) (le_min hx.1 (sub_nonneg.mpr hx.2))) hM₀
    · rw [(plateau n x hs).deriv_eq, deriv_const, abs_zero, zero_mul]
      positivity
  · intro x hx
    have hp := mul_pos hx.1 (sub_pos.mpr hx.2)
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_gt_atTop (2 / (x * (2 - x))))] with n hn
    apply plateau
    unfold scale
    linarith [(div_lt_iff₀ hp).mp hn]

end LineTest
end PeriodicEuler
end
end
