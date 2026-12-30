-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WeakPeriod

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open WeakPeriod

private lemma slice_step (a b : ℝ) (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, x ≤ a → f x = 0) ∧
      (∀ x, b ≤ x → f x = 1) := by
  let r : ℝ → ℝ := fun x => (x - a) / (b - a)
  have hr : ContDiff ℝ 1 r := by
    simp only [r, div_eq_mul_inv]
    fun_prop
  have hs : ContDiff ℝ 1 Real.smoothTransition := by
    apply Real.smoothTransition.contDiff
  refine ⟨Real.smoothTransition ∘ r, hs.comp hr, ?_, ?_, ?_⟩
  · intro x
    change Real.smoothTransition (r x) ∈ Icc (0 : ℝ) 1
    constructor
    · apply Real.smoothTransition.nonneg
    · apply Real.smoothTransition.le_one
  · intro x hx
    change Real.smoothTransition (r x) = 0
    apply Real.smoothTransition.zero_of_nonpos
    change (x - a) / (b - a) ≤ 0
    exact (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  · intro x hx
    change Real.smoothTransition (r x) = 1
    apply Real.smoothTransition.one_of_one_le
    change 1 ≤ (x - a) / (b - a)
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)

/-- Smooth partitions of two periods converging pointwise to the last half-open period. -/
theorem WeakPeriod.spatial_cut :
    ∃ η : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 1 (η n)) ∧
      (∀ n, ∃ A : Set ℝ, IsCompact A ∧ A ⊆ Ioo 0 2 ∧ ∀ x ∉ A, η n x = 0) ∧
      (∀ n x, η n x ∈ Icc (0:ℝ) 1) ∧
      (∀ n, ∀ x ∈ Icc (0:ℝ) 1, η n x + η n (x+1) = 1) ∧
      ∀ x, Tendsto (fun n => η n x) atTop (𝓝 ((Ico (1:ℝ) 2).indicator (fun _ => (1:ℝ)) x)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  have ha (n : ℕ) : 0 < 1 - ε n := by
    apply sub_pos.mpr
    dsimp only [ε]
    apply (div_lt_iff₀ (show 0 < (n : ℝ) + 2 by positivity)).mpr
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  have hb (n : ℕ) : 1 - ε n / 2 < 1 := by
    linarith [hε n]
  have hsteps (n : ℕ) :=
    slice_step (1 - ε n) (1 - ε n / 2) (by linarith [hε n])
  choose h hd hr hz ho using hsteps
  have hzero (n : ℕ) (x : ℝ) (hx : x ≤ 0) : h n x = 0 := by
    exact hz n x (by linarith [ha n])
  have hone (n : ℕ) (x : ℝ) (hx : 1 ≤ x) : h n x = 1 := by
    exact ho n x (by linarith [hb n])
  have hevent (x : ℝ) (hx : x < 1) :
      ∀ᶠ n in atTop, h n x = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - x))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have haux : 1 ≤ ((n : ℝ) + 2) * (1 - x) := by
      apply (div_le_iff₀ (sub_pos.mpr hx)).mp
      linarith
    have hsmall : ε n ≤ 1 - x := by
      dsimp only [ε]
      apply (div_le_iff₀ (show 0 < (n : ℝ) + 2 by positivity)).mpr
      rw [mul_comm]
      exact haux
    exact hz n x (by linarith)
  refine ⟨fun n x => h n x - h n (x - 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hshift : ContDiff ℝ 1 (fun x : ℝ => x - 1) := by
      fun_prop
    exact (hd n).sub ((hd n).comp hshift)
  · intro n
    refine ⟨Icc (1 - ε n) (2 - ε n / 2), isCompact_Icc, ?_, ?_⟩
    · intro x hx
      constructor
      · exact (ha n).trans_le hx.1
      · exact hx.2.trans_lt (by linarith [hε n])
    · intro x hx
      change h n x - h n (x - 1) = 0
      by_cases hl : 1 - ε n ≤ x
      · have hu : 2 - ε n / 2 < x := by
          exact lt_of_not_ge (fun hu => hx ⟨hl, hu⟩)
        rw [ho n x (by linarith), ho n (x - 1) (by linarith), sub_self]
      · have hl' : x < 1 - ε n := lt_of_not_ge hl
        rw [hz n x hl'.le, hz n (x - 1) (by linarith), sub_self]
  · intro n x
    change h n x - h n (x - 1) ∈ Icc (0 : ℝ) 1
    constructor
    · apply sub_nonneg.mpr
      rcases le_total x 1 with hx | hx
      · rw [hzero n (x - 1) (by linarith)]
        exact (hr n x).1
      · rw [hone n x hx]
        exact (hr n (x - 1)).2
    · exact (sub_le_self _ (hr n (x - 1)).1).trans (hr n x).2
  · intro n x hx
    change h n x - h n (x - 1) + (h n (x + 1) - h n (x + 1 - 1)) = 1
    rw [show x + 1 - 1 = x by ring,
      hzero n (x - 1) (by linarith [hx.2]),
      hone n (x + 1) (by linarith [hx.1])]
    ring
  · intro x
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_ge x 1 with hx | hx
    · have hout : x ∉ Ico (1 : ℝ) 2 := fun hmem => (not_le.mpr hx) hmem.1
      filter_upwards [hevent x hx, hevent (x - 1) (by linarith)] with n hn hn'
      simp only [Set.indicator_of_notMem hout, hn, hn', sub_self]
    · rcases lt_or_ge x 2 with hx' | hx'
      · have hin : x ∈ Ico (1 : ℝ) 2 := ⟨hx, hx'⟩
        filter_upwards [hevent (x - 1) (by linarith)] with n hn
        simp only [Set.indicator_of_mem hin, hone n x hx, hn, sub_zero]
      · have hout : x ∉ Ico (1 : ℝ) 2 := fun hmem => (not_lt.mpr hx') hmem.2
        filter_upwards with n
        simp only [Set.indicator_of_notMem hout, hone n x hx,
          hone n (x - 1) (by linarith : 1 ≤ x - 1), sub_self]

end PeriodicEuler
end
end
