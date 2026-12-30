-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlicePairing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped ContDiff

private theorem slice_local_bump {f : State → ℝ} {x : State}
    (hf : ContDiffAt ℝ 1 f x) :
    ∃ b : ContDiffBump x, ∀ y ∈ closedBall x b.rOut, ContDiffAt ℝ 1 f y := by
  have h : ∃ s ∈ 𝓝 x, ContDiffOn ℝ 1 f s := by
    apply hf.contDiffOn <;> simp
  obtain ⟨s, hs, hfs⟩ := h
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨r / 2 / 2, r / 2, half_pos (half_pos hr),
    half_lt_self (half_pos hr)⟩, ?_⟩
  intro y hy
  have hy' : y ∈ ball x r :=
    closedBall_subset_ball (half_lt_self hr) hy
  exact hfs.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hy') hrs)

private theorem slice_finite_cutoff {ι : Type} {f : State → ℝ}
    (c : ι → State) (b : ∀ i, ContDiffBump (c i))
    (hb : ∀ i, ∀ y ∈ closedBall (c i) (b i).rOut, ContDiffAt ℝ 1 f y)
    (s : Finset ι) :
    ∃ (χ : State → ℝ) (K : Set State), IsCompact K ∧
      (∀ y ∈ K, ContDiffAt ℝ 1 f y) ∧ ContDiff ℝ 1 χ ∧
      (∀ y ∉ K, χ y = 0) ∧
      ∀ i ∈ s, ∀ y ∈ ball (c i) (b i).rIn, χ y = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, ∅, isCompact_empty, by simp, contDiff_const,
      by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨χ, K, hK, hfK, hχ, hzero, hone⟩ := ih
    have hbi : ContDiff ℝ 1 (fun y => b i y) := by
      have hbi' : ContDiff ℝ ∞ (fun y => b i y) := by
        apply (b i).contDiff
      exact hbi'.of_le (by simp)
    have h1 : ContDiff ℝ 1 (fun _ : State => (1 : ℝ)) := contDiff_const
    refine ⟨fun y => 1 - (1 - b i y) * (1 - χ y),
      closedBall (c i) (b i).rOut ∪ K,
      (isCompact_closedBall _ _).union hK, ?_,
      h1.sub ((h1.sub hbi).mul (h1.sub hχ)), ?_, ?_⟩
    · intro y hy
      rcases hy with hy | hy
      · exact hb i y hy
      · exact hfK y hy
    · intro y hy
      have hy₁ : ¬ dist y (c i) ≤ (b i).rOut :=
        fun h => hy (Or.inl (mem_closedBall.mpr h))
      have hy₂ : y ∉ K := fun h => hy (Or.inr h)
      simp [(b i).zero_of_le_dist (not_le.mp hy₁).le, hzero y hy₂]
    · intro j hj y hy
      rcases Finset.mem_insert.mp hj with heq | hj
      · subst j
        simp [(b i).one_of_mem_closedBall (ball_subset_closedBall hy)]
      · simp [hone j hj y hy]

private theorem slice_compact_cutoff {V : Set State} {f : State → ℝ}
    (compact : IsCompact V) (smooth : ∀ y ∈ V, ContDiffAt ℝ 1 f y) :
    ∃ (χ : State → ℝ) (K : Set State), IsCompact K ∧
      (∀ y ∈ K, ContDiffAt ℝ 1 f y) ∧ ContDiff ℝ 1 χ ∧
      (∀ y ∉ K, χ y = 0) ∧
      ∀ y ∈ V, χ =ᶠ[𝓝 y] (fun _ => 1) := by
  classical
  choose b hb using fun i : V => slice_local_bump (smooth i.val i.property)
  let W : V → Set State := fun i => ball i.val (b i).rIn
  have hW : ∀ i, IsOpen (W i) := fun _ => isOpen_ball
  have cover : V ⊆ ⋃ i, W i := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (b ⟨y, hy⟩).rIn_pos⟩
  obtain ⟨s, hs⟩ := compact.elim_finite_subcover W hW cover
  obtain ⟨χ, K, hK, hfK, hχ, hzero, hone⟩ :=
    slice_finite_cutoff (fun i : V => i.val) b hb s
  refine ⟨χ, K, hK, hfK, hχ, hzero, ?_⟩
  intro y hy
  obtain ⟨i, hiy⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hi, hyi⟩ := mem_iUnion.mp hiy
  filter_upwards [(hW i).mem_nhds hyi] with z hz
  exact hone i hi z hz

private theorem slice_zero_near {K : Set State} {g : State → ℝ}
    (hK : IsCompact K) (hzero : ∀ y ∉ K, g y = 0)
    {x : State} (hx : x ∉ K) :
    g =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hx)] with y hy
  exact hzero y hy

private theorem slice_global_lipschitz {K : Set State} {g : State → ℝ}
    (hK : IsCompact K) (hg : ContDiff ℝ 1 g)
    (hzero : ∀ y ∉ K, g y = 0) :
    ∃ L, LipschitzWith L g := by
  have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  apply lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable (by simp))
  intro x
  change ‖fderiv ℝ g x‖ ≤ max C 0
  by_cases hx : x ∈ K
  · exact (hC x hx).trans (le_max_left _ _)
  · have he := slice_zero_near hK hzero hx
    rw [he.fderiv_eq]
    change ‖fderiv ℝ (Function.const State (0 : ℝ)) x‖ ≤ max C 0
    rw [fderiv_const]
    change ‖(0 : State →L[ℝ] ℝ)‖ ≤ max C 0
    rw [norm_zero]
    exact le_max_right _ _

theorem compact_smooth_extension {V : Set State} {f : State → ℝ}
    (compact : IsCompact V) (smooth : ∀ y ∈ V, ContDiffAt ℝ 1 f y) :
    ∃ g : State → ℝ, ContDiff ℝ 1 g ∧ (∃ L, LipschitzWith L g) ∧
      ∀ y ∈ V, g =ᶠ[𝓝 y] f := by
  obtain ⟨χ, K, hK, hfK, hχ, hzero, hone⟩ :=
    slice_compact_cutoff compact smooth
  let g : State → ℝ := fun y => χ y * f y
  have hzero' : ∀ y ∉ K, g y = 0 := by
    intro y hy
    simp [g, hzero y hy]
  have hg : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ K
    · exact hχ.contDiffAt.mul (hfK y hy)
    · have hc : ContDiffAt ℝ 1 (fun _ : State => (0 : ℝ)) y :=
        contDiffAt_const
      exact hc.congr_of_eventuallyEq (slice_zero_near hK hzero' hy)
  refine ⟨g, hg, slice_global_lipschitz hK hg hzero', ?_⟩
  intro y hy
  filter_upwards [hone y hy] with z hz
  change χ z = 1 at hz
  simp [g, hz]

end PeriodicEuler
end
end
