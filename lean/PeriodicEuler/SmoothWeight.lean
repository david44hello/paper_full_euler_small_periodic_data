-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

theorem Gas.Regular.weight_control {G : Gas} {base : State} (h : G.Regular base) :
    ∃ r > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ C ≥ (1:ℝ),
      let weight : State → ℝ := fun x => Real.sqrt (M / G.soundSpeed x)
      (∀ x ∈ closedBall base r, 0 < G.soundSpeed x ∧ G.soundSpeed x ≤ M ∧
        1 ≤ weight x ∧ weight x ≤ C) ∧
      ∀ x ∈ closedBall base r, ∀ y ∈ closedBall base r,
        |weight x - weight y| ≤ C * dist x y := by
  have hp := h.soundSpeed_pos
  have hs : ContDiffAt ℝ 1 G.soundSpeed base :=
    h.soundSpeed_smooth.of_le (by simp)
  let M : ℝ := G.soundSpeed base + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left hp.le
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hspeed : G.soundSpeed base < M := lt_add_of_pos_right _ zero_lt_one
  let w : State → ℝ := fun x => Real.sqrt (M / G.soundSpeed x)
  have hm : ContDiffAt ℝ 1 (fun _ : State => M) base := contDiffAt_const
  have hq : ContDiffAt ℝ 1 (fun x => M / G.soundSpeed x) base :=
    hm.div hs hp.ne'
  have hw : ContDiffAt ℝ 1 w base :=
    hq.sqrt (div_pos hMpos hp).ne'
  obtain ⟨K, s, hsnear, hK⟩ := hw.exists_lipschitzOnWith
  let C : ℝ := max (max 1 (K : ℝ)) (w base + 1)
  have hC : 1 ≤ C :=
    (le_max_left 1 (K : ℝ)).trans (le_max_left _ _)
  have hKC : (K : ℝ) ≤ C :=
    (le_max_right 1 (K : ℝ)).trans (le_max_left _ _)
  have hwC : w base < C :=
    lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_max_right _ _)
  have hnearSpeed : G.soundSpeed ⁻¹' Ioo 0 M ∈ 𝓝 base :=
    hs.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hp hspeed)
  have hnearWeight : w ⁻¹' Iio C ∈ 𝓝 base :=
    hw.continuousAt.preimage_mem_nhds (Iio_mem_nhds hwC)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hsnear (inter_mem hnearSpeed hnearWeight))
  refine ⟨r, hr, M, hM, C, hC, ?_⟩
  constructor
  · intro x hx
    have hxSpeed : G.soundSpeed x ∈ Ioo 0 M := (hsub hx).2.1
    have hxWeight : w x < C := (hsub hx).2.2
    have hdiv : 1 ≤ M / G.soundSpeed x := by
      apply (le_div_iff₀ hxSpeed.1).2
      rw [one_mul]
      exact hxSpeed.2.le
    have hwx : 1 ≤ w x := by
      change 1 ≤ Real.sqrt (M / G.soundSpeed x)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdiv
    exact ⟨hxSpeed.1, hxSpeed.2.le, hwx, hxWeight.le⟩
  · intro x hx y hy
    have hxy : dist (w x) (w y) ≤ (K : ℝ) * dist x y := by
      apply hK.dist_le_mul
      · exact (hsub hx).1
      · exact (hsub hy).1
    rw [Real.dist_eq] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_right hKC dist_nonneg)

end PeriodicEuler
end
end
