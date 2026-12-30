-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineSteps
public import PeriodicEuler.LineFanData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Localize FrontConvergence

/-- A small shift of an isolated discontinuity costs only the size
of its jump times the distance shifted, in the interior of its collars. -/
theorem cut_shift_gap {base u v : State} {x y h : ℝ}
    (le : x ≤ y) (left : -(1:ℝ) < x) (right : y + h < 1) (nn : 0 < h) :
    gap x y (fun z => LineFans.cutoff base u v (z+h)) (LineFans.cutoff base u v) ≤
      dist u v * h := by
  let s := Ico (-h) (0 : ℝ)
  have hs : MeasurableSet s := measurableSet_Ico
  have he : ∀ z ∈ Ioc x y,
      dist (LineFans.cutoff base u v (z+h)) (LineFans.cutoff base u v z) =
        s.indicator (fun _ : ℝ => dist u v) z := by
    intro z hz
    have hz₀ : z ∈ Ioo (-1 : ℝ) 1 :=
      ⟨left.trans hz.1, by linarith [hz.2]⟩
    have hz₁ : z + h ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [LineFans.cutoff_eq_jump base u v hz₁,
        LineFans.cutoff_eq_jump base u v hz₀]
    by_cases hneg : z < 0
    · by_cases hshift : z + h < 0
      · have hout : z ∉ s := by
          intro hm
          linarith [hm.1]
        rw [Set.indicator_of_notMem hout]
        simp only [jump, ite_eq_left hshift, ite_eq_left hneg, dist_self]
      · have hin : z ∈ s := ⟨by linarith, hneg⟩
        rw [Set.indicator_of_mem hin]
        simp only [jump, ite_eq_right hshift, ite_eq_left hneg]
        exact dist_comm v u
    · have hshift : ¬ z + h < 0 := by linarith
      have hout : z ∉ s := fun hm => hneg hm.2
      rw [Set.indicator_of_notMem hout]
      simp only [jump, ite_eq_right hshift, ite_eq_right hneg, dist_self]
  have hvol : volume s = ENNReal.ofReal h := by
    simp only [s, Real.volume_Ico, sub_neg_eq_add, zero_add]
  unfold gap
  rw [intervalIntegral.integral_of_le le]
  calc
    _ = ∫ z in Ioc x y, s.indicator (fun _ : ℝ => dist u v) z := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      exact he z hz
    _ = (volume.restrict (Ioc x y)).real s * dist u v := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    _ ≤ h * dist u v := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      change ((volume.restrict (Ioc x y)) s).toReal ≤ h
      rw [Measure.restrict_apply hs]
      have hm : volume (s ∩ Ioc x y) ≤ volume s :=
        measure_mono Set.inter_subset_left
      rw [hvol] at hm
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
        (ENNReal.toReal_ofReal nn.le)
    _ = dist u v * h := mul_comm _ _

end PeriodicEuler
end
end
