-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Localize FrontConvergence
variable {G : Gas} {base : State} {L : LineSolver G base}

private theorem line_slice_integrable {V : Flow} (line : L.line V)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (V t) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hi : IntervalIntegrable (V t) volume 0 1 :=
    (L.bv line t ht).intervalIntegrable (subset_univ _)
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hi.1

private theorem line_eLpNorm_eq_gap {V : Flow} (line : L.line V)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (V s - V t) 1 (volume.restrict (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (gap 0 1 (V s) (V t)) := by
  have hi := (line_slice_integrable line hs).sub (line_slice_integrable line ht)
  rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  · simp only [gap, Pi.sub_apply, dist_eq_norm,
      intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  · exact hi.aestronglyMeasurable

private theorem line_gap_right {V : Flow} {K : ℝ} (pos : 0 ≤ K)
    (bound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → gap 0 1 (V s) (V t) ≤ K * (t-s))
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun s => max (gap 0 1 (V t) (V s)) 0)
      (𝓝[>] t) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hK : Tendsto (fun s : ℝ => K * (s - t)) (𝓝[>] t) (𝓝 0) := by
    simpa only [sub_self, mul_zero] using (hid.sub_const t).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hK ?_ ?_
  · exact Eventually.of_forall fun _ => le_max_right _ _
  · filter_upwards [Ioc_mem_nhdsGT ht.2] with s hs
    exact max_le (bound t s ht.1 hs.1.le hs.2)
      (mul_nonneg pos (sub_nonneg.mpr hs.1.le))

/-- Line bounds give the time trace of a selected right-continuous representative. -/
theorem FrontConvergence.line_right {V : Flow} (line : L.line V) {K : ℝ} (pos : 0 ≤ K)
    (bound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → gap 0 1 (V s) (V t) ≤ K * (t-s))
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun s => eLpNorm (V s - V t) 1 (volume.restrict (Icc (0:ℝ) 1)))
      (𝓝[>] t) (𝓝 0) := by
  have hlim := ENNReal.tendsto_ofReal (line_gap_right pos bound t ht)
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht.2] with s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1.le, hs.2⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  rw [line_eLpNorm_eq_gap line hs' ht', gap_comm (V s) (V t)]
  simp [ENNReal.ofReal_max]

end PeriodicEuler
end
end
