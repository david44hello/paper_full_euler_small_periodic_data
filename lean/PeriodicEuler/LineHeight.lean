-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTransfer
public import PeriodicEuler.LineFanData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open FrontConvergence

/-- A right-continuous representative of a Riemann fan agrees
pointwise on the open similarity window. -/
theorem fan_agrees {f g : Profile} {t : ℝ} (pos : 0 < t)
    (right : ∀ x, ContinuousWithinAt f (Ici x) x)
    (fan : ∀ x, ContinuousWithinAt g (Ici x) x)
    (match_ae : ∀ᵐ x : ℝ, x ∈ Ioo (-(1/2)) (1/2) → f x = g (x/t)) :
    ∀ x ∈ Ioo (-(1/2)) (1/2), f x = g (x/t) := by
  intro x hx
  have hdiv : ContinuousWithinAt (fun y : ℝ => y / t) (Ici x) x :=
    (continuous_id.div_const t).continuousWithinAt
  have hmap : MapsTo (fun y : ℝ => y / t) (Ici x) (Ici (x / t)) := by
    intro y hy
    exact div_le_div_of_nonneg_right hy pos.le
  have hg : ContinuousWithinAt (fun y : ℝ => g (y / t)) (Ici x) x := by
    change ContinuousWithinAt (g ∘ (fun y : ℝ => y / t)) (Ici x) x
    refine ContinuousWithinAt.comp ?_ hdiv hmap
    exact fan (x / t)
  by_contra hne
  have hd : Tendsto (fun y : ℝ => dist (f y) (g (y / t))) (𝓝[Ici x] x)
      (𝓝 (dist (f x) (g (x / t)))) :=
    (right x).dist hg
  have hnear : {y : ℝ | 0 < dist (f y) (g (y / t))} ∈ 𝓝[Ici x] x :=
    hd (Ioi_mem_nhds (dist_pos.mpr hne))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  have hlt : x < min (x + δ) (1 / 2 : ℝ) :=
    lt_min (lt_add_of_pos_right x hδ) hx.2
  have hvol : 0 < volume (Ioo x (min (x + δ) (1 / 2))) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  apply hvol.ne'
  refine measure_mono_null ?_ (ae_iff.mp match_ae)
  intro y hy
  change ¬ (y ∈ Ioo (-(1/2)) (1/2) → f y = g (y/t))
  intro he
  obtain ⟨hyδ, hyb⟩ := lt_min_iff.mp hy.2
  have hyball : y ∈ ball x δ := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    linarith
  have hypos : 0 < dist (f y) (g (y / t)) :=
    hsub ⟨hyball, hy.1.le⟩
  exact (dist_pos.mp hypos) (he ⟨hx.1.trans hy.1, hyb⟩)

end PeriodicEuler
end
end
