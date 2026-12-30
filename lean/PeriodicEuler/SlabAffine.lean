-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PeriodicLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Backward

theorem PeriodicLift.polygonal (ds : List Slab) (a b x : ℝ) :
    ∀ᶠ t in cofinite, t ∈ Ioo (b - elapsed ds) b →
      ∃ y v : ℝ, (fun u => PeriodicLift.curve ds a b u x) =ᶠ[𝓝 t] fun u => y + v * u := by
  let p : Cut := ⟨Int.fract (x - a), False⟩
  have hinj : Function.Injective (fun u : ℝ => b - u) := by
    intro u w h
    change b - u = b - w at h
    linarith
  have hrev : Tendsto (fun u : ℝ => b - u) cofinite cofinite := by
    intro s hs
    change (sᶜ).Finite at hs
    change ((fun u : ℝ => b - u) ⁻¹' (sᶜ)).Finite
    exact hs.preimage hinj.injOn
  filter_upwards [hrev.eventually (Backward.follow_polygonal ds p)] with t ht
  intro htime
  have hbt : b - t ∈ Ioo 0 (elapsed ds) :=
    ⟨sub_pos.mpr htime.2, by linarith [htime.1]⟩
  obtain ⟨c, v, hline⟩ := ht hbt
  refine ⟨a + (c - v * b + (⌊x - a⌋ : ℝ)), v, ?_⟩
  have hcont : Continuous (fun u : ℝ => b - u) :=
    continuous_const.sub continuous_id
  change ∀ᶠ s in 𝓝 (b - t), (follow ds p s).x = c - v * s at hline
  have hlocal : ∀ᶠ u in 𝓝 t, (follow ds p (b - u)).x = c - v * (b - u) :=
    (hcont.tendsto t).eventually hline
  filter_upwards [hlocal, Iio_mem_nhds htime.2] with u hu hub
  change a + ((PeriodicLift.walk ds p (b - u)).x + (⌊x - a⌋ : ℝ)) =
    a + (c - v * b + (⌊x - a⌋ : ℝ)) + v * u
  rw [PeriodicLift.walk_x ds p (sub_nonneg.mpr (le_of_lt hub)), hu]
  ring

end PeriodicEuler
end
end
