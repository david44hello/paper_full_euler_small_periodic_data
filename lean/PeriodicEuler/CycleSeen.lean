-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CyclePassing
public import PeriodicEuler.CycleInject

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open FreeFlight PrefixLink.CrossingGeometry Crossings Localize

variable {G : Gas} {base : State} {m : GasSolver G base} {U : Profile}
  {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j} {z : d.End}
  {F : Scene ℕ} {x : Memory} {n : ℕ} {l : List ℕ} {k : Family}
  {t δ a : ℝ} {v : Speed}

/-- The chronological flight intervals are genuinely open between
arrivals. Thus each observation strictly inside is the gap row of
the indicated moving scene, even for a physical stage with many
mixed crossings. -/
theorem Lands.observed_open
    (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (p : d.A.Chosen d.γ n t x F ∅)
    (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (nd : l.Nodup) (labels : l.toFinset = F.labels) (ha : a ∈ Ioo 0 δ) :
    z.Observed k (t+a) (display ((F.withSpeeds v).move a) x.entries l k) := by
  have time : t+a ∈ Ioo t (t+δ) :=
    ⟨lt_add_of_pos_right _ ha.1,add_lt_add_right ha.2 _⟩
  let f := land.flightAt p tune time
  obtain ⟨η,row⟩ := (Clock.invariant p.forget).2.2
  have atTime := row.fly_clear tune.adjustment ha.1.le (land.clear p (ha.1.trans ha.2) _ ha.2)
  intro _ _ L models R s
  have same : z.sliceAt models R s (t+a) =
      gapRow models R ((F.withSpeeds v).move a) x.entries := by
    rw [sliceAt,f.timelineRow_eq]
    change gapRow models R ((F.withSpeeds v).move (t+a-t)) x.entries = _
    rw [add_sub_cancel_left]
  rw [same]
  cases k with
  | fast => exact atTime.signedFronts_display models R nd labels true
  | slow => exact atTime.signedFronts_display models R nd labels false
  | contact => exact atTime.contacts_display models R nd labels

end Cycle.Driver.End

end PeriodicEuler
end
end
