-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleSlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle FreeFlight PrefixLink.CrossingGeometry
open scoped Classical

private theorem display_launch_entries (G : Gas) (s : List LaunchSpeeds.Front)
    (ids : List ℕ) (k : Family)
    {read : LaunchSpeeds.Front → Option Crossings.Front}
    (hr : ∀ i, read (LaunchSpeeds.entry s i) =
      if (LaunchSpeeds.entry s i).wave.1 = k then
        some ⟨(LaunchSpeeds.scene G s).x i, (LaunchSpeeds.entry s i).wave.2⟩
      else none) :
    display (LaunchSpeeds.scene G s) (launchData s) ids k =
      (ids.map (LaunchSpeeds.entry s)).filterMap read := by
  unfold display launchData
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    by_cases hi : (LaunchSpeeds.entry s i).wave.1 = k
    · simp only [List.map_cons, List.filterMap_cons, hr i, ite_eq_left hi, ih]
    · simp only [List.map_cons, List.filterMap_cons, hr i, ite_eq_right hi, ih]

theorem Cycle.initial_display {G : Gas} {b : State} {m : GasSolver G b} {u : Profile}
    {plan : Sampling.Plan m.F u} {j : ℕ} {ε δ : ℝ} {s : List LaunchSpeeds.Front}
    (h : LaunchSpeeds.Initial m plan j ε δ s) (k : Family) :
    display (LaunchSpeeds.scene G s) (launchData s) (List.range s.length) k =
      plan.initialStage j ε k := by
  rw [← h.stage]
  conv_rhs => rw [← Cycle.launch_entries s]
  apply display_launch_entries
  intro i
  rfl

end PeriodicEuler
end
end
