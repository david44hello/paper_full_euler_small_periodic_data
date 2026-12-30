-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolIntervals
public import PeriodicEuler.PoolSuffix

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Cycle.Driver.End
open InitialBoundary (orient)
open Backward (Cut Inside)
open AssignedStrips (lo hi)
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (small : m.J * b < 1 / 2)

/-- A uniform displacement hypothesis for the two physical competitors. -/
theorem Cycle.Driver.End.Division.pool_travel {L : Localize.LineSolver G base} {fans : LineModels L}
    {r : SoundChoice m fans} (chosen : UnitRuns.Chosen r d) :
    let M := (q.asPool start hb small).mesh w
    (∀ b ∈ M.node, ∀ d ∈ M.ds b, ∀ p : Cut, ∀ a b : ℝ,
    0 ≤ a → a ≤ b → b ≤ d.T →
      (d.back p a).x - (d.back p b).x ∈ Icc (r.chart.cMin * (b-a)) (m.J * (b-a))) ∧
    (∀ b ∈ M.node, Backward.elapsed (M.ds b) = b) := by
  constructor
  · intro t _ D hD
    obtain ⟨i, _, rfl⟩ := ((q.asPool start hb small).mem_ds w t).mp hD
    intro x a v ha hav hv
    exact ⟨((q.lifts i w).chosen_movement chosen start x ha hav hv).1,
      ((q.lifts i w).back_movement start x ha hav hv).2⟩
  · intro t ht
    exact (q.asPool start hb small).elapsed_ds w ht

end PeriodicEuler
end
end
