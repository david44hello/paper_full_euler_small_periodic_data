-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabList
public import PeriodicEuler.SlabJoin
public import PeriodicEuler.ShortObserved

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory Localize
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}
namespace Cycle.Driver.End.Division
open AssignedStrips
variable {u : Profile} {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j}
    {z : d.End} {a b : ℝ} (q : z.Division a b) (w : Bool)

theorem neighbours : Adjacent (q.charts w) :=
  q.adjacent w (q.joint w)

/-- The interaction rule for any arrival on either orientation.
No extra condition on the profiles at a simultaneous group. -/
theorem joins : Joins (q.charts w) :=
  (q.padded w).joins (q.neighbours w)

def curve (s : ℝ) : ℝ → ℝ → ℝ :=
  PeriodicLift.curve (q.slabs w) 0 (s+b)

theorem endpoint (s x : ℝ) : q.curve w s (s+b) x = x :=
  PeriodicLift.terminal _ _ _ _

theorem lift (s t : ℝ) : FiniteStrips.Lift (q.curve w s t) :=
  PeriodicLift.lift (q.lifted w) _ _ _

theorem lip (s x : ℝ) : Backward.Lip (fun t => q.curve w s t x) :=
  PeriodicLift.curve_lip _ _ _ _

end Cycle.Driver.End.Division

namespace UnitRuns.Full
open JointChoice

variable {L : LineInput G base} {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} (h : Full s U t b k)

theorem anchor (n : ℕ) :
    U t ((h.mesh.grid n).grid.cut 0) ∈ closedBall base (h.driver n).R := by
  rw [(h.chosen n).radius]
  exact closedBall_subset_closedBall (launch_le s) (h.close _)

/-- The two families and the time subdivisions are tied to precisely
the driver selected by the short entropy sequence. -/
def division (n : ℕ) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    (h.driver n).endState.Division 0 v :=
  ((h.driver n).endState.divide (h.anchor n) le_rfl hv.1 hv.2).some

/-- One observation set works for all physical meshes of a fixed
launch. Even a mixed crossing is excluded from its interior. -/
theorem ordinary : ∀ᵐ v : ℝ, v ∈ Icc t (t+1) → ∀ n, (h.driver n).endState.OrdinaryTime (v-t) := by
  have good (n : ℕ) : ∀ᵐ v : ℝ, v ∈ Icc t (t+1) → (h.driver n).endState.OrdinaryTime (v-t) :=
    (ae_restrict_iff' measurableSet_Icc).mp ((h.driver n).endState.ae_ordinaryTime t)
  filter_upwards [ae_all_iff.mpr good] with v hv
  exact fun hi n => hv n hi

theorem observations (n : ℕ) {v : ℝ} (f : (h.driver n).endState.FlightAt (v-t))
    {ι : Type} {r : Dense.Run ι} (mesh : r.ε = h.mesh.η n)
    (load : Cycle.Driver.End.Loads f t (plan s).factors r) :
    Nonempty (StripHistory.Observed m.F (plan s).factors r (h.seq.V n t) (h.seq.V n v)) := by
  have large : 44 * (h.driver n).A.D.p.L ^ 2 ≤ (plan s).factors.jump := by
    rw [(h.chosen n).box]
    exact (plan s).large
  have data := f.observed fans (h.chosen n).errors (h.anchor n)
    ((plan s).observed (h.driver n).A.D.p.inside).1 large (plan s).defect
    ((h.driver n).mesh.trans mesh.symm) load
  rw [add_sub_cancel] at data
  exact data

/-- Geometry required on one physical sample. All retained tolerances
already fit the numerical choices of the short plan. -/
structure Reading (ready : (plan s).ShortReady B b k) (n : ℕ) where
  ι : Type
  labels : Type
  run : Dense.Run ι
  same : run.toScale = (plan s).scale ready.threshold ready.dense (h.accuracy n)
  test : Tests (plan s) b k labels run (m.F.sounds (h.mesh.sample n)).waves
  loads : ∀ v ∈ Ioo t (t + (plan s).θ B), ∀ f : (h.driver n).endState.FlightAt (v-t),
    Nonempty (Cycle.Driver.End.Loads f t (plan s).factors run)

theorem histories (ready : (plan s).ShortReady B b k)
    (data : ∀ n, Nonempty (h.Reading ready n)) :
    Nonempty (Histories (plan s) fans U t ready) := by
  let a (n : ℕ) := (data n).some
  refine ⟨⟨h.seq,fun n => (a n).ι,fun n => (a n).labels,fun n => (a n).run,
    fun n => ⟨h.accuracy n,(a n).same⟩,?_,?_⟩⟩
  · refine Eventually.of_forall fun n => ?_
    rw [h.exact]
    exact ⟨(a n).test⟩
  filter_upwards [h.ordinary] with v hv
  intro legacy
  have small := ((plan s).time ready.threshold).2.1
  have sub : v ∈ Icc t (t+1) := ⟨legacy.1.le,legacy.2.le.trans (add_le_add_right small _)⟩
  refine Eventually.of_forall fun n => ?_
  let f := (hv sub n).flight.some
  exact h.observations n f (congrArg Dense.Scale.ε (a n).same) ((a n).loads v legacy f).some

end UnitRuns.Full

end PeriodicEuler
end
end
