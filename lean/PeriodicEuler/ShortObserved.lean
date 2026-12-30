-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortActual
public import PeriodicEuler.ShortFirst
public import PeriodicEuler.ShortTerminal
public import PeriodicEuler.ShortContacts

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open EntropyStep (Jump Factors)
set_option autoImplicit false

namespace Cycle.Driver.End
open AssignedStrips (Run Event Joins)
open StripHistory

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {n : ℕ} {d : Driver m p n} {z : d.End}
    {L : LineSolver G base} {s t : ℝ} {k : Factors} {ι : Type} {r : Dense.Run ι}

def Incidence (f : z.FlightAt t) (D : Run) (σ : AssignedStrips.Segment D → ℝ) (w : Bool) :=
  ∀ i ∈ f.shockLabels w, ∃ a : AssignedStrips.Segment D,
    a.i.val = 0 ∧ σ a = f.F.σ i ∧ (a.top.x : Circle) =
      if w then ((f.entropyJump i).pos : Circle) else -((f.entropyJump i).pos : Circle)

/-- Geometric assignments for the two families at one observation.
The event strengths, locations and jump lists are read independently
from the physical execution. -/
structure Loads (f : z.FlightAt t) (s : ℝ) (k : Factors) (r : Dense.Run ι) where
  D : Run
  E : Run
  hw : Joins D
  hz : Joins E
  σ : AssignedStrips.Segment D → ℝ
  τ : AssignedStrips.Segment E → ℝ
  list : List (Event D E)
  count : list.length = ((z.physicalRun s).stage (s+t)).val
  same : ∀ i (hi : i < list.length),
    Matches (z.drawing.event i) (list[i].interaction σ τ)
  w : StripLoad.Family hw σ (list.flatMap (fun a => a.w τ)) k r
  zload : StripLoad.Family hz τ (list.flatMap (fun a => a.z σ)) k r
  wlast : Incidence f D σ true
  zlast : Incidence f E τ false

namespace FlightAt
variable (f : z.FlightAt t)

private theorem trace (a b : List Jump) (x : ℝ) :
    Jump.trace (a ++ b) x = Jump.trace a x + Jump.trace b x := by simp [Jump.trace]

theorem terminal_trace (fans : LineModels L) (errors : z.PrefixErrors)
    (hk : 1/2 ≤ k.defect) (s : ℝ) {ε : ℝ} (he : 0 ≤ ε) (eq : d.A.ε = ε) :
    ∃ extra : StripHistory.ExtraTraces ε, ∀ x ∈ Icc (0:ℝ) 1,
      entropy ((z.physicalRun s).profile (s+t) x) =
        entropy ((z.physicalRun s).profile (s+t) 0) + Jump.trace
          (f.shockJumps true ++ f.shockJumps false ++
            ShortContacts.stage z.drawing ((z.physicalRun s).stage (s+t)) ++
            (extra.active he hk).noise) x := by
  subst ε
  refine ⟨f.extraTraces errors,?_⟩
  intro x hx
  have ord : z.OrdinaryTime (s+t-s) := by rw [add_sub_cancel_left]; exact f.ordinary
  have contacts := ShortContacts.trace_same (z.contacts s fans ord) x
  rw [f.physicalRun_entropy_terminal errors hk s fans x hx,trace,trace,
    trace (f.shockJumps true ++ f.shockJumps false ++ _),
    trace (f.shockJumps true ++ f.shockJumps false),ShortContacts.stage,contacts]
  rfl

theorem observed (fans : LineModels L) (errors : z.PrefixErrors)
    (start : u ((p.grid n).grid.cut 0) ∈ closedBall base d.R)
    (solver : SolverEstimates m.F (closedBall base d.A.D.p.d) m.B m.J m.M k.jump)
    (large : 44 * d.A.D.p.L ^ 2 ≤ k.jump) (defect : 1/2 ≤ k.defect)
    (mesh : d.A.ε = r.ε) (load : Loads f s k r) :
    Nonempty (StripHistory.Observed m.F k r ((z.physicalRun s).profile s)
      ((z.physicalRun s).profile (s+t))) := by
  obtain ⟨fw,ew⟩ := f.exists_last load.wlast
  obtain ⟨fz,ez⟩ := f.exists_last load.zlast
  obtain ⟨extra,finish⟩ := f.terminal_trace fans errors defect s r.he.le mesh
  have sub : closedBall base d.R ⊆ closedBall base d.A.D.p.d :=
    (closedBall_subset_closedBall (d.script.limit.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).trans
      (d.A.D.q.subset.trans d.A.D.p.toBox.subset)
  have inside : ∀ x, p.sample n x ∈ closedBall base d.A.D.p.d := by
    rw [← z.physicalRun_start s]
    exact fun x => sub (z.timeline_ball s start s x)
  rw [z.physicalRun_start]
  refine ⟨⟨_,_,_,_,solver,(p.sampled n).bv,inside,
    load.D,load.E,load.hw,load.hz,load.σ,load.τ,ShortContacts.events z.drawing load.list,
    ?_,?_,ShortFirst.first p n true,ShortFirst.first p n false,fw,fz,_,_,_,_,d.A.D.p.scale,
    large,ShortContacts.driver_at z s (s+t) load.count load.same,extra,defect,?_,?_⟩⟩
  · rw [ShortContacts.wItems_events]
    exact load.w
  · rw [ShortContacts.zItems_events]
    exact load.zload
  · rw [ShortContacts.driver_start,← ShortFirst.contacts_initialStage]
    exact ShortFirst.start p n
  rw [ew,ez]
  exact finish

end FlightAt
end Cycle.Driver.End

end PeriodicEuler
end
end
