-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SheetRoutes
public import PeriodicEuler.FiniteSections

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice
open AssignedStrips (initialSection TerminalLabels)
set_option autoImplicit false

namespace Cycle.Driver.End.Division
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)
    {ι : Type} (v : Dense.Run ι) (C : ℝ)

/-- Membership of all point strips in the same dense run.
Each strip is specified by two values. All crossings, marks and
mergers will be computed on the actual trajectories. -/
structure Assigned (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)
    (v : Dense.Run ι) where
  labels : TerminalLabels (q.charts w) v
  initial : ∀ P, v.V (labels.label P) = ∑ f ∈ initialSection (q.charts w) P.val, |q.strength w f|
  source : ∀ P, v.S (labels.label P) =
    (q.portion s hb w P.val).source ((z.physicalRun s).stage (s+b)).val

namespace Assigned
variable {q s hb w C v} (a : Assigned q s hb w v)
    (tag : ι) {A K γ : ℝ} (ctrl : StripProduct.Control z.drawing z.data.size A K γ C)

def family (tag : ι) (p : ShortChoice.Plan m) (coeff : p.grid.C = C)
    (ctrl : StripProduct.Control z.drawing z.data.size A K γ C) (paths : q.Routes s hb w C) :
    StripLoad.Family (q.joins w) (q.strength w) (q.posts s hb w) p.factors v := by
  let W := q.accountWindow s w hb a.labels tag A K C
  have book : W.Accounting v ∅ := q.account s hb w a.labels tag A K C ctrl
  have read (P) : W.P (a.labels.label P) = q.portion s hb w P.val :=
    q.account_read s hb w a.labels tag A K C P
  have total (P) : v.S (a.labels.label P) = (W.P (a.labels.label P)).source W.n := by
    rw [read]
    exact a.source P
  have incidence : a.labels.Incidence W := q.account_incidence s hb w tag A K C a.labels
  have ctl : StripProduct.Control (z.slabDiagram s b w C)
      ((z.physicalRun s).stage (s+b)).val A K γ C := by
    have sub := ctrl.truncate (z.stage_le_encounters s (s+b))
    cases w
    · exact sub.mirror
    exact sub
  have cross := p.crossing (coeff.symm ▸ ctl :
    StripProduct.Control (z.slabDiagram s b w C)
      ((z.physicalRun s).stage (s+b)).val A K γ p.grid.C)
  rw [coeff] at cross
  refine ⟨a.labels,ℝ,W,∅,book,q.initial_le s hb w a.labels tag A K C,a.initial,total,incidence,
    p.massCap book,q.schedule s hb w,q.coherent s hb w,?_,
    ⟨_,_,_,_,_,_,paths.tracks,q.date,q.stop s w,ctl,paths.mark,q.stop_le s w,?_,
      fun k => q.placed s hb w k C _ (paths.carries k),cross.1,cross.2⟩⟩
  · intro P
    rw [read]
    exact q.terminalMatch s hb w P
  intro P
  rw [AssignedStrips.TerminalLabels.stripMass,dite_eq_left (show P.val ∈ AssignedStrips.terminals (q.charts w) from (StripLoad.terminal P).property)]
  rw [read]
  exact paths.supply P ctl.layout

end Assigned
end Cycle.Driver.End.Division

namespace UnitRuns.Full
variable {G : Gas} {base : State} {m : GasSolver G base}
    {L : LineInput G base} {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ}
    (h : Full s U t b k) (ready : (plan s).ShortReady B b k)

/-- The common run is chosen before the terminal observation. Its
membership and local source tests may be verified one mesh at a time. -/
structure Trace (h : Full s U t b k) (ready : (plan s).ShortReady B b k) (n : ℕ) where
  ι : Type
  labels : Type
  run : Dense.Run ι
  same : run.toScale = (plan s).scale ready.threshold ready.dense (h.accuracy n)
  test : Tests (plan s) b k labels run (m.F.sounds (h.mesh.sample n)).waves
  assign : ∀ v ∈ Ioo t (t + (plan s).θ B), ∀ f : (h.driver n).endState.FlightAt (v-t),
    let q := h.division n (Ioo_subset_Ioc_self f.ordinary.1)
    ∀ w, Nonempty (q.Assigned t f.ordinary w run)

def Trace.read (a : h.Trace ready n) : h.Reading ready n where
  ι := a.ι
  labels := a.labels
  run := a.run
  same := a.same
  test := a.test
  loads v hv f :=
    let q := h.division n (Ioo_subset_Ioc_self f.ordinary.1)
    let tag := (a.test.window ∅).point 0
    ⟨q.loads f (fun w => ((a.assign v hv f) w).some.family tag (plan s) rfl (h.slabControl n)
      (h.routes n v f w))⟩

end UnitRuns.Full

end PeriodicEuler
end
end
