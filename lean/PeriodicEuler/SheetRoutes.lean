-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SheetStage
public import PeriodicEuler.SheetChain

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Cycle.SlabMoves
open AssignedStrips (Point Index owner)
open PrefixLink.CrossingGeometry
open StripProduct (Mark stamps stamp track Tracks)
open Localize
set_option autoImplicit false

namespace Cycle.Driver.End.Division
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} {L : LineSolver G base} (q : z.Division 0 b) (s : ℝ) (w : Bool)
    (hb : z.OrdinaryTime b) (C : ℝ)

theorem sheet_located : (q.strandBook s w hb).Located (z.slabDiagram s b w C) := by
  intro i
  exact congrArg Prod.snd (z.slabDiagram_point s b w C i)

/-- Glue marked stages, keeping a separate sheet for each instantaneous
replacement. The last row is constructed even for an empty event list. -/
theorem routes
    (travel : PassageCap.Travel (z.slabDiagram s b w C) ((z.physicalRun s).stage (s+b)).val C)
    (fans : LineModels L) : Nonempty (q.Routes s hb w C) := by
  let a := q.strandBook s w hb
  let D := z.slabDiagram s b w C
  have site := q.sheet_located s w hb C
  obtain ⟨t,rows,joins⟩ := Strands.Book.chain site (q.sheet_row s w hb C travel fans)
  refine ⟨t,⟨fun i hi pos => (rows i hi.le).paths hi pos,joins⟩,?_,?_,?_⟩
  · intro k i v hv
    have top := (q.atEvent_packets s hb w k i (List.mem_filter.mp hv).1).1
    have dt : D.dt i = z.drawing.dt i := by cases w <;> rfl
    rw [← dt]
    exact Strands.Book.present rows i v.1 top
  · intro P
    exact (rows 0 (Nat.zero_le _)).first (q.joins w) P
  intro P i _
  exact Strands.Book.packets site rows (q.joins w) P i

end Cycle.Driver.End.Division

namespace UnitRuns.Full
open Localize
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} (h : Full s U t b k) (n : ℕ)

/-- The desired routes use this very mesh and truncation. -/
def routes (v : ℝ) (f : (h.driver n).endState.FlightAt (v-t)) (w : Bool) :
    (h.division n (Ioo_subset_Ioc_self f.ordinary.1)).Routes t f.ordinary w s.scale.C := by
  apply Classical.choice
  apply Cycle.Driver.End.Division.routes _ _ _ _ _ _ fans
  rw [add_sub_cancel,← h.slabDiagram_eq n v w]
  exact (h.slabPeriod n v w).travel

end UnitRuns.Full

end PeriodicEuler
end
end
