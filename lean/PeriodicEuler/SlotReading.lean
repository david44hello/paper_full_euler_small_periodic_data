-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutTrace
public import PeriodicEuler.StrandFirstRead
public import PeriodicEuler.StrandArc

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open FiniteStrips (Run Short Ends)
open PeriodicLift (Anchor Link Sites)
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {R : Run}

open Width.GridRegular (orient)
variable {good : ℝ → Prop} {I : Decay.Piece}

theorem read_packets (clear : ∀ x, good x → p.clear w x) (hi : tests good I) (v : ℝ) :
    (p.readWaves w I v).net = p.total w I ((h.run n).stage v).val id ∧
    (p.readWaves w I v).mass .w = p.total w I ((h.run n).stage v).val abs := by
  by_cases start : v = t
  · rw [start,p.read_first,stage_first]
    exact ⟨(p.division.strandFirstRead t p.ordinary w p.row p.launch id I).symm,
      (p.division.strandFirstRead t p.ordinary w p.row p.launch abs I).symm⟩
  by_cases finish : v = e
  · rw [finish,p.read_last,← h.slabPeriod_n n e w,← count_eq]
    exact ⟨p.strandArc_net w good clear I hi,p.strandArc_mass_w w good clear I hi⟩
  simp only [readWaves,ite_eq_right start,ite_eq_right finish,and_self]

def atCut (I : Decay.Piece) (v : ℝ) := Width.WaveRow.encode (p.readWaves w I v)

theorem atCut_values (clear : ∀ x, good x → p.clear w x) (hi : tests good I) (v : ℝ) :
    (p.atCut w I v).values = p.readWaves w I v := by
  obtain ⟨net,mass⟩ := p.read_packets w clear hi v
  obtain ⟨other,contact⟩ := p.read_nonneg w I v
  exact Width.WaveRow.decode _ (by rw [net,mass]; exact p.total_bound w I _) other contact

/-- The source is computed at the very same numbered sites that read
the two endpoint sections and the signed contribution in each open slot. -/
def baseRun : Run :=
  { p.draft w with
    source := fun I => ((p.register w).strip t e I).source (h.slabPeriod n e w).n }

/-- The remaining open-slot tests on one strip. At cuts the full
observations are already determined by the physical driver. -/
structure Slots (p : h.EndPoint n e) (w : Bool) (I : Decay.Piece) (short : Short I) where
  cells : p.Cells w I
  trace : cells.atCuts = p.atCut w I
  read : cells.Reads (R := p.baseRun w) rfl (fun _ _ => rfl) short
  principal : ∀ i < cells.partition.grid.size,
    cells.partition.grid.cut i < cells.partition.grid.cut (i+1) →
    let f := (orient base w (cells.flight i)).toRow
    f.net = p.total w I (cells.partition.clock.stage i) id ∧
    f.Vw = p.total w I (cells.partition.clock.stage i) abs

namespace Slots
variable {p w} {hs : Short I} (a : Slots p w I hs)

def motion := (a.cells.data a.read).run

theorem at_cut (clear : ∀ x, good x → p.clear w x) (hi : tests good I) (v : ℝ)
    (cut : ¬∃ i < a.cells.partition.grid.size, v ∈ a.cells.partition.grid.cell i) :
    a.motion.waves v = p.readWaves w I v := by
  change ((Width.GridRegular.grid base w a.cells.grid).row v).values = _
  rw [Width.FlightGrid.row,dite_eq_right]
  rotate_left
  · exact cut
  change (a.cells.atCuts v).values = _
  rw [a.trace,p.atCut_values w clear hi]

theorem first (clear : ∀ x, good x → p.clear w x) (hi : tests good I) :
    a.motion.waves t = p.launchWaves w I := by
  rw [← p.read_first]
  apply a.at_cut clear hi
  rintro ⟨i,_,hv⟩
  exact hv.1.not_ge (a.cells.partition.grid.first.ge.trans
    (a.cells.partition.grid.mono (Nat.zero_le i)))

theorem last (clear : ∀ x, good x → p.clear w x) (hi : tests good I) :
    a.motion.waves e = ArcTransfer.rowWaves (h.rows n e) w I := by
  rw [← p.read_last]
  apply a.at_cut clear hi
  rintro ⟨i,lt,hv⟩
  exact hv.2.not_ge ((a.cells.partition.grid.mono lt).trans a.cells.partition.grid.last.le)

theorem sums (clear : ∀ x, good x → p.clear w x) (hi : tests good I) (v : ℝ) :
    (a.motion.waves v).net = p.total w I ((h.run n).stage v).val id ∧
    (a.motion.waves v).mass .w = p.total w I ((h.run n).stage v).val abs := by
  by_cases cut : ∃ i < a.cells.partition.grid.size, v ∈ a.cells.partition.grid.cell i
  · obtain ⟨i,lt,hv⟩ := cut
    let P := Width.GridRegular.grid base w a.cells.grid
    change (P.row v).net = _ ∧ (P.row v).Vw = _
    rw [P.row_on lt hv,← a.cells.partition.stage lt hv]
    exact a.principal i lt (hv.1.trans hv.2)
  rw [a.at_cut clear hi v cut]
  exact p.read_packets w clear hi v

end Slots
end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
