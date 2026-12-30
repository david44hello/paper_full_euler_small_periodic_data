-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ColumnWidth
public import PeriodicEuler.ColumnTerminal

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace PeriodicEuler
namespace UnitRuns.Full.EndPoint
open Localize JointChoice
open FiniteStrips (Short Ends)
open UnitInteractions (mass)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k B : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {I : Decay.Piece}

/-- At the terminal cut the signed measure is bounded by its variation.
Only the variation needs to be identified with the selected strands. -/
private theorem bare_cut_mass (hi : Short I) (hc : Ends (h.offFronts e w) I) (v : ℝ) :
    (p.atCut w I v).Vw = p.total w I ((h.run n).stage v).val abs := by
  have read : |(p.readWaves w I v).net| ≤ (p.readWaves w I v).mass .w ∧
      (p.readWaves w I v).mass .w = p.total w I ((h.run n).stage v).val abs := by
    by_cases finish : v = e
    · rw [finish,p.read_last,← h.slabPeriod_n n e w]
      constructor
      · exact (ArcTransfer.sound (ArcTransfer.rowMeasures (h.rows n e)) w).norm_le_totalVariation
          (Sound.SliceLink.arc w I)
      have last := p.column_mass w w hi hc
      rw [p.column_closedLast w w hi hc,columnPiece,ite_eq_left rfl,mass,Multiset.map_map] at last
      exact last.symm
    have packets : (p.readWaves w I v).net = p.total w I ((h.run n).stage v).val id ∧
        (p.readWaves w I v).mass .w = p.total w I ((h.run n).stage v).val abs := by
      by_cases start : v = t
      · rw [start,p.read_first,stage_first]
        exact ⟨(p.division.strandFirstRead t p.ordinary w p.row p.launch id I).symm,
          (p.division.strandFirstRead t p.ordinary w p.row p.launch abs I).symm⟩
      simp only [readWaves,ite_eq_right start,ite_eq_right finish,and_self]
    rw [packets.1,packets.2]
    exact ⟨p.total_bound w I _,rfl⟩
  obtain ⟨other,contact⟩ := p.read_nonneg w I v
  change (p.atCut w I v).values.mass .w = _
  rw [atCut,Width.WaveRow.decode _ read.1 other contact]
  exact read.2

/-- The principal mass at every observation is read at the physical stage,
both in open cells and on the cuts of the refined clock. -/
private theorem Slots.bare_principal {p : h.EndPoint n e} {w : Bool} {hi : Short I}
    (a : p.Slots w I hi) (hc : Ends (h.offFronts e w) I) (v : ℝ) :
    a.motion.Vw v = mass ((p.selected w I ((h.run n).stage v).val).val.map
      (p.strands w).strength) := by
  rw [mass,Multiset.map_map]
  let P := Width.GridRegular.grid base w a.cells.grid
  change (P.row v).Vw = p.total w I ((h.run n).stage v).val abs
  by_cases cut : ∃ i < P.grid.size, v ∈ P.grid.cell i
  · obtain ⟨i,lt,hv⟩ := cut
    rw [P.row_on lt hv,← a.cells.partition.stage lt hv]
    exact (a.principal i lt (hv.1.trans hv.2)).2
  rw [Width.FlightGrid.row,dite_eq_right cut]
  change (a.cells.atCuts v).Vw = _
  rw [a.trace]
  exact p.bare_cut_mass w hi hc v

/-- Short width for a spatial column, including the opposite family.
The ends need only avoid terminal fronts. The initial mass and source
are taken from the same principal register. -/
theorem column_short_width (hi : Short I) (hc : Ends (h.offFronts e w) I)
    (ready : (plan s).ShortReady B b k) (near : e ∈ Ioo t (t+(plan s).θ B)) :
    let D := sSup ((p.baseRun w).D I '' Icc t e)
    let V := mass ((p.selected w I 0).val.map (p.strands w).strength)
    let S := ((p.register w).strip t e I).source (h.slabPeriod n e w).n
    0 ≤ D ∧ D ≤ (plan s).L * ((I.2-I.1) + (plan s).θ B * (V + S + h.mesh.η n)) := by
  let a := (p.actual_slots w I hi).some
  let z := a.cells.data a.read
  have hd := sub_nonneg.mpr hi.1
  have tip : (p.baseRun w).D I e ≤ (plan s).weight * (plan s).speed * (I.2-I.1) := by
    have endSlice : (p.baseRun w).slice I e = I :=
      Prod.ext (p.terminal w I.1) (p.terminal w I.2)
    obtain ⟨bound,integrable⟩ := (a.cells.strip (R := p.baseRun w) rfl (fun _ _ => rfl) hi).weights
      (right_mem_Icc.mpr near.1.le)
    rw [FiniteStrips.Run.D,endSlice,FiniteStrips.width]
    calc
      _ ≤ ∫ _x in I.1..I.2, (plan s).weight :=
        intervalIntegral.integral_mono_on hi.1 (integrable _ _) intervalIntegrable_const
          (fun x _ => (le_abs_self _).trans ((bound x).2.trans (le_max_right _ _)))
      _ = (plan s).weight * (I.2-I.1) := by
        rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (plan s).weight_pos.le (plan s).speed_one) hd
  have slopes := s.slopes (h.slabCap n).unit (h.mesh.grid n).grid.positive.le
  rw [← h.slabFlight_eq n] at slopes
  dsimp only
  rw [← z.run.Dstar_eq]
  refine ⟨z.run.D_nonneg, (plan s).live_width ready z (le_max_left _ _) rfl rfl
    slopes.2 (h.slabPath_mesh n).le (sub_le_iff_le_add'.mpr near.2.le) hd tip ?_⟩
  intro v hv
  have stage : ((h.run n).stage v).val ≤ (h.slabPeriod n e w).n := by
    rw [← p.register_stage w hv.2]
    exact ((p.register w).strip t e (0,0)).index_le _ _
  change a.motion.Vw v ≤ _
  rw [a.bare_principal hc v]
  exact ((p.column_trace w I).bounds (Nat.zero_le _) stage).2

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
