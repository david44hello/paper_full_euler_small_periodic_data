-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SheetRows
public import PeriodicEuler.SheetDepart
public import PeriodicEuler.SheetPositive
public import PeriodicEuler.SlotClosures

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

theorem sheet_row
    (travel : PassageCap.Travel (z.slabDiagram s b w C) ((z.physicalRun s).stage (s+b)).val C)
    (fans : LineModels L) (k : ℕ) (hk : k ≤ ((z.physicalRun s).stage (s+b)).val) :
    ∃ l, (q.strandBook s w hb).Row (z.slabDiagram s b w C) k l := by
  let a := q.strandBook s w hb
  let D := z.slabDiagram s b w C
  let n := ((z.physicalRun s).stage (s+b)).val
  have time : D.time = z.drawing.time := by cases w <;> rfl
  have weak : z.drawing.time k < b := by
    cases k with
    | zero => exact hb.1.1
    | succ k =>
      have e := z.encounter_time s hb hk
      have eq := congrArg Prod.fst (z.tracks.clock (z.toIndex (s := s) (b := b) ⟨k,hk⟩).isLt).1
      exact eq.trans_lt e.1.2
  by_cases pos : z.drawing.time k < (if k = n then b else z.drawing.time (k+1))
  · obtain ⟨l,r,ord,start,finish,block⟩ := q.stage_block s hb hk pos
    obtain ⟨m,eq,ends⟩ := q.positive_sheet s w hb C travel fans hk pos
    obtain ⟨at_r,at_l,first⟩ := q.slot_closures s w hb ord start finish block
    have live (i : Fin q.grid.size) (hi : i ∈ Icc l r) :
        ∃ v ∈ q.grid.cell i, ((z.physicalRun s).stage (s+v)).val = k := by
      obtain ⟨v,hv⟩ := exists_between (q.cell i).time
      exact ⟨v,hv,block i hi v hv⟩
    have low := (ends l (live _ (left_mem_Icc.mpr ord))).1
    change stamps (q.grid.cut l - D.time k) m = _ at low
    rw [start,time,sub_self] at low
    refine ⟨m,fun _ _ => List.Perm.of_eq eq,?_,?_,?_⟩
    · intro zero
      rw [low,first zero]
    · intro i hi
      obtain ⟨lev,last⟩ := at_l i hi
      rw [a.sheet_depart i last,lev]
      exact low
    intro i hi
    have high := (ends r (live _ (right_mem_Icc.mpr ord))).2
    have lt : k < n := hi ▸ i.isLt
    change stamps (q.grid.cut (r.val+1) - D.time k) m = _ at high
    rw [finish,ite_eq_right lt.ne,time] at high
    rw [at_r i hi,Diagram.dt,time]
    exact high
  have lt : k < n := lt_of_le_of_ne hk (fun eq => pos (by rw [ite_eq_left eq]; exact weak))
  rw [ite_eq_right lt.ne] at pos
  have same : z.drawing.time k = z.drawing.time (k+1) := le_antisymm (z.tracks.layout.forward k (lt.trans_le (z.stage_le_encounters s (s+b))))
    (le_of_not_gt pos)
  obtain ⟨ne,join⟩ := q.slot_zero s w hb lt same
  let i : Fin n := ⟨k,lt⟩
  have read := Strands.Book.still_stamps (a.before i) (a.sheet_unit _ _)
  refine ⟨Strands.Book.still (a.before i),?_,fun zero => (ne zero).elim,?_,?_⟩
  · intro _ gt
    rw [Diagram.dt,time,← same,sub_self] at gt
    exact (lt_irrefl _ gt).elim
  · intro l hl
    exact (read 0).trans (join l i hl rfl).symm
  intro r hr
  have e : r = i := Fin.ext hr
  subst r
  exact read _

end Cycle.Driver.End.Division

end PeriodicEuler
end
end
