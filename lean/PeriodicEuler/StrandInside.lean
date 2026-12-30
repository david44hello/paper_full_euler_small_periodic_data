-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandStage
public import PeriodicEuler.StrandSeparation

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b v : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b)
    (i : Fin q.grid.size) {k : ℕ}

private theorem counted {e : ℕ} (he : e < z.encounters.length) :
    e < ((z.physicalRun s).stage (s+v)).val ↔ z.drawing.time (e+1) ≤ v := by
  rw [← add_le_add_iff_left s]
  exact z.tracks.layout.observe s (s+v) he

include hb in
private theorem physical_boundary (e : z.PrefixIndex s b) :
    ∃ a c : Fin q.grid.size, q.grid.cut (a.val+1) = z.drawing.time (e.val+1) ∧
      q.grid.cut c.val = z.drawing.time (e.val+1) ∧ q.level (z.edit e).time = a.rev.val := by
  obtain ⟨a,c,next,cut,_,_,level⟩ := q.seek_encounter s hb e.isLt
  have time : z.drawing.time (e.val+1) = (z.edit e).time :=
    congrArg Prod.fst (z.tracks.clock (z.toIndex e).isLt).1
  rw [time]
  exact ⟨a,c,cut,by rw [next]; exact cut,level⟩

/-- A cell interior separates whole time groups. Its reversed layer cuts
the book just after all physical edits counted by the observation. -/
theorem middle_cut (hv : v ∈ q.grid.cell i) :
    (q.strandBook s w hb).Cut ((z.physicalRun s).stage (s+v)).val
      (fun X => i.rev.val < X.level) := by
  refine ⟨fun _ h => (h.le.trans (Nat.zero_le _)).not_gt,
    fun _ h => i.rev.isLt.trans_eq (h.trans (q.length_charts w)).symm,
    fun _ _ lt h => h.trans lt,?_⟩
  intro e
  obtain ⟨a,_,cut,_,level⟩ := q.physical_boundary s hb e
  change i.rev.val < q.level (z.edit (s := s) (b := b) e).time ↔ _
  rw [level, counted s (e := e.val) (z.toIndex e).isLt, ← cut, Fin.val_rev, Fin.val_rev]
  constructor
  · intro h
    exact (q.grid.mono (show a.val+1 ≤ i.val by omega)).trans hv.1.le
  intro h
  have lt : a.val < i.val :=
    lt_of_not_ge fun le => hv.2.not_ge ((q.grid.mono (Nat.succ_le_succ le)).trans h)
  omega

/-- The names seen in this cell are exactly the live names, with multiplicity. -/
theorem middle_live (hv : v ∈ q.grid.cell i) :
    ((q.strandBook s w hb).live ((z.physicalRun s).stage (s+v)).val).val =
      (q.middleSegments w i).map (q.strandBook s w hb).name := by
  rw [(q.strandBook s w hb).live_eq (q.middle_cut s w hb i hv)]
  apply congrArg (Multiset.map (q.strandBook s w hb).name)
  unfold throughCut middleSegments
  refine @Multiset.filter_congr _ _ _ ?_ ?_ _ ?_
  intro f _
  change i.rev.val < f.i.val + 1 ∧ ¬ i.rev.val < f.i.val ↔ f.i.val = i.rev.val
  omega

theorem middle_stage_le (hv : v ∈ q.grid.cell i) :
    ((z.physicalRun s).stage (s+v)).val ≤ ((z.physicalRun s).stage (s+b)).val := by
  have vb := hv.2.trans_le ((q.grid.mono i.isLt).trans q.grid.last.le)
  apply le_of_not_gt
  intro lt
  have he := lt.trans_le (z.stage_le_encounters s (s+v))
  have seen := (counted s he).mp lt
  exact (lt_irrefl _ ((counted s he).mpr (seen.trans vb.le)))

/-- The open physical interval detects the stage of any cell interior.
In particular, a stage of zero duration has no such observation. -/
theorem middle_stage_iff (hv : v ∈ q.grid.cell i)
    (hk : k ≤ ((z.physicalRun s).stage (s+b)).val) :
    ((z.physicalRun s).stage (s+v)).val = k ↔
      v ∈ Ioo (z.drawing.time k)
        (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1)) := by
  have lower : k ≤ ((z.physicalRun s).stage (s+v)).val ↔ z.drawing.time k < v := by
    cases k with
    | zero => exact iff_of_true (Nat.zero_le _) ((q.cell i).start.trans_lt hv.1)
    | succ e =>
      have he : e < z.encounters.length := hk.trans (z.stage_le_encounters s (s+b))
      have ordinary : z.OrdinaryTime v :=
        ⟨⟨(q.cell i).start.trans_lt hv.1,hv.2.trans_le (q.cell i).finish⟩,(q.cell i).clear v hv⟩
      exact (counted s he).trans ⟨fun le => lt_of_le_of_ne le (z.plain ordinary e he),
        fun lt => lt.le⟩
  have upper : ((z.physicalRun s).stage (s+v)).val ≤ k ↔
      v < (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1)) := by
    split
    · rename_i eq
      rw [eq]
      exact iff_of_true (q.middle_stage_le s i hv)
        (hv.2.trans_le ((q.grid.mono i.isLt).trans q.grid.last.le))
    · rename_i ne
      have he := (lt_of_le_of_ne hk ne).trans_le (z.stage_le_encounters s (s+b))
      rw [← not_lt, counted s he, not_le]
  exact ⟨fun eq => ⟨lower.mp eq.ge,upper.mp eq.le⟩,
    fun h => le_antisymm (upper.mpr h.2) (lower.mpr h.1)⟩

/-- The closed cells of a consecutive block also cover its internal cuts. -/
theorem block_cover {l r : Fin q.grid.size} (lr : l ≤ r)
    (hv : v ∈ Icc (q.grid.cut l) (q.grid.cut (r.val+1))) :
    ∃ i ∈ Icc l r, v ∈ Icc (q.grid.cut i.val) (q.grid.cut (i.val+1)) := by
  rcases hv.1.eq_or_lt with eq|lt
  · exact ⟨l,⟨le_rfl,lr⟩,hv.1,eq.ge.trans (q.grid.step _)⟩
  have inside : v ∈ Ioc 0 b :=
    ⟨(q.cell l).start.trans_lt lt,hv.2.trans ((q.grid.mono r.isLt).trans q.grid.last.le)⟩
  obtain ⟨i,hi,_⟩ := q.seek_Ioc inside
  refine ⟨i,⟨?_,?_⟩,hi.1.le,hi.2⟩
  · exact le_of_not_gt fun h => lt.not_ge (hi.2.trans (q.grid.mono (Fin.lt_def.mp h)))
  exact le_of_not_gt fun h => hi.1.not_ge (hv.2.trans (q.grid.mono (Fin.lt_def.mp h)))

include hb in
/-- Each physical stage of positive duration occupies one nonempty block
of cells. Mixed tickets may give the block several cells. -/
theorem stage_block (hk : k ≤ ((z.physicalRun s).stage (s+b)).val)
    (pos : z.drawing.time k <
      (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1))) :
    ∃ l r : Fin q.grid.size, l ≤ r ∧ q.grid.cut l = z.drawing.time k ∧
      q.grid.cut (r.val+1) =
        (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1)) ∧
      ∀ i ∈ Icc l r, ∀ v ∈ q.grid.cell i, ((z.physicalRun s).stage (s+v)).val = k := by
  have left : ∃ l : Fin q.grid.size, q.grid.cut l = z.drawing.time k := by
    cases k with
    | zero => exact ⟨q.initialIndex hb.1.1,q.grid.first⟩
    | succ e =>
      obtain ⟨_,l,_,cut,_⟩ := q.physical_boundary s hb ⟨e,hk⟩
      exact ⟨l,cut⟩
  have right : ∃ r : Fin q.grid.size, q.grid.cut (r.val+1) =
      (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1)) := by
    split
    · obtain ⟨r,hr,_⟩ := q.seek_Ioc (show b ∈ Ioc 0 b from ⟨hb.1.1,le_rfl⟩)
      exact ⟨r,le_antisymm ((q.grid.mono r.isLt).trans q.grid.last.le) hr.2⟩
    · rename_i ne
      obtain ⟨r,_,cut,_,_⟩ := q.physical_boundary s hb ⟨k,lt_of_le_of_ne hk ne⟩
      exact ⟨r,cut⟩
  obtain ⟨l,hl⟩ := left
  obtain ⟨r,hr⟩ := right
  rw [← hl,← hr] at pos
  refine ⟨l,r,le_of_not_gt fun h => pos.not_ge (q.grid.mono (Fin.lt_def.mp h)),hl,hr,?_⟩
  intro i hi v hv
  apply (q.middle_stage_iff s i hv hk).mpr
  rw [← hl,← hr]
  exact ⟨(q.grid.mono hi.1).trans_lt hv.1,hv.2.trans_le (q.grid.mono (Nat.succ_le_succ hi.2))⟩

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
