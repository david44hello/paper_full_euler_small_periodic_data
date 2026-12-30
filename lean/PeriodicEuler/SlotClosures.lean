-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandSheet
public import PeriodicEuler.StrandInside

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b) {k : ℕ}

private theorem slot_date (i : z.PrefixIndex s b) :
    q.date ((q.strandBook s w hb).event i).level = z.drawing.time (i.val+1) :=
  (q.date_edit s hb w i).trans (congrArg Prod.fst (z.tracks.clock (z.toIndex i).isLt).1).symm

private theorem slot_bound (i : z.PrefixIndex s b) :
    ((q.strandBook s w hb).event i).level ∈ Iic q.grid.size :=
  (((q.strandBook s w hb).inside i).2.trans_eq (q.length_charts w)).le

/-- The right edge of a positive stage sees the whole incoming sheet.
At the left edge the preceding edit closes its time group, or the block
starts at the initial level. -/
theorem slot_closures {l r : Fin q.grid.size} (lr : l ≤ r)
    (start : q.grid.cut l = z.drawing.time k)
    (finish : q.grid.cut (r.val+1) =
      (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1)))
    (block : ∀ i ∈ Icc l r, ∀ v ∈ q.grid.cell i, ((z.physicalRun s).stage (s+v)).val = k) :
    let a := q.strandBook s w hb
    (∀ j : z.PrefixIndex s b, j.val = k → a.before j = a.arriving r.rev.val) ∧
    (∀ j : z.PrefixIndex s b, j.val+1 = k → (a.event j).level = l.rev.val+1 ∧
      ∀ i, j < i → (a.event i).level < (a.event j).level) ∧
    (k = 0 → l.rev.val+1 = (q.charts w).length) := by
  intro a
  have left : q.date (l.rev.val+1) = z.drawing.time k := by
    unfold date
    rw [show q.grid.size - (l.rev.val+1) = l.val by rw [Fin.val_rev]; omega, start]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hk := hj.symm.trans_lt j.isLt
    have level : (a.event j).level = r.rev.val := by
      apply q.date_strictAntiOn.injOn (q.slot_bound s w hb j) r.rev.isLt.le
      rw [q.slot_date, hj, date, Fin.val_rev, Nat.sub_sub_self r.isLt, finish, ite_eq_right hk.ne]
    obtain ⟨v,hv⟩ := exists_between (q.cell r).time
    have cut := q.middle_cut s w hb r hv
    rw [block r ⟨lr,le_rfl⟩ v hv, ← hj] at cut
    have clear (X : AssignedStrips.Point) (hx : X.level = r.rev.val) : ¬ a.doneAt j.val X := by
      rintro ⟨i,hi,rfl⟩
      exact ((cut.2.2.2 i).mpr hi).ne hx.symm
    have empty : ((StripMoves.segments (q.charts w)).filter fun f =>
        f.foot.level = r.rev.val ∧ a.doneAt j.val f.foot) = 0 :=
      Multiset.filter_eq_nil.mpr fun _ _ h => clear _ h.1 h.2
    rw [Strands.Book.before, level, Strands.Book.sheet, empty, Multiset.map_zero, add_zero,
      Strands.Book.arriving]
    apply congrArg (Multiset.map a.topStamp)
    refine @Multiset.filter_congr _ _ _ ?_ ?_ _ ?_
    exact fun f _ => ⟨And.left, fun h => ⟨h,clear _ h⟩⟩
  · intro j hj
    constructor
    · apply q.date_strictAntiOn.injOn (q.slot_bound s w hb j) l.rev.isLt
      rw [q.slot_date, hj, left]
    intro i hji
    have ki : k ≤ i.val := hj.symm.le.trans (Fin.lt_def.mp hji)
    have pos := (q.grid.mono (Fin.le_def.mp lr)).trans_lt (q.cell r).time
    rw [start, finish, ite_eq_right (ki.trans_lt i.isLt).ne] at pos
    have later : z.drawing.time k < z.drawing.time (i.val+1) :=
      pos.trans_le (z.tracks.layout.time_le (Nat.succ_le_succ ki) (z.toIndex i).isLt)
    rw [← hj, ← q.slot_date s w hb j, ← q.slot_date s w hb i] at later
    exact lt_of_le_of_ne (a.sorted j i hji).1 fun e => later.ne (congrArg q.date e.symm)
  intro zero
  rw [q.length_charts]
  apply q.date_strictAntiOn.injOn l.rev.isLt (mem_Iic.mpr le_rfl)
  rw [left, zero, date, Nat.sub_self]
  exact z.tracks.layout.zero.trans q.grid.first.symm

/-- A zero-duration stage lies between two edits on the same level.
Both adjacent sheets count precisely the first k edits. -/
theorem slot_zero (hk : k < ((z.physicalRun s).stage (s+b)).val)
    (same : z.drawing.time k = z.drawing.time (k+1)) :
    let a := q.strandBook s w hb
    k ≠ 0 ∧ ∀ i j : z.PrefixIndex s b, i.val+1 = k → j.val = k → a.after i = a.before j := by
  intro a
  constructor
  · intro zero
    have pos : 0 < z.drawing.time (k+1) :=
      (z.encounter_time s hb hk).1.1.trans_eq (q.stamp s hb w ⟨k,hk⟩).symm
    rw [← same, zero] at pos
    exact pos.ne z.tracks.layout.zero.symm
  intro i j hi hj
  have level : (a.event i).level = (a.event j).level := by
    apply q.date_strictAntiOn.injOn (q.slot_bound s w hb i) (q.slot_bound s w hb j)
    rw [q.slot_date, q.slot_date, hi, hj, same]
  rw [Strands.Book.after, Strands.Book.before, level, hi, hj]

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
