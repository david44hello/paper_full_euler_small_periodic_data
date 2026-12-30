-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabList
public import PeriodicEuler.SlabJoin

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b l r : ℝ}

namespace Division
variable (q : Division z a b)

/-- At a cut, select the cell ending there. -/
theorem seek_Ioc (hl : l ∈ Ioc a b) :
    ∃! i : Fin q.grid.size, l ∈ Ioc (q.grid.cut i) (q.grid.cut (i.val+1)) := by
  have find (n : ℕ) (hn : n ≤ q.grid.size) (h : l ≤ q.grid.cut n) :
      ∃ i : Fin q.grid.size, l ∈ Ioc (q.grid.cut i) (q.grid.cut (i.val+1)) := by
    induction n with
    | zero => exact (hl.1.not_ge (h.trans q.grid.first.le)).elim
    | succ n ih =>
      rcases lt_or_ge (q.grid.cut n) l with lt | le
      · exact ⟨⟨n,hn⟩,lt,h⟩
      exact ih (Nat.le_of_succ_le hn) le
  obtain ⟨i,hi⟩ := find _ le_rfl (hl.2.trans q.grid.last.ge)
  refine ⟨i,hi,fun k hk => ?_⟩
  rcases lt_trichotomy k.val i.val with lt | eq | gt
  · exact (hi.1.not_ge (hk.2.trans (q.grid.mono lt))).elim
  · exact Fin.ext eq
  exact (hk.1.not_ge (hi.2.trans (q.grid.mono gt))).elim

/-- An interior ticket is the common cut of the incoming and outgoing cells.
The half-open flight bounds are the hypotheses of `FlightAt.slab_landing`. -/
theorem seek_ticket (hl : l ∈ Ioo a b) (ticket : l ∈ z.ticketTimes) :
    ∃ i k : Fin q.grid.size, k.val = i.val+1 ∧ q.grid.cut (i.val+1) = l ∧
      l ∈ Ioc (q.cell i).f.u ((q.cell i).f.u + (q.cell i).f.Δ) ∧
      l ∈ Ico (q.cell k).f.u ((q.cell k).f.u + (q.cell k).f.Δ) := by
  obtain ⟨i,hi,_⟩ := q.seek_Ioc ⟨hl.1,hl.2.le⟩
  have cut := (hi.2.eq_or_lt.resolve_right fun h => (q.cell i).clear l ⟨hi.1,h⟩ ticket).symm
  have next : i.val+1 < q.grid.size := by
    apply lt_of_not_ge
    intro h
    exact hl.2.not_ge (q.grid.last.ge.trans ((q.grid.mono h).trans cut.le))
  let k : Fin q.grid.size := ⟨i.val+1,next⟩
  have start : q.grid.cut k = l := cut
  exact ⟨i,k,rfl,cut,⟨(q.cell i).left.trans_lt hi.1,hi.2.trans (q.cell i).right⟩,
    (q.cell k).left.trans start.le,start.ge.trans_lt ((q.cell k).time.trans_le (q.cell k).right)⟩

/-- Away from tickets the time lies strictly between consecutive cuts. -/
theorem seek_open (hl : l ∈ Ioo a b) (clear : l ∉ z.ticketTimes) :
    ∃! i : Fin q.grid.size, l ∈ q.grid.cell i := by
  obtain ⟨i,hi,unique⟩ := q.seek_Ioc ⟨hl.1,hl.2.le⟩
  refine ⟨i,⟨hi.1,lt_of_le_of_ne hi.2 ?_⟩,fun k hk => unique k ⟨hk.1,hk.2.le⟩⟩
  intro eq
  rcases Nat.eq_or_lt_of_le i.isLt with last | lt
  · exact hl.2.ne (eq.trans ((congrArg q.grid.cut last).trans q.grid.last))
  exact clear (eq.symm ▸ q.hit _ lt (Nat.succ_ne_zero _))

/-- Inside the division an open flight cannot extend past either
neighboring ticket. The outer cuts may truncate the flight. -/
theorem mem_flight_iff (hl : l ∈ Ioo a b) (i : Fin q.grid.size) :
    l ∈ Ioo (q.cell i).f.u ((q.cell i).f.u + (q.cell i).f.Δ) ↔ l ∈ q.grid.cell i := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => ⟨(q.cell i).left.trans_lt h.1,h.2.trans_le (q.cell i).right⟩⟩
  · by_cases first : i.val = 0
    · rw [first,q.grid.first]
      exact hl.1
    have edge := (q.cell i).f.ticket_outside (q.hit _ i.isLt first)
    exact (edge.resolve_right ((q.cell i).time.trans_le (q.cell i).right).not_ge).trans_lt h.1
  rcases Nat.eq_or_lt_of_le i.isLt with last | lt
  · rw [show i.val+1 = q.grid.size from last,q.grid.last]
    exact hl.2
  have edge := (q.cell i).f.ticket_outside (q.hit _ lt (Nat.succ_ne_zero _))
  exact h.2.trans_le (edge.resolve_left ((q.cell i).left.trans_lt (q.cell i).time).not_ge)

theorem seek_flight (hl : l ∈ Ioo a b) (clear : l ∉ z.ticketTimes) :
    ∃! i : Fin q.grid.size, l ∈ Ioo (q.cell i).f.u ((q.cell i).f.u + (q.cell i).f.Δ) := by
  simp only [q.mem_flight_iff hl]
  exact q.seek_open hl clear

/-- Count the left endpoints reached on the way backward from b to l.
Simultaneous edits have one time and hence one level. -/
def level (l : ℝ) : ℕ :=
  q.grid.size - ((Finset.range q.grid.size).filter fun n => q.grid.cut n < l).card

theorem level_of_mem {i : Fin q.grid.size}
    (hi : l ∈ Ioc (q.grid.cut i) (q.grid.cut (i.val+1))) :
    q.level l = i.rev.val := by
  have eq : ((Finset.range q.grid.size).filter fun n => q.grid.cut n < l) =
      Finset.range (i.val+1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => lt_of_not_ge fun le => h.2.not_ge (hi.2.trans (q.grid.mono le))
    intro h
    have le := Nat.le_of_lt_succ h
    exact ⟨le.trans_lt i.isLt,(q.grid.mono le).trans_lt hi.1⟩
  rw [level,eq,Finset.card_range,Fin.val_rev]

theorem level_eq {i : Fin q.grid.size} (cut : q.grid.cut (i.val+1) = l) :
    q.level l = i.rev.val :=
  q.level_of_mem ⟨(q.cell i).time.trans_eq cut,cut.ge⟩

theorem level_lt (hl : l ∈ Ioo a b) (ticket : l ∈ z.ticketTimes)
    (hr : r ∈ Ioo a b) (lt : l < r) : q.level r < q.level l := by
  obtain ⟨i,_,_,cut,_⟩ := q.seek_ticket hl ticket
  obtain ⟨k,hk,_⟩ := q.seek_Ioc ⟨hr.1,hr.2.le⟩
  have ord : i.val+1 < k.val+1 :=
    lt_of_not_ge fun h => lt.not_ge (hk.2.trans ((q.grid.mono h).trans cut.le))
  rw [q.level_eq cut,q.level_of_mem hk,Fin.val_rev,Fin.val_rev]
  omega

theorem level_strictAntiOn :
    StrictAntiOn q.level (Ioo a b ∩ (z.ticketTimes : Set ℝ)) :=
  fun _ hl _ hr lt => q.level_lt hl.1 hl.2 hr.1 lt

theorem cut_level (hl : l ∈ Ioo a b) (ticket : l ∈ z.ticketTimes) :
    q.grid.cut (q.grid.size - q.level l) = l := by
  obtain ⟨i,_,_,cut,_⟩ := q.seek_ticket hl ticket
  rw [q.level_eq cut,Fin.val_rev,Nat.sub_sub_self i.isLt,cut]

theorem elapsed_take_level (w : Bool) (hl : l ∈ Ioo a b) (ticket : l ∈ z.ticketTimes) :
    Backward.elapsed ((q.slabs w).take (q.level l)) = b - l := by
  rw [q.elapsed_take,q.cut_level hl ticket]

end Division

theorem stage_le_encounters (z : d.End) (s t : ℝ) :
    ((z.physicalRun s).stage t).val ≤ z.encounters.length :=
  Nat.le_of_lt_succ ((z.physicalRun s).stage t).isLt

/-- At an ordinary observation every physical edit counted by the stage
has positive time strictly before the observation. -/
theorem encounter_time (z : d.End) (s : ℝ) (hb : z.OrdinaryTime b)
    {e : ℕ} (he : e < ((z.physicalRun s).stage (s+b)).val) :
    let t := (z.encounters.get ⟨e,he.trans_le (z.stage_le_encounters s (s+b))⟩).time
    t ∈ Ioo 0 b ∧ t ∈ z.ticketTimes := by
  let i : Fin z.encounters.length := ⟨e,he.trans_le (z.stage_le_encounters s (s+b))⟩
  have mem := (List.mem_filter.mp (List.get_mem z.encounters i)).1
  have ticket := z.mem_ticketTimes.mpr ⟨_,mem,rfl⟩
  have time : z.drawing.time (e+1) = (z.encounters.get i).time :=
    congrArg Prod.fst (z.tracks.clock i.isLt).1
  have seen : s + z.drawing.time (e+1) ≤ s+b :=
    (z.tracks.layout.observe s (s+b) i.isLt).mp he
  rw [time,add_le_add_iff_left] at seen
  exact ⟨⟨(z.valid i).1.time.1,lt_of_le_of_ne seen fun eq => hb.2 (eq ▸ ticket)⟩,ticket⟩

theorem Division.seek_encounter (q : Division z 0 b) (s : ℝ) (hb : z.OrdinaryTime b)
    {e : ℕ} (he : e < ((z.physicalRun s).stage (s+b)).val) :
    let t := (z.encounters.get ⟨e,he.trans_le (z.stage_le_encounters s (s+b))⟩).time
    ∃ i k : Fin q.grid.size, k.val = i.val+1 ∧ q.grid.cut (i.val+1) = t ∧
      t ∈ Ioc (q.cell i).f.u ((q.cell i).f.u + (q.cell i).f.Δ) ∧
      t ∈ Ico (q.cell k).f.u ((q.cell k).f.u + (q.cell k).f.Δ) ∧
      q.level t = i.rev.val := by
  obtain ⟨ht,ticket⟩ := z.encounter_time s hb he
  obtain ⟨i,k,next,cut,left,right⟩ := q.seek_ticket ht ticket
  exact ⟨i,k,next,cut,left,right,q.level_eq cut⟩

/-- Two entries of the observed physical prefix are strictly reversed
in the slab list when they belong to different time groups. -/
theorem Division.encounter_level_lt (q : Division z 0 b) (s : ℝ) (hb : z.OrdinaryTime b)
    {e f : Fin z.encounters.length} (ef : e < f)
    (hf : f.val < ((z.physicalRun s).stage (s+b)).val)
    (ne : (z.encounters.get e).time ≠ (z.encounters.get f).time) :
    q.level (z.encounters.get f).time < q.level (z.encounters.get e).time := by
  have le := (z.reel.tape.ordered e.isLt f.isLt ef).1
  obtain ⟨he,ticket⟩ := z.encounter_time s hb (lt_trans (Fin.lt_def.mp ef) hf)
  exact q.level_lt he ticket (z.encounter_time s hb hf).1 (lt_of_le_of_ne le ne)

end Cycle.Driver.End
end PeriodicEuler
end
end
