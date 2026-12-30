-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSegments
public import PeriodicEuler.SlabSeek
public import PeriodicEuler.MirrorDiagram
public import PeriodicEuler.StripMoves

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open FreeFlight Localize Crossings PrefixLink.CrossingGeometry
open PassageWindow (family)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b v : ℝ} {L : LineSolver G base}
    (q : Division z a b) (w : Bool) (i : Fin q.grid.size)

/-- All occurrences leaving the lower cut and arriving at the upper cut.
The charts run backward through the forward cells. -/
def middleSegments : Multiset (AssignedStrips.Segment (q.charts w)) :=
  (StripMoves.segments (q.charts w)).filter fun s => s.i.val = i.rev.val

theorem mem_middleSegments {s : AssignedStrips.Segment (q.charts w)} :
    s ∈ q.middleSegments w i ↔ s.i.val = i.rev.val := by
  rw [middleSegments, Multiset.mem_filter, and_iff_right (StripMoves.mem_segments s)]

/-- The full signed family at time v, in the coordinates of the backward chart. -/
def middleRoster (v : ℝ) : List Front :=
  (q.middleSegments w i).toList.map fun s =>
    ⟨s.f.pos (q.grid.cut (i.val+1) - v), q.strength w s⟩

/-- Match the cut word before forgetting names. Equal strengths can occur
several times, including on fronts with a common destination. -/
theorem middle_labels :
    ((q.middleSegments w i).toList.map (q.label w)).Perm
      ((q.cell i).cut.word.filter fun n =>
        decide (∃ σ, ((q.cell i).f.x.entries n).kind = some (family w, σ))) := by
  have once : (q.middleSegments w i).toList.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    let _ := Fintype.ofFinite (AssignedStrips.Segment (q.charts w))
    exact Multiset.Nodup.filter _ Finset.univ.nodup
  have level (s : AssignedStrips.Segment (q.charts w)) :
      s ∈ (q.middleSegments w i).toList ↔ s.i.val = i.rev.val := by
    rw [Multiset.mem_toList, q.mem_middleSegments]
  have unique : ((q.middleSegments w i).toList.map (q.label w)).Nodup := by
    refine List.Nodup.map_on ?_ once
    intro s hs t ht eq
    exact q.segment_ext w s (((level s).mp hs).trans ((level t).mp ht).symm) eq
  apply (List.perm_ext_iff_of_nodup unique ((q.cell i).cut.order.unique.filter _)).mpr
  intro n
  rw [List.mem_map, List.mem_filter, decide_eq_true_eq, (q.cell i).live]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have idx := (q.cellIndex_eq_iff w s i).mpr ((level s).mp hs)
    have live := (q.label_spec w s).1
    have kind := q.label_kind w s
    rw [idx] at live kind
    exact ⟨live, _, kind⟩
  rintro ⟨hn, kind⟩
  obtain ⟨s, idx, lab, _⟩ := q.exists_segment w i hn kind
  exact ⟨s, (level s).mpr idx, lab⟩

theorem middle_site (v : ℝ) {s : AssignedStrips.Segment (q.charts w)}
    (hs : s ∈ q.middleSegments w i) :
    Cell.site w (s.f.pos (q.grid.cut (i.val+1) - v)) =
      ((q.cell i).f.F.withSpeeds (q.cell i).f.v).site (q.label w s) (v - (q.cell i).f.u) := by
  have idx := (q.cellIndex_eq_iff w s i).mpr ((q.mem_middleSegments w i).mp hs)
  have lab := q.label_spec w s
  rw [idx] at lab
  obtain ⟨live, k, eq⟩ := lab
  rw [eq, Cell.copy_site live]

private theorem display_labels (F : Scene ℕ) (f : Data) (l : List ℕ) (k : Family) :
    display F f l k =
      (l.filter fun n => decide (∃ σ, (f n).kind = some (k, σ))).map
        fun n => (⟨F.x n, (f n).strength⟩ : Front) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    cases kind : (f n).kind with
    | none => simpa [display, kind] using ih
    | some a =>
      obtain ⟨h, σ⟩ := a
      by_cases same : h = k <;> simpa [display, kind, same, Entry.strength] using ih

/-- Return each chart position to the physical circle before comparing
with the moved scene. The strength is unchanged in both orientations. -/
private theorem middle_display (v : ℝ) :
    let c := q.cell i
    let F := (c.f.F.withSpeeds c.f.v).move (v - c.f.u)
    ((q.middleRoster w i v).map fun g => (⟨Cell.site w g.x, g.σ⟩ : Front)).Perm
      ((display F c.f.x.entries c.cut.word (family w)).map Front.rep) := by
  dsimp only
  rw [display_labels, List.map_map]
  refine List.Perm.trans ?_ ((q.middle_labels w i).map _)
  rw [middleRoster, List.map_map, List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro s hs
  have mem := Multiset.mem_toList.mp hs
  have idx := (q.cellIndex_eq_iff w s i).mpr ((q.mem_middleSegments w i).mp mem)
  have kind := q.label_kind w s
  rw [idx] at kind
  simp only [Function.comp_apply, Front.rep, Entry.strength, kind, q.middle_site w i v mem]
  rfl

private theorem same_oriented {s t : List Front}
    (h : (s.map fun g => (⟨Cell.site w g.x, g.σ⟩ : Front)).Perm (t.map Front.rep)) :
    Same s (if w then t else mirrorFronts t) := by
  cases w
  · have back : Same (mirrorFronts s) t := by
      rw [Same, mirrorFronts, List.map_reverse, List.map_map]
      exact (List.reverse_perm _).trans h
    simpa only [Bool.false_eq_true, ite_false, mirrorFronts_twice] using back.mirror
  exact h

/-- Strictly inside a cell the incoming and outgoing rosters coincide
with the actual gap row, reflected for the slow family. -/
theorem middle_roster (origin : ℝ) (fans : LineModels L) (hv : v ∈ q.grid.cell i) :
    let row := rosterAt (z.physicalRows origin fans (origin+v)) (family w)
    Same (q.middleRoster w i v) (if w then row else mirrorFronts row) := by
  let c := q.cell i
  have pos : 0 < v - c.f.u := sub_pos.mpr (c.left.trans_lt hv.1)
  have lt : v - c.f.u < c.f.Δ := sub_lt_iff_lt_add'.mpr (hv.2.trans_le c.right)
  let g := c.f.atTime pos lt
  have run := c.f.depart.forget
  have row := (Clock.tight run (d.script.safe d.scale run)).fly_clear
    c.f.tune.adjustment pos.le (c.f.clear _ lt)
  have read : Same (rosterAt (z.physicalRows origin fans (origin+v)) (family w))
      (display ((c.f.F.withSpeeds c.f.v).move (v-c.f.u)) c.f.x.entries c.cut.word
        (family w)) := by
    rw [physicalRows, g.timelineRow_eq]
    cases w
    · exact row.signedFronts_display fans.models fans.cone c.cut.order.unique c.cut.order.labels false
    exact row.signedFronts_display fans.models fans.cone c.cut.order.unique c.cut.order.labels true
  exact same_oriented w (List.Perm.trans (q.middle_display w i v) (List.Perm.symm read))

/-- The observation clock of the actual drawing may span several cells
if there are mixed crossings. Use its own stage and elapsed time. -/
theorem middle_snapshot (origin : ℝ) (fans : LineModels L) (hv : v ∈ q.grid.cell i) :
    let e := ((z.physicalRun origin).stage (origin+v)).val
    let row := (z.drawing.paths e (family w)).map (snapshot (v - z.drawing.time e))
    Same (q.middleRoster w i v) (if w then row else mirrorFronts row) := by
  let e := ((z.physicalRun origin).stage (origin+v)).val
  have he : e ≤ z.data.size := Nat.le_of_lt_succ ((z.physicalRun origin).stage (origin+v)).isLt
  have ordinary : z.OrdinaryTime (origin+v-origin) := by
    rw [add_sub_cancel_left]
    exact ⟨⟨(q.cell i).start.trans_lt hv.1, hv.2.trans_le (q.cell i).finish⟩,
      (q.cell i).clear v hv⟩
  have elapsed : origin+v-origin-z.drawing.time e ∈ Ioo 0 (PassageCap.span z.drawing z.data.size e) :=
    z.stage_inside origin ordinary
  rw [add_sub_cancel_left] at elapsed
  have read := z.observed fans.models fans.cone origin he (family w) elapsed
  rw [add_sub_cancel] at read
  have same := q.middle_roster w i origin fans hv
  cases w
  · exact List.Perm.trans same read.mirror
  exact List.Perm.trans same read

/-- In either orientation the roster is the fast snapshot of the
correspondingly oriented drawing. -/
theorem middle_drawing (origin : ℝ) (fans : LineModels L) (hv : v ∈ q.grid.cell i) :
    let e := ((z.physicalRun origin).stage (origin+v)).val
    let D := if w then z.drawing else z.drawing.mirror
    Same (q.middleRoster w i v) ((D.paths e .fast).map (snapshot (v - D.time e))) := by
  have same := q.middle_snapshot w i origin fans hv
  cases w
  · simpa only [Bool.false_eq_true, ite_false, Diagram.mirror_time, Diagram.mirror_snapshot,
      Family.mirror, family] using same
  exact same

/-- An ordinary observation strictly inside the division determines a
unique cell for both orientations and the same backward level. -/
theorem seek_middle (origin : ℝ) (fans : LineModels L) (hv : v ∈ Ioo a b)
    (clear : v ∉ z.ticketTimes) :
    ∃! i : Fin q.grid.size, v ∈ q.grid.cell i ∧ q.level v = i.rev.val ∧ ∀ w : Bool,
      let e := ((z.physicalRun origin).stage (origin+v)).val
      let D := if w then z.drawing else z.drawing.mirror
      Same (q.middleRoster w i v) ((D.paths e .fast).map (snapshot (v - D.time e))) := by
  obtain ⟨i, hi, unique⟩ := q.seek_open hv clear
  exact ⟨i, ⟨hi, q.level_of_mem ⟨hi.1, hi.2.le⟩, fun w => q.middle_drawing w i origin fans hi⟩,
    fun k hk => unique k hk.1⟩

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
