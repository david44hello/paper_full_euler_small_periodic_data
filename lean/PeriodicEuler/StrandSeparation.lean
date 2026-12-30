-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StartSection
public import PeriodicEuler.TerminalSupply

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Localize Crossings PrefixLink.CrossingGeometry
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b v r : ℝ} {L : LineSolver G base}

section
variable (q : z.Division a b) (w : Bool) (i : Fin q.grid.size)

/-- A position modulo one at an interior observation recovers the segment.
The endpoints may carry a whole packet at a single site. -/
theorem middle_pos_inj (hv : v ∈ q.grid.cell i) :
    InjOn (fun s : AssignedStrips.Segment (q.charts w) =>
      Int.fract (s.f.pos (q.grid.cut (i.val+1) - v))) {s | s ∈ q.middleSegments w i} := by
  have orient (x y : ℝ) (eq : Int.fract x = Int.fract y) : Cell.site w x = Cell.site w y := by
    cases w
    · exact (mirror_fract_eq x y).mpr eq
    exact eq
  have live {s : AssignedStrips.Segment (q.charts w)} (hs : s ∈ q.middleSegments w i) :
      q.label w s ∈ (q.cell i).f.F.labels := by
    have idx := (q.cellIndex_eq_iff w s i).mpr ((q.mem_middleSegments w i).mp hs)
    rw [← idx]
    exact (q.label_spec w s).1
  intro s hs t ht eq
  apply q.segment_ext w s (((q.mem_middleSegments w i).mp hs).trans
    ((q.mem_middleSegments w i).mp ht).symm)
  let c := q.cell i
  have pos : 0 < v - c.f.u := sub_pos.mpr (c.left.trans_lt hv.1)
  have lt : v - c.f.u < c.f.Δ := sub_lt_iff_lt_add'.mpr (hv.2.trans_le c.right)
  apply c.f.tune.adjustment.regular.separated.injective
    (c.f.clear _ lt _ ⟨pos, le_rfl⟩) (live hs) (live ht)
  exact (q.middle_site w i v hs).symm.trans ((orient _ _ eq).trans (q.middle_site w i v ht))

theorem middle_pos_ne (hv : v ∈ q.grid.cell i) {s t : AssignedStrips.Segment (q.charts w)}
    (hs : s ∈ q.middleSegments w i) (ht : t ∈ q.middleSegments w i) (ne : s ≠ t) :
    Int.fract (s.f.pos (q.grid.cut (i.val+1) - v)) ≠
      Int.fract (t.f.pos (q.grid.cut (i.val+1) - v)) :=
  fun eq => ne (q.middle_pos_inj w i hv hs ht eq)

theorem middle_circle_ne (hv : v ∈ q.grid.cell i) {s t : AssignedStrips.Segment (q.charts w)}
    (hs : s ∈ q.middleSegments w i) (ht : t ∈ q.middleSegments w i) (ne : s ≠ t) :
    (s.f.pos (q.grid.cut (i.val+1) - v) : Circle) ≠
      (t.f.pos (q.grid.cut (i.val+1) - v) : Circle) := by
  intro eq
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at eq
  obtain ⟨n, hn⟩ := eq
  exact q.middle_pos_ne w i hv hs ht ne (Int.fract_eq_fract.mpr
    ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩)

theorem middleRoster_nodup (hv : v ∈ q.grid.cell i) :
    ((q.middleRoster w i v).map fun g => Int.fract g.x).Nodup := by
  rw [middleRoster, List.map_map]
  apply List.Nodup.map_on
  · intro s hs t ht
    exact q.middle_pos_inj w i hv (Multiset.mem_toList.mp hs) (Multiset.mem_toList.mp ht)
  rw [← Multiset.coe_nodup, Multiset.coe_toList]
  let _ := Fintype.ofFinite (AssignedStrips.Segment (q.charts w))
  exact Multiset.Nodup.filter _ Finset.univ.nodup

/-- The clock counts precisely the physical edits in the departure log.
Mixed tickets may separate two cells with the same stage. -/
theorem middle_stage (origin : ℝ) (hv : v ∈ q.grid.cell i) :
    ((z.physicalRun origin).stage (origin+v)).val = (q.cell i).f.x.size := by
  let c := q.cell i
  have pos : 0 < v - c.f.u := sub_pos.mpr (c.left.trans_lt hv.1)
  have lt : v - c.f.u < c.f.Δ := sub_lt_iff_lt_add'.mpr (hv.2.trans_le c.right)
  have obs := z.tracks.observe_flight c.f.depart c.f.land pos lt origin
  rw [add_sub_cancel] at obs
  exact obs

theorem middle_stage_eq (origin : ℝ) (hv : v ∈ q.grid.cell i) (hr : r ∈ q.grid.cell i) :
    ((z.physicalRun origin).stage (origin+v)).val =
      ((z.physicalRun origin).stage (origin+r)).val :=
  (q.middle_stage i origin hv).trans (q.middle_stage i origin hr).symm

end

variable (q : z.Division 0 b) (w : Bool) (i : Fin q.grid.size)

/-- Truncation changes only the continuation beyond the original flight.
The interior observation is unchanged even in the last retained stage. -/
theorem middle_slabDiagram (origin C : ℝ) (fans : LineModels L) (hv : v ∈ q.grid.cell i)
    {k : ℕ} (hk : k = ((z.physicalRun origin).stage (origin+v)).val) :
    let D := z.slabDiagram origin b w C
    Same (q.middleRoster w i v) ((D.paths k .fast).map (snapshot (v - D.time k))) := by
  subst k
  have ordinary : z.OrdinaryTime (origin+v-origin) := by
    rw [add_sub_cancel_left]
    exact ⟨⟨(q.cell i).start.trans_lt hv.1, hv.2.trans_le (q.cell i).finish⟩,
      (q.cell i).clear v hv⟩
  have elapsed := z.stage_inside origin ordinary
  rw [add_sub_cancel_left] at elapsed
  have same := q.middle_drawing w i origin fans hv
  cases w <;> simp only [slabDiagram, Bool.false_eq_true, ite_false, ite_true,
    Diagram.mirror_time, Diagram.truncate_time, Diagram.mirror_snapshot,
    Diagram.truncate_snapshot _ elapsed.2.le] at same ⊢ <;> exact same

/-- One fixed path list supplies the snapshots throughout the open cell. -/
theorem middle_slabDiagram_at (origin C : ℝ) (fans : LineModels L)
    (hr : r ∈ q.grid.cell i) (hv : v ∈ q.grid.cell i) :
    let k := ((z.physicalRun origin).stage (origin+r)).val
    let D := z.slabDiagram origin b w C
    Same (q.middleRoster w i v) ((D.paths k .fast).map (snapshot (v - D.time k))) :=
  q.middle_slabDiagram w i origin C fans hv (q.middle_stage_eq i origin hr hv)

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
