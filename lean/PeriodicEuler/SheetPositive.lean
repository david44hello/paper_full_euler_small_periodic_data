-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandSheet

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Crossings Localize PrefixLink.CrossingGeometry
open StripProduct (Mark stamp stamps track)
open Cycle.Driver.End
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} {L : LineSolver G base}

private theorem sheet_rise (t : ℕ → ℝ) {l r : ℕ} (lr : l ≤ r)
    (h : t l < t (r+1)) :
    ∃ i, l ≤ i ∧ i ≤ r ∧ t i < t (i+1) := by
  induction r, lr using Nat.le_induction with
  | base => exact ⟨l, le_rfl, le_rfl, h⟩
  | succ r hr ih =>
    by_cases step : t (r+1) < t (r+1+1)
    · exact ⟨r+1, Nat.le_succ_of_le hr, le_rfl, step⟩
    obtain ⟨i, hi, hir, rise⟩ := ih (h.trans_le (le_of_not_gt step))
    exact ⟨i, hi, Nat.le_succ_of_le hir, rise⟩

private theorem sheet_cell (q : z.Division 0 b) (s : ℝ)
    (hb : z.OrdinaryTime b) {k : ℕ}
    (hk : k ≤ ((z.physicalRun s).stage (s+b)).val)
    (pos : z.drawing.time k <
      (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1))) :
    ∃ i : Fin q.grid.size, ∃ v ∈ q.grid.cell i,
      ((z.physicalRun s).stage (s+v)).val = k := by
  obtain ⟨l, r, lr, hl, hr, block⟩ := q.stage_block s hb hk pos
  have rise : q.grid.cut l.val < q.grid.cut (r.val+1) := by
    rw [hl, hr]
    exact pos
  obtain ⟨n, hn, hnr, hlt⟩ := sheet_rise q.grid.cut
    (show l.val ≤ r.val from lr) rise
  let i : Fin q.grid.size := ⟨n, lt_of_le_of_lt hnr r.isLt⟩
  obtain ⟨v, hv₁, hv₂⟩ := exists_between hlt
  have hv : v ∈ q.grid.cell i := ⟨hv₁, hv₂⟩
  exact ⟨i, v, hv, block i ⟨hn, hnr⟩ v hv⟩

private theorem sheet_segments (q : z.Division 0 b) (w : Bool)
    (i : Fin q.grid.size) :
    q.middleSegments w i =
      (StripMoves.segments (q.charts w)).filter
        (fun x => x.i.val = i.rev.val) := rfl

private theorem sheet_duration (q : z.Division 0 b) (w : Bool)
    (i : Fin q.grid.size) (x : AssignedStrips.Segment (q.charts w))
    (hx : x ∈ q.middleSegments w i) :
    x.chart.slab.T = q.grid.cut (i.val+1) - q.grid.cut i.val := by
  rw [sheet_segments q w i] at hx
  have hi : x.i.val = i.rev.val := (Multiset.mem_filter.mp hx).2
  rw [← q.cellIndex_eq_iff] at hi
  rw [q.segment_chart, hi]
  exact (q.lifts i w).length

private theorem sheet_top_pos {R : AssignedStrips.Run}
    (x : AssignedStrips.Segment R) :
    Int.fract (x.f.pos 0) = x.top.x := by
  have hz : x.f.pos 0 = x.f.x := by
    simp [Backward.Front.pos]
  rw [hz]
  change Int.fract x.f.x = x.f.x
  rw [Int.fract, Int.floor_eq_zero_iff.mpr x.unit, Int.cast_zero, sub_zero]

private theorem sheet_ride_endpoints (q : z.Division 0 b) (w : Bool)
    (i : Fin q.grid.size) {v t₀ : ℝ} (hv : v ∈ q.grid.cell i)
    {f : Track} {x : AssignedStrips.Segment (q.charts w)}
    (ride : q.MiddleRide w i t₀ f x) :
    Int.fract (f.x (q.grid.cut i.val - t₀)) = x.foot.x ∧
    Int.fract (f.x (q.grid.cut (i.val+1) - t₀)) = x.top.x := by
  have le : q.grid.cut i.val ≤ q.grid.cut (i.val+1) :=
    hv.1.le.trans hv.2.le
  constructor
  · have h := ride.2.2 (q.grid.cut i.val) ⟨le_rfl, le⟩
    change Int.fract (f.x (q.grid.cut i.val - t₀)) = Int.fract x.start
    rw [AssignedStrips.Segment.start, sheet_duration q w i x ride.1]
    exact h
  · have h := ride.2.2 (q.grid.cut (i.val+1)) ⟨le, le_rfl⟩
    rw [sub_self] at h
    exact h.trans (sheet_top_pos x)

private theorem sheet_map_stamps {R : AssignedStrips.Run} {α : Type}
    (l : List α) (mark : α → Mark R)
    (seg : α → AssignedStrips.Segment R)
    {S : Multiset (AssignedStrips.Segment R)}
    (hm : (l.map seg : Multiset _) = S)
    (t : ℝ) (read : AssignedStrips.Segment R → Strands.Book.Stamp R)
    (eq : ∀ f, stamp t (mark f) = read (seg f)) :
    stamps t (l.map mark) = S.map read := by
  have he : stamp t ∘ mark = read ∘ seg := funext eq
  rw [← hm]
  change (↑((l.map mark).map (stamp t)) : Multiset (Strands.Book.Stamp R)) =
    ↑((l.map seg).map read)
  rw [List.map_map, List.map_map, he]

/-- Positive physical duration gives a marked list and both endpoint sheets. -/
theorem Cycle.Driver.End.Division.positive_sheet (q : z.Division 0 b) (s : ℝ)
    (w : Bool) (hb : z.OrdinaryTime b) (C : ℝ)
    (travel : PassageCap.Travel (z.slabDiagram s b w C) ((z.physicalRun s).stage (s+b)).val C)
    (fans : LineModels L) {k : ℕ} (hk : k ≤ ((z.physicalRun s).stage (s+b)).val)
    (pos : z.drawing.time k <
      (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1))) :
    let D := z.slabDiagram s b w C
    let a := q.strandBook s w hb
    ∃ l : List (Mark (q.charts w)), l.map (track (q.strength w)) = D.paths k .fast ∧
      ∀ i : Fin q.grid.size,
        (∃ v ∈ q.grid.cell i, ((z.physicalRun s).stage (s+v)).val = k) →
        stamps (q.grid.cut i - D.time k) l = a.departing (i.rev.val+1) ∧
        stamps (q.grid.cut (i.val+1) - D.time k) l = a.arriving i.rev.val := by
  intro D a
  obtain ⟨label, _, across⟩ := q.strand_across s w hb C travel fans hk pos
  let paths := D.paths k .fast
  have assign (i : Fin q.grid.size) {v : ℝ} (hv : v ∈ q.grid.cell i)
      (he : ((z.physicalRun s).stage (s+v)).val = k) :
      ∃ seg : {f // f ∈ paths} → AssignedStrips.Segment (q.charts w),
        (∀ f, q.MiddleRide w i (D.time k) f.val (seg f)) ∧
        (∀ f, a.name (seg f) = label f) ∧
        (paths.attach.map seg : Multiset _) = q.middleSegments w i := by
    let seg := fun f : {f // f ∈ paths} =>
      (across f i ⟨v, hv, he⟩).choose
    have spec (f : {f // f ∈ paths}) :
        q.MiddleRide w i (D.time k) f.val (seg f) ∧
          a.name (seg f) = label f :=
      (across f i ⟨v, hv, he⟩).choose_spec
    refine ⟨seg, fun f => (spec f).1, fun f => (spec f).2, ?_⟩
    have hm := q.middle_ride_map w i s C fans hv
    rw [he] at hm
    exact hm seg (fun f => (spec f).1)
  obtain ⟨i₀, v₀, hv₀, he₀⟩ := sheet_cell q s hb hk pos
  obtain ⟨seg₀, ride₀, name₀, _⟩ := assign i₀ hv₀ he₀
  let mark : {f // f ∈ paths} → Mark (q.charts w) :=
    fun f => (a.last (seg₀ f), f.val.x)
  refine ⟨paths.attach.map mark, ?_, ?_⟩
  · have eq : track (q.strength w) ∘ mark =
        (Subtype.val : {f // f ∈ paths} → Track) := by
      funext f
      change (⟨f.val.x, q.strength w (a.last (seg₀ f))⟩ : Track) = f.val
      rw [a.strength_last, (ride₀ f).2.1]
    change (paths.attach.map mark).map (track (q.strength w)) = paths
    rw [List.map_map, eq]
    simp
  · rintro i ⟨v, hv, he⟩
    obtain ⟨seg, ride, name, hm⟩ := assign i hv he
    have same (f : {f // f ∈ paths}) : a.last (seg₀ f) = a.last (seg f) :=
      a.last_eq_iff.mpr ((name₀ f).trans (name f).symm)
    have ends (f : {f // f ∈ paths}) :=
      sheet_ride_endpoints q w i hv (ride f)
    have dep : a.departing (i.rev.val+1) =
        (q.middleSegments w i).map a.footStamp := by
      rw [sheet_segments q w i]
      simp [Strands.Book.departing, AssignedStrips.Segment.foot]
    have arr : a.arriving i.rev.val =
        (q.middleSegments w i).map a.topStamp := by
      exact congrArg (Multiset.map a.topStamp) (sheet_segments q w i).symm
    rw [dep, arr]
    constructor
    · refine sheet_map_stamps paths.attach mark seg hm
        (q.grid.cut i.val - D.time k) a.footStamp ?_
      intro f
      exact Prod.ext (same f) (ends f).1
    · refine sheet_map_stamps paths.attach mark seg hm
        (q.grid.cut (i.val+1) - D.time k) a.topStamp ?_
      intro f
      exact Prod.ext (same f) (ends f).2

end PeriodicEuler
end
end
