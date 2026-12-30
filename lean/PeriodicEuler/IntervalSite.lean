-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ColumnBuild
public import PeriodicEuler.PoolOccurrence
public import PeriodicEuler.PoolSpeed

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open Backward
open AssignedStrips (lo)
set_option autoImplicit false

namespace PeriodicLift

/-- At a birth the side flags at the foot need not distinguish the fan.
Keep the same lift throughout the open slab and close both inequalities
at the foot. The terminal cuts may have either side flag. -/
theorem closed_foot {ds pre rest : List Backward.Slab} {d : Backward.Slab} {f : Backward.Front}
    {L U M : ℝ} {p q : Cut} {k : ℤ} (hm : Lifted ds (lo 0) L U M)
    (run : ds = pre ++ d :: rest) (hf : f ∈ d.fs) (hw : f.W)
    (top : Backward.Inside (split ds (elapsed pre) p) (split ds (elapsed pre) q) (f.x + k)) :
    f.pos d.T + k ∈ Icc (split ds (elapsed pre + d.T) p).x
      (split ds (elapsed pre + d.T) q).x := by
  have along (u : ℝ) (hu : u ∈ Ioo 0 d.T) (r : Cut) :
      (split ds (elapsed pre + u) r).passed (f.pos u + k) ↔
      (split ds (elapsed pre) r).passed (f.x + k) := by
    rw [← passed_shift _ _ r (f.pos u + k) (-k), ← passed_shift _ _ r (f.x + k) (-k),
      Int.cast_neg, add_neg_cancel_right, add_neg_cancel_right]
    subst ds
    exact passed_interior hm hf hw hu _
  let edge (r : Cut) (u : ℝ) :=
    (follow ds ⟨Int.fract r.x, r.right⟩ (elapsed pre + u)).x + ⌊r.x⌋
  have edge_eq (r : Cut) (u : ℝ) (hu : 0 ≤ u) :
      (split ds (elapsed pre + u) r).x = edge r u := by
    simp only [split, AssignedStrips.shift, walk_x _ _ (add_nonneg (elapsed_nonneg pre) hu),
      edge]
  have cont (r : Cut) : Continuous (edge r) :=
    (((follow_lip ds ⟨Int.fract r.x, r.right⟩).choose_spec.continuous).comp
      (continuous_const.add continuous_id)).add continuous_const
  have line : Continuous (fun u => f.pos u + k) := by unfold Backward.Front.pos; fun_prop
  have sub : Ioo 0 d.T ⊆ {u | f.pos u + k ∈ Icc (edge p u) (edge q u)} := by
    intro u hu
    change _ ∈ Icc _ _
    rw [← edge_eq p u hu.1.le, ← edge_eq q u hu.1.le]
    exact ⟨Cut.le_of_not_passed (mt (along u hu p).mp top.1),
      Cut.le_of_passed ((along u hu q).mpr top.2)⟩
  have closed := closure_minimal sub ((isClosed_le (cont p) line).inter (isClosed_le line (cont q)))
  rw [closure_Ioo d.duration.ne] at closed
  rw [edge_eq p _ d.duration.le, edge_eq q _ d.duration.le]
  exact closed (right_mem_Icc.mpr d.duration.le)

end PeriodicLift

namespace Cycle.Driver.End.Division
open PeriodicLift (split)

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (w : Bool)

/-- In the segment's unit representatives, only the winding of the foot
changes the integer copy obtained at the top. -/
theorem segment_closed_foot (f : AssignedStrips.Segment (q.charts w)) {l r : Cut} {k : ℤ}
    (top : Backward.Inside (split (q.slabs w) (b - q.date f.top.level) l)
      (split (q.slabs w) (b - q.date f.top.level) r) (f.top.x + k)) :
    f.foot.x + ((⌊f.start⌋ + k : ℤ) : ℝ) ∈
      Icc (split (q.slabs w) (b - q.date f.foot.level) l).x
        (split (q.slabs w) (b - q.date f.foot.level) r).x := by
  let i := q.cellIndex w f
  have mem : f.f ∈ (q.lifts i w).slab.fs := by
    have h : f.f ∈ f.chart.slab.fs := f.mem
    rwa [q.segment_chart w f, q.chart_slab] at h
  obtain ⟨upper, lower⟩ := q.occ_segment_dates w f
  rw [upper, ← q.elapsed_take_rev w i] at top
  have endpt := PeriodicLift.closed_foot (q.lifted w) (q.slabs_split w i) mem f.wave top
  have time : elapsed ((q.slabs w).take i.rev.val) + (q.lifts i w).slab.T =
      b - q.date f.foot.level := by
    rw [q.elapsed_take_rev, (q.lifts i w).length, lower]
    exact sub_add_sub_cancel _ _ _
  rw [time] at endpt
  rw [Int.cast_add, ← add_assoc, show f.foot.x + (⌊f.start⌋ : ℝ) = f.start from f.foot_pos,
    AssignedStrips.Segment.start, q.segment_chart w f, q.chart_slab]
  exact endpt

end Cycle.Driver.End.Division

namespace StripIncidence.Record

/-- An arrival label names the head of a nonempty incoming packet.
A birth label names the particular outgoing occurrence. -/
theorem kept_incident {D : PrefixLink.CrossingGeometry.Diagram} {n i : ℕ}
    (R : StripIncidence.Record D n) {a b : ℝ} {I : Decay.Piece}
    (hi : i < n) (cut : ((R.strip a b I).cut i).Nonempty) :
    ∃ j, R.keep I j ∧ (j ∈ R.live i \ R.live (i+1) ∨ j ∈ R.live (i+1) \ R.live i) := by
  obtain ⟨c, hc⟩ := cut
  obtain ⟨label, _, kept⟩ := (R.cut I c).mp hc
  refine ⟨_, kept, ?_⟩
  rw [Charge.Vertex.labels] at label
  split at label
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp label
    rw [vertex, dite_eq_left hi] at hj
    exact .inr hj
  · rename_i nonzero
    obtain rfl := Finset.mem_singleton.mp label
    have nonempty : (R.occ.incoming i).Nonempty := by
      by_contra empty
      exact nonzero (by simp [vertex, hi, Finset.not_nonempty_iff_eq_empty.mp empty])
    exact .inl (R.head_mem nonempty)

end StripIncidence.Record

namespace UnitRuns.Full.EndPoint
open Localize
open FiniteStrips (Short)
open Cycle.SlabMoves (mem_incoming mem_outgoing)

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {I : Decay.Piece}

/-- A kept occurrence places both endpoints of each of its segments in
the closed strip. Only its upper endpoint needs the split side test. -/
theorem kept_segment_closed (f : AssignedStrips.Segment (p.division.charts w))
    (kept : (p.register w).keep I ((p.strands w).name f)) {X : AssignedStrips.Point}
    (incident : f.top = X ∨ f.foot = X) :
    ∃ a : ℤ, X.x + a ∈ Icc (p.curve w (t + p.division.date X.level) I.1)
      (p.curve w (t + p.division.date X.level) I.2) := by
  have link := p.division.strandLink t p.ordinary w f
  rw [p.division.elapsed_take] at link
  have inside := (PeriodicLift.record_keep_at (p.division.lifted w) (p.register w)
    (a := 0) (j := (p.strands w).name f) rfl link I).mp kept
  simp only [sub_zero] at inside
  obtain ⟨a, ha⟩ := inside
  have top : Backward.Inside
      (PeriodicLift.split (p.division.slabs w) (e-t-p.division.date f.top.level) (lo I.1))
      (PeriodicLift.split (p.division.slabs w) (e-t-p.division.date f.top.level) (lo I.2))
      (f.top.x + a) := ha
  simp only [curve, PeriodicLift.curve, zero_add, sub_zero, ← sub_sub]
  rcases incident with rfl | rfl
  · exact ⟨a, Cut.le_of_not_passed top.1, Cut.le_of_passed top.2⟩
  exact ⟨_, p.division.segment_closed_foot w f top⟩

/-- The actual oriented site of a nonempty interval cut has a lift
between the two curves at the time of that edit, ties included. -/
theorem intervalSite (_short : Short I) {i : ℕ} (hi : i < (h.slabPeriod n e w).n)
    (cut : (((p.register w).strip t e I).cut i).Nonempty) :
    let v := t + (h.slabPeriod n e w).diagram.time (i+1)
    ∃ a : ℤ, Int.fract ((h.slabPeriod n e w).diagram.site i) + a ∈
      Icc (p.curve w v I.1) (p.curve w v I.2) := by
  let z := (h.driver n).endState
  let j : z.PrefixIndex t (e-t) := ⟨i, by rw [← count_eq] at hi; exact hi⟩
  let D := (h.slabPeriod n e w).diagram
  have point : D.point i = ((z.edit j).time, (p.division.point w (z.edit j)).x) := by
    unfold D
    rw [h.slabDiagram_eq]
    exact z.slabDiagram_point t (e-t) w s.scale.C j
  change ∃ a : ℤ, (D.point i).2 + a ∈ Icc (p.curve w (t + (D.point i).1) I.1)
    (p.curve w (t + (D.point i).1) I.2)
  rw [point, ← p.division.date_edit t p.ordinary w j]
  obtain ⟨r, kept, incident⟩ := (p.register w).kept_incident hi cut
  change r ∈ (p.strands w).live j \ (p.strands w).live (j.val+1) ∨
    r ∈ (p.strands w).live (j.val+1) \ (p.strands w).live j at incident
  rcases incident with incoming | outgoing
  · rw [← Finset.mem_val, ((p.strands w).change j).1] at incoming
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp incoming
    exact p.kept_segment_closed w f kept (.inl (mem_incoming.mp hf))
  rw [← Finset.mem_val, ((p.strands w).change j).2] at outgoing
  obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp outgoing
  exact p.kept_segment_closed w f kept (.inr (mem_outgoing.mp hf))

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
