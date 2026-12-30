-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandInside
public import PeriodicEuler.StrandRide
public import PeriodicEuler.StrandLast

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Localize Crossings PrefixLink.CrossingGeometry
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} {L : LineSolver G base}
    (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b) {k : ℕ}

/-- Two rides on the same path agree at the shared cut. An edit at that
point would be counted on just one side, contradicting the common stage. -/
private theorem ride_next {i h : Fin q.grid.size} (next : h.val = i.val + 1)
    {t₀ : ℝ} {f : Track} {x y : AssignedStrips.Segment (q.charts w)}
    (left : q.MiddleRide w i t₀ f x) (right : q.MiddleRide w h t₀ f y)
    (ci : (q.strandBook s w hb).Cut k (fun X => i.rev.val < X.level))
    (ch : (q.strandBook s w hb).Cut k (fun X => h.rev.val < X.level)) :
    StrandNext (q.strandBook s w hb).hit x y := by
  have ix := (q.mem_middleSegments w i).mp left.1
  have iy := (q.mem_middleSegments w h).mp right.1
  have lev : i.rev.val = h.rev.val + 1 := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  constructor
  · refine AssignedStrips.Point.ext (ix.trans (lev.trans (congrArg Nat.succ iy.symm))) ?_
    have top := left.2.2 _ (right_mem_Icc.mpr (q.cell i).time.le)
    have foot := right.2.2 _ (left_mem_Icc.mpr (q.cell h).time.le)
    rw [sub_self, Backward.Front.pos, mul_zero, sub_zero, Int.fract_eq_self.mpr x.unit,
      ← next] at top
    change x.f.x = Int.fract (y.f.pos y.chart.slab.T)
    rw [q.segment_chart w y, (q.cellIndex_eq_iff w y h).mpr iy, chart_slab, (q.lifts h w).length]
    exact top.symm.trans foot
  rintro ⟨e, hit⟩
  have agree := (ci.2.2.2 e).trans (ch.2.2.2 e).symm
  rw [hit] at agree
  change i.rev.val < x.i.val ↔ h.rev.val < x.i.val at agree
  omega

/-- Propagate a name along the consecutive cells of a block. -/
private theorem block_name {N : ℕ} {l r : Fin N} (lr : l ≤ r)
    (name : ∀ i ∈ Icc l r, ℕ)
    (step : ∀ i hi h hh, h.val = i.val + 1 → name i hi = name h hh) :
    ∀ i hi, name i hi = name l ⟨le_rfl, lr⟩ := by
  have go (n : ℕ) (lo : l.val ≤ n) (up : n ≤ r.val) :
      name ⟨n, up.trans_lt r.isLt⟩ ⟨lo, up⟩ = name l ⟨le_rfl, lr⟩ := by
    induction n, lo using Nat.le_induction with
    | base => rfl
    | succ n lo ih =>
      have le := Nat.le_of_succ_le up
      exact (step ⟨n, le.trans_lt r.isLt⟩ ⟨lo, le⟩ _ ⟨Nat.le_succ_of_le lo, up⟩ rfl).symm.trans
        (ih le)
  exact fun i hi => go i.val hi.1 hi.2

include hb in
private theorem stage_continuous (C : ℝ)
    (travel : PassageCap.Travel (z.slabDiagram s b w C) ((z.physicalRun s).stage (s+b)).val C)
    (hk : k ≤ ((z.physicalRun s).stage (s+b)).val)
    (pos : z.drawing.time k <
      (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1))) :
    let D := z.slabDiagram s b w C
    let n := ((z.physicalRun s).stage (s+b)).val
    ∀ f ∈ D.paths k .fast, ContinuousOn (fun t => f.x (t - D.time k))
      (Icc (z.drawing.time k) (if k = n then b else z.drawing.time (k+1))) := by
  intro D n
  have clock (i : ℕ) : D.time i = z.drawing.time i := by cases w <;> rfl
  have upper : (if k = n then b else z.drawing.time (k+1)) - D.time k ≤
      PassageCap.span D n k := by
    rw [PassageCap.span, Diagram.dt, clock, clock]
    split
    · exact sub_le_sub_right hb.1.2.le _
    exact le_rfl
  have duration := (sub_pos.mpr ((clock k).trans_lt pos)).trans_le upper
  obtain ⟨_, _, fast, _⟩ := travel.speed k hk duration
  intro f hf
  refine (fast f hf).continuous.comp (continuousOn_id.sub continuousOn_const) ?_
  intro t ht
  exact ⟨sub_nonneg.mpr ((clock k).le.trans ht.1), (sub_le_sub_right ht.2 _).trans upper⟩

/-- Each fast path of a positive physical stage carries one live name
throughout its block, with multiplicity read in the first cell. -/
theorem strand_across (C : ℝ)
    (travel : PassageCap.Travel (z.slabDiagram s b w C) ((z.physicalRun s).stage (s+b)).val C)
    (fans : LineModels L) (hk : k ≤ ((z.physicalRun s).stage (s+b)).val)
    (pos : z.drawing.time k <
      (if k = ((z.physicalRun s).stage (s+b)).val then b else z.drawing.time (k+1))) :
    let D := z.slabDiagram s b w C
    let a := q.strandBook s w hb
    ∃ label : {f // f ∈ D.paths k .fast} → ℕ,
      ((D.paths k .fast).attach.map label : Multiset ℕ) = (a.live k).val ∧
      ∀ f, ∀ i : Fin q.grid.size,
        (∃ v ∈ q.grid.cell i, ((z.physicalRun s).stage (s+v)).val = k) →
        ∃ seg, q.MiddleRide w i (D.time k) f.val seg ∧ a.name seg = label f := by
  intro D a
  obtain ⟨l, r, lr, start, finish, block⟩ := q.stage_block s hb hk pos
  have cont := stage_continuous s w hb C travel hk pos
  have cells (i : Fin q.grid.size) (hi : i ∈ Icc l r) :
      ∃ assign : {f // f ∈ D.paths k .fast} → AssignedStrips.Segment (q.charts w),
        (∀ f, q.MiddleRide w i (D.time k) f.val (assign f)) ∧
        ((D.paths k .fast).attach.map assign : Multiset _) = q.middleSegments w i := by
    obtain ⟨v, hv⟩ := exists_between (q.cell i).time
    have rides := q.middle_rides w i s C fans (v := v) hv
    dsimp only at rides
    rw [block i hi v hv] at rides
    apply rides
    intro f hf
    refine (cont f hf).mono (Icc_subset_Icc ?_ ?_)
    · exact start.ge.trans (q.grid.mono hi.1)
    exact (q.grid.mono (Nat.succ_le_succ hi.2)).trans finish.le
  choose assign ride cover using cells
  have cut (i : Fin q.grid.size) (hi : i ∈ Icc l r) :
      a.Cut k (fun X => i.rev.val < X.level) := by
    obtain ⟨v, hv⟩ := exists_between (q.cell i).time
    rw [← block i hi v hv]
    exact q.middle_cut s w hb i hv
  have hl : l ∈ Icc l r := ⟨le_rfl, lr⟩
  refine ⟨a.name ∘ assign l hl, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_between (q.cell l).time
    have live := q.middle_live s w hb l (v := v) hv
    rw [block l hl v hv] at live
    rw [← List.map_map, ← Multiset.map_coe, cover l hl]
    exact live.symm
  rintro f i ⟨v, hv, stage⟩
  have inside := (q.middle_stage_iff s i hv hk).mp stage
  rw [← start, ← finish] at inside
  have hi : i ∈ Icc l r :=
    ⟨le_of_not_gt fun h => inside.1.not_ge (hv.2.le.trans (q.grid.mono (Fin.lt_def.mp h))),
     le_of_not_gt fun h => inside.2.not_ge ((q.grid.mono (Fin.lt_def.mp h)).trans hv.1.le)⟩
  refine ⟨assign i hi f, ride i hi f, block_name lr (fun j hj => a.name (assign j hj f)) ?_ i hi⟩
  intro x hx y hy next
  exact a.name_iff.mpr (Or.inl (.single
    (q.ride_next s w hb next (ride x hx f) (ride y hy f) (cut x hx) (cut y hy))))

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
