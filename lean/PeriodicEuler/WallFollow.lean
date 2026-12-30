-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallGeometry
public import PeriodicEuler.WallSide

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open InitialBoundary (orient)
open Backward (Cut Inside)
open AssignedStrips (lo hi)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ}

namespace PoolFrame
variable (a : PoolFrame z b) (w : Bool) {E : Compete.End}
local notation "D" => a.q.charts w
local notation "M" => a.mesh w

/-- One cell transports the same integer lift at both boundaries.
The moving right side is replaced by a stationary wall after the first hit. -/
theorem inside_step (valid : a.Valid w E) (f : AssignedStrips.Segment D)
    (top : a.q.date f.top.level ≤ E.b) {t : ℝ}
    (ht : t ∈ Ico (a.q.date f.foot.level) (a.q.date f.top.level))
    (arr : t = a.q.date f.foot.level → AssignedStrips.Arrival D f.foot)
    (away : t = a.q.date f.foot.level → E.a ≤ t → Cell.site w f.foot.x ≠ E.site)
    (k : ℤ) :
    Backward.Inside (E.left M w t) (E.right M w t)
        (f.f.pos (a.q.date f.top.level-t)+k) ↔
      Backward.Inside (E.left M w (a.q.date f.top.level)) (E.right M w (a.q.date f.top.level))
        (f.f.x + k) := by
  have bound : a.q.date f.top.level-t ∈ Icc 0 f.chart.slab.T := by
    rw [← a.duration w f]
    exact ⟨sub_nonneg.mpr ht.2.le,sub_le_sub_left ht.1 _⟩
  have lift := fun x => f.copy_side (a.q.joins w) x k bound fun eq =>
    arr (sub_right_inj.mp (eq.trans (a.duration w f).symm))
  refine and_congr (not_congr ?_) ?_
  · rw [Compete.End.left,a.step w f valid.good.last top ht,lift]
    rfl
  rcases a.phases w f valid.good.first with early|late
  · rw [Compete.End.right,ite_eq_left (ht.2.le.trans early),
      a.step w f valid.good.first early ht,lift,Compete.End.right,ite_eq_left early]
  exact a.on_wall w valid f late top k ht (fun eq => away eq (late.trans ht.1))

theorem foot (valid : a.Valid w E) (f : AssignedStrips.Segment D)
    (top : a.q.date f.top.level ≤ E.b) (arr : AssignedStrips.Arrival D f.foot)
    (away : E.a ≤ a.q.date f.foot.level → Cell.site w f.foot.x ≠ E.site) :
    a.covers w E f ↔ E.Mem M w (a.q.date f.foot.level) (Cell.site w f.foot.x) := by
  have site : Cell.site w f.foot.x = Cell.site w f.start := by
    change Cell.site w (Int.fract f.start) = _
    rw [← Cell.site_site w f.start,Cell.site_site,Int.fract_eq_self.mpr]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  rw [covers,a.mem_site,site,a.mem_site]
  refine exists_congr fun k => ?_
  have h := a.inside_step w valid f top (left_mem_Ico.mpr (a.q.occ_segment_lt w f))
    (fun _ => arr) (fun _ => away) k
  rw [a.duration] at h
  exact h.symm

theorem along (valid : a.Valid w E) {f g : AssignedStrips.Segment D}
    (path : StrandPath (a.book w).hit f g) (top : a.q.date g.top.level ≤ E.b) :
    a.covers w E f ↔ a.covers w E g := by
  induction path with
  | refl => rfl
  | @tail x y _ step ih =>
    have hx : a.q.date x.top.level ≤ E.b := by
      rw [step.1]
      exact (a.q.occ_segment_lt w y).le.trans top
    have away : E.a ≤ a.q.date y.foot.level → Cell.site w y.foot.x ≠ E.site := by
      rw [← step.1]
      exact fun h => a.joint w valid x y step h top
    rw [ih hx,a.foot w valid y top ⟨x,step.1⟩ away,← step.1]
    rfl

/-- The upper knot of the first segment is common to every strip which
can charge its birth. This also applies to the launch fan. -/
theorem keep_iff (valid : a.Valid w E) (f : AssignedStrips.Segment D)
    (lt : a.q.date f.foot.level < E.b) :
    a.q.date f.top.level ≤ E.b ∧ (a.keep w E ((a.book w).name f) ↔ a.covers w E f) := by
  have top := (a.phases w f valid.good.last).resolve_right lt.not_ge
  refine ⟨top, ?_⟩
  obtain ⟨_,eq,_⟩ := a.node w E.b valid.good.last
  have retained := a.q.occ_retained w (f := f) (lt.trans_eq eq.symm)
  obtain ⟨g,same,_,time⟩ := a.q.occ_clipped_top a.s w a.hb f retained
  rw [eq] at time
  have hg : a.q.date g.top.level ≤ E.b := time.ge.trans (min_le_left _ _)
  have he : a.covers w E g ↔ a.covers w E f :=
    ((a.book w).name_iff.mp same).elim (fun path => a.along w valid path top)
      (fun path => (a.along w valid path hg).symm)
  rw [← he,keep,clip,position,book,time,← same,a.q.occPosition_top]
  rfl

theorem open_cell (valid : a.Valid w E) (f : AssignedStrips.Segment D)
    {t : ℝ} (ht : t ∈ Ioo (a.q.date f.foot.level) (a.q.date f.top.level))
    (lt : t < E.b) :
    a.keep w E ((a.book w).name f) ↔
      ∃ k : ℤ, Backward.Inside (E.left M w t) (E.right M w t)
        (f.f.pos (a.q.date f.top.level-t) + k) := by
  obtain ⟨top,iff⟩ := a.keep_iff w valid f (ht.1.trans lt)
  rw [iff,covers,a.mem_site]
  exact exists_congr fun k => (a.inside_step w valid f top (Ioo_subset_Ico_self ht)
    (fun eq => (ht.1.ne' eq).elim) (fun eq => (ht.1.ne' eq).elim) k).symm

end PoolFrame
end Cycle.Driver.End

end PeriodicEuler
end
end
