-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolFrame
public import PeriodicEuler.WallOpen
public import PeriodicEuler.WallJoint
public import PeriodicEuler.WallClosed
public import PeriodicEuler.WallCross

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

theorem clear (valid : a.Valid w E) : a.Clear w E := by
  intro f seen top t ht
  obtain ⟨i,time,site,hk⟩ := valid.hit (seen.trans_lt ((a.q.occ_segment_lt w f).trans_le top))
  have away := a.q.occ_wall_open a.s a.hb w i hk f ht (time.le.trans (seen.trans ht.1.le))
  rwa [a.q.occPosition_name a.s w a.hb f (Ioo_subset_Ioc_self ht),site] at away

theorem joint (valid : a.Valid w E) (f g : AssignedStrips.Segment D)
    (step : StrandNext (a.book w).hit f g) (seen : E.a ≤ a.q.date f.top.level)
    (top : a.q.date g.top.level ≤ E.b) : Cell.site w f.top.x ≠ E.site := by
  have lt : a.q.date f.top.level < a.q.date g.top.level := by
    rw [step.1]; exact a.q.occ_segment_lt w g
  obtain ⟨i,time,site,hk⟩ := valid.hit (seen.trans_lt (lt.trans_le top))
  have more := lt.trans_le (a.q.occTop_bounds a.s w a.hb g).1
  have same : (a.q.strandBook a.s w a.hb).name f = (a.q.strandBook a.s w a.hb).name g :=
    (a.book w).name_iff.mpr (.inl (.single step))
  rw [← same] at more
  rw [← site]
  exact a.q.occ_wall_joint a.s a.hb w i hk f (time.le.trans seen) more

theorem on_wall (valid : a.Valid w E) (f : AssignedStrips.Segment D)
    (seen : E.a ≤ a.q.date f.foot.level) (top : a.q.date f.top.level ≤ E.b)
    (k : ℤ) {t : ℝ} (ht : t ∈ Ico (a.q.date f.foot.level) (a.q.date f.top.level))
    (away : t = a.q.date f.foot.level → Cell.site w f.foot.x ≠ E.site) :
    (E.right M w t).passed (f.f.pos (a.q.date f.top.level - t) + k) ↔
      (E.right M w (a.q.date f.top.level)).passed (f.f.x + k) := by
  have lt := a.q.occ_segment_lt w f
  have hc : E.a < a.q.date f.top.level := seen.trans_lt lt
  have right : E.right M w t = if a.q.date f.top.level - t = f.chart.slab.T ∧
      E.a = a.q.date f.foot.level then lo (E.center w) else hi (E.center w) := by
    simp only [← a.duration w f,sub_right_inj]
    rcases (seen.trans ht.1).eq_or_lt with eq|early
    · have et := ht.1.antisymm (eq.ge.trans seen)
      have ea := seen.antisymm (ht.1.trans eq.ge)
      rw [ite_eq_left (And.intro et.symm ea),Compete.End.right,ite_eq_left eq.ge,
        ← eq,Compete.Mesh.back,sub_self,PeriodicLift.split_terminal]
      simp only [Compete.End.rightTip,lo,(hc.trans_le top).ne]
    rw [ite_eq_right (show ¬(t = a.q.date f.foot.level ∧ E.a = a.q.date f.foot.level)
      from fun h => early.ne (h.2.trans h.1.symm)),Compete.End.right,ite_eq_right early.not_ge]
  rw [right,Compete.End.right,ite_eq_right hc.not_ge]
  refine Compete.End.wall_side (E.center w) k _ _ (a.q.occ_segment_speed w f).1
    f.chart.slab.duration ?_ ⟨sub_pos.mpr ht.2,?_⟩ ?_
  · intro u hu eq
    have time : a.q.date f.top.level - u ∈ Ioo (a.q.date f.foot.level) (a.q.date f.top.level) :=
      ⟨lt_sub_comm.mp (hu.2.trans_eq (a.duration w f).symm),sub_lt_self _ hu.1⟩
    have miss := a.clear w valid f seen top _ time
    rw [sub_sub_cancel] at miss
    exact miss (a.eq_center w valid _ k eq)
  · rw [← a.duration w f]
    exact sub_le_sub_left ht.1 _
  intro eq hit
  rw [← a.duration w f,sub_right_inj] at eq
  have center := a.eq_center w valid f.start k hit
  apply away eq
  change Cell.site w (Int.fract f.start) = E.site
  rw [← center,← Cell.site_site w f.start,Cell.site_site,Int.fract_eq_self.mpr]
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

/-- At a birth both inequalities survive with the same integer translate.
On the stationary part the upper estimate uses the positive sound speed. -/
theorem closed (valid : a.Valid w E) (f : AssignedStrips.Segment D)
    (top : a.q.date f.top.level ≤ E.b) (keep : a.covers w E f) :
    ∃ k : ℤ, f.foot.x + k ∈ Icc (E.left M w (a.q.date f.foot.level)).x
      (E.right M w (a.q.date f.foot.level)).x := by
  obtain ⟨k,hk⟩ := (a.mem_site w _ _ _).mp keep
  have lt := a.q.occ_segment_lt w f
  have ht := left_mem_Ico.mpr lt
  refine ⟨⌊f.start⌋ + k, ?_⟩
  rw [Int.cast_add,← add_assoc,show f.foot.x + (⌊f.start⌋:ℝ) = f.start from f.foot_pos]
  constructor
  · rw [Compete.End.left,a.step w f valid.good.last top ht,a.duration]
    exact (f.copy_closed _ k).1 hk.1
  rcases a.phases w f valid.good.first with early|late
  · rw [Compete.End.right,ite_eq_left (lt.le.trans early),
      a.step w f valid.good.first early ht,a.duration]
    rw [Compete.End.right,ite_eq_left early] at hk
    exact (f.copy_closed _ k).2 hk.2
  rw [E.right_at_wall M w late]
  have le := (Cut.le_of_passed hk.2).trans (valid.good.cone w _).2
  change f.f.x + k ≤ E.center w at le
  unfold AssignedStrips.Segment.start Backward.Front.pos
  linarith only [le,mul_pos (a.q.occ_segment_speed w f).1 f.chart.slab.duration]

end PoolFrame
end Cycle.Driver.End

end PeriodicEuler
end
end
