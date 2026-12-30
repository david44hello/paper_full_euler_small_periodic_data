-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallFollow
public import PeriodicEuler.PoolBand
public import PeriodicEuler.TerminalSections
public import PeriodicEuler.PointBand

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
open AssignedStrips (Point terminals mem_terminals Below Covers)
open InitialBoundary (orient)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool) (P : ↥(terminals (a.q.charts w)))

theorem point_valid : a.Valid w (a.q.poolPoint w P.val) where
  good := a.q.pool_terminal_good a.start a.hb a.small w P.property
  unit := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  hit lt := (lt_irrefl (a.q.date P.val.level) lt).elim

/-- The pool and the terminal strip use the same pair of split cuts
throughout the closed time interval, including launch and the tip. -/
theorem point_width : a.width w (a.q.poolPoint w P.val) = a.q.pointWidth w P.val := by
  have level : P.val.level < a.q.grid.size := by
    obtain ⟨f, hf⟩ := (mem_terminals.mp P.property).1
    rw [← hf]
    exact a.q.segment_level w f
  have ds : (a.mesh w).ds (a.q.date P.val.level) = (a.q.slabs w).drop P.val.level :=
    a.q.pool_ds_date a.start a.hb a.small w level
  have ha : (a.q.poolPoint w P.val).a = a.q.date P.val.level := rfl
  have hb : (a.q.poolPoint w P.val).b = a.q.date P.val.level := rfl
  rw [width, Division.pointWidth, hb]
  apply congrArg sSup
  apply Set.image_congr
  intro t ht
  simp only [gap, Compete.End.right, Compete.End.left, Compete.End.rightTip,
    Compete.End.leftTip, ha, hb, ite_eq_left ht.2, Division.poolPoint_center,
    ne_eq, eq_self, not_true_eq_false, Compete.Mesh.back, ds, Division.pointGap,
    Division.pointSplit, AssignedStrips.lo, AssignedStrips.hi]

/-- Reflecting the physical copies and undoing the reduction modulo one
permutes the integer copies of the original coordinate. -/
private theorem site_copies (w : Bool) (x : ℝ) (L R : Backward.Cut) :
    (∃ k : ℤ, Backward.Inside L R (orient w (Cell.site w x + k))) ↔
      ∃ k : ℤ, Backward.Inside L R (x + k) := by
  have copy (k : ℤ) : orient w (Cell.site w x + k) =
      x + ↑(if w then k - ⌊x⌋ else ⌊-x⌋ - k) := by
    cases w <;>
      simp only [orient, Cell.site, Bool.false_eq_true, ite_false, ite_true, Int.fract,
        Int.cast_sub] <;> ring
  constructor
  · rintro ⟨k, hk⟩
    rw [copy] at hk
    exact ⟨_, hk⟩
  rintro ⟨k, hk⟩
  refine ⟨if w then k + ⌊x⌋ else ⌊-x⌋ - k, ?_⟩
  rw [copy]
  cases w <;> simpa using hk

/-- At any common knot, testing the physical site is equivalent to
translating the terminal cuts to cover the canonical lift of X. -/
theorem point_site (X : Point) (hl : P.val.level ≤ X.level) (bound : X.level ≤ a.q.grid.size) :
    (a.q.poolPoint w P.val).Mem (a.mesh w) w (a.q.date X.level) (Cell.site w X.x) ↔
      Below (a.q.charts w) X P.val := by
  rw [mesh, a.q.poolPoint_mem_date a.start a.hb a.small w P.val hl bound, site_copies]
  constructor
  · rintro ⟨k, hk⟩
    have h : Covers (a.q.charts w) (P.val, 0) (X, k) := ⟨hl, hk⟩
    exact h.below
  rintro ⟨k, hk⟩
  have h : Covers (a.q.charts w) (P.val, 0) (X, -k) := by
    simpa only [AssignedStrips.Lift.add, add_neg_cancel, zero_add] using hk.add (-k)
  exact ⟨-k, h.2⟩

theorem point_keep (f : AssignedStrips.Segment (a.q.charts w))
    (lt : a.q.date f.foot.level < a.q.date P.val.level) :
    a.keep w (a.q.poolPoint w P.val) ((a.book w).name f) ↔
      Below (a.q.charts w) f.top P.val :=
  (a.keep_iff w (a.point_valid w P) f lt).2.trans
    (a.point_site w P f.top (a.q.occ_retained w (f := f) lt) (a.q.segment_level w f).le)

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
