-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutPair
public import PeriodicEuler.SlotSplit

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open Width Localize
open Backward (Cut)
set_option autoImplicit false
namespace UnitRuns.Full.CutPair

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k e : ℝ} {n : ℕ} {w : Bool} {x y : Cut} {E : Set ℝ}
    {h : Full s U t b k} (p : h.CutPair n e)

theorem finish_le : p.finish ≤ e :=
  le_sub_iff_add_le'.mp (p.division.point_date_mem p.level).2

theorem early : p.finish ∈ Ioo t (t+1) := by
  have pos : 0 < p.division.date p.level := by
    simpa only [Cycle.Driver.End.Division.date, Nat.sub_self, p.division.grid.first] using
      p.division.date_strictAntiOn p.inside.le (le_refl p.division.grid.size) p.inside
  exact ⟨lt_add_of_pos_right t pos, p.finish_le.trans_lt (h.slabPath_ordinary n p.ordinary).1.2⟩

/-- At a simultaneous group the incoming clock stops before the entire group. -/
private theorem before_count (i : ℕ) (hi : i < (h.run n).last) :
    i < p.count ↔ t + (h.scene n).time (i+1) < p.finish := by
  rw [finish, add_lt_add_iff_left]
  have lay := (h.slabControl n).layout
  unfold count
  constructor
  · intro lt
    by_contra ge
    apply lt.not_ge
    refine (Finset.card_le_card ?_).trans_eq (Finset.card_range i)
    intro j hj
    obtain ⟨hj, earlier⟩ := Finset.mem_filter.mp hj
    have bound := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (lt_of_not_ge fun le =>
      ge ((lay.time_le (Nat.succ_le_succ le) bound).trans_lt earlier))
  intro lt
  refine Nat.lt_of_succ_le ((Finset.card_range (i+1)).symm.le.trans (Finset.card_le_card ?_))
  intro j hj
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (le.trans_lt hi),
    (lay.time_le (Nat.succ_le_succ le) hi).trans_lt lt⟩

theorem last (w : Bool) :
    (p.period w).diagram.time (p.period w).n < p.finish-t := by
  rw [p.period_time, lt_sub_iff_add_lt']
  change t + (h.scene n).time p.count < p.finish
  have bound := p.count_le
  cases eq : p.count with
  | zero => rw [(h.slabControl n).layout.zero, add_zero]; exact p.early.1
  | succ i =>
    rw [eq] at bound
    exact (p.before_count i bound).mp (eq.symm ▸ Nat.lt_succ_self i)

/-- Refine the truncated clock at mixed events, both sets of affine
breakpoints and any further prescribed times. -/
theorem partition (w : Bool) (x y : Cut) (fin : E.Finite) :
    Nonempty (p.Partition w x y E) := by
  obtain ⟨X, fx, hx⟩ := p.division.split_affine_breakpoints w p.level t x
  obtain ⟨Y, fy, hy⟩ := p.division.split_affine_breakpoints w p.level t y
  have avoid := (h.slabPath n).events.finite_toSet.union fin
  obtain ⟨g, ⟨clock⟩, clear⟩ := LiveTransit.Clock.refine (p.period w).control.layout
    p.early.1 p.early.2.le (p.last w) (avoid.union (fx.union fy))
  refine ⟨⟨g, clock, fun i hi z hz => not_or.mp (fun bad => clear i hi z hz (.inl bad)), ?_⟩⟩
  intro i hi pos
  have lo := g.first.ge.trans (g.mono (Nat.zero_le i))
  have up := (g.mono hi).trans g.last.le
  exact ⟨hx _ _ lo pos up (fun z hz bad => clear i hi z hz (.inr (.inl bad))),
    hy _ _ lo pos up (fun z hz bad => clear i hi z hz (.inr (.inr bad)))⟩

namespace Partition
variable {p} (a : p.Partition w x y E) {i : ℕ} {u : ℝ}

theorem ordinary (hi : i < a.grid.size) (hu : u ∈ a.grid.cell i) :
    (h.driver n).endState.OrdinaryTime (u-t) := by
  have lo := a.grid.first.ge.trans (a.grid.mono (Nat.zero_le i))
  have up := (a.grid.mono hi).trans a.grid.last.le
  refine ⟨⟨sub_pos.mpr (lo.trans_lt hu.1),
    sub_lt_iff_lt_add'.mpr ((hu.2.trans_le up).trans p.early.2)⟩, ?_⟩
  have clear := (a.clear i hi u hu).1
  rw [h.slabPath_events] at clear
  exact fun bad => clear (Finset.mem_image.mpr ⟨_, bad, add_sub_cancel _ _⟩)

/-- On the final open cell every edit already seen is strictly before
the cut, even when the cut itself is an edit. -/
theorem stage (hi : i < a.grid.size) (hu : u ∈ a.grid.cell i) :
    a.clock.stage i = ((h.run n).stage u).val := by
  have first := a.clock.start i hi
  have finish := a.clock.finish i hi
  have pre : (p.period w).n ≤ (h.run n).last := p.count_le
  have valid := a.clock.valid i hi
  have orig := (h.slabProjection n).time u
  rw [p.period_time] at first
  apply le_antisymm
  · cases H : a.clock.stage i with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [H] at first valid
      exact (orig _ (valid.trans pre)).mpr (first.trans hu.1.le)
  rcases valid.eq_or_lt with eq | lt
  · rw [eq]
    have sub : u < p.finish := hu.2.trans_le ((a.grid.mono hi).trans a.grid.last.le)
    by_contra! larger
    have bound := larger.trans_le (Nat.le_of_lt_succ ((h.run n).stage u).isLt)
    have here := (orig _ bound).mp larger
    exact lt_irrefl p.count ((p.before_count _ bound).mpr (here.trans_lt sub))
  rw [PassageCap.span, ite_eq_right lt.ne, PrefixLink.CrossingGeometry.Diagram.dt,
    p.period_time] at finish
  exact le_of_not_gt fun gt =>
    (hu.2.trans_le finish).not_ge (by linarith only [(orig _ (lt.trans_le pre)).mp gt])

/-- An interior division cut would violate ordinariness. -/
theorem forward_cell {d : ℕ} (hd : d < a.grid.size)
    (pos : a.grid.cut d < a.grid.cut (d+1)) :
    ∃ j : Fin p.division.grid.size, ∀ u ∈ a.grid.cell d, u-t ∈ p.division.grid.cell j := by
  have lo := a.grid.first.ge.trans (a.grid.mono (Nat.zero_le d))
  have hi := (a.grid.mono hd).trans a.grid.last.le
  suffices ∀ i ≤ p.division.grid.size, a.grid.cut (d+1) ≤ t + p.division.grid.cut i →
      ∃ j : Fin p.division.grid.size, ∀ u ∈ a.grid.cell d, u-t ∈ p.division.grid.cell j from
    this _ (Nat.sub_le _ _) hi
  intro i
  induction i with
  | zero =>
    intro _ up
    rw [p.division.grid.first, add_zero] at up
    exact (pos.not_ge (up.trans lo)).elim
  | succ i ih =>
    intro hsize up
    rcases le_or_gt (t + p.division.grid.cut i) (a.grid.cut d) with left | left
    · exact ⟨⟨i, hsize⟩, fun _ hu =>
        ⟨lt_sub_iff_add_lt'.mpr (left.trans_lt hu.1), sub_lt_iff_lt_add'.mpr (hu.2.trans_le up)⟩⟩
    apply ih (Nat.le_of_succ_le hsize)
    refine le_of_not_gt fun bad => ?_
    have ne : i ≠ 0 := by
      rintro rfl
      rw [p.division.grid.first, add_zero] at left
      exact left.not_ge lo
    have clear := (a.ordinary hd (u := t + p.division.grid.cut i) ⟨left, bad⟩).2
    rw [add_sub_cancel_left] at clear
    exact clear (p.division.hit i hsize ne)

theorem forward_cell_unique {d : ℕ} (hd : d < a.grid.size)
    (pos : a.grid.cut d < a.grid.cut (d+1)) :
    ∃! j : Fin p.division.grid.size, ∀ u ∈ a.grid.cell d, u-t ∈ p.division.grid.cell j := by
  obtain ⟨j, hj⟩ := a.forward_cell hd pos
  obtain ⟨u, hu⟩ := Set.nonempty_Ioo.mpr pos
  refine ⟨j, hj, ?_⟩
  intro i hi
  have left := hi u hu
  have right := hj u hu
  apply Fin.ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact right.1.not_ge (left.2.le.trans (p.division.grid.mono lt))
  · exact left.1.not_ge (right.2.le.trans (p.division.grid.mono lt))

end Partition
end UnitRuns.Full.CutPair
end PeriodicEuler
end
end
