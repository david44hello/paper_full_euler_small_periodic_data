-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabBounds
public import PeriodicEuler.SlabRefine
public import PeriodicEuler.ShortGeometry

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Width Localize
set_option autoImplicit false
namespace UnitRuns.Full

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k e : ℝ} {n : ℕ} {w : Bool} {x y : ℝ} {E : Set ℝ}

/-- A single drawing and an ordinary terminal time. All spatial lifts
and the entropy charts will use the same cuts for the two families. -/
structure EndPoint (h : Full s U t b k) (n : ℕ) (e : ℝ) where
  ordinary : (h.driver n).endState.OrdinaryTime (e-t)
  division : (h.driver n).endState.Division 0 (e-t)

variable {h : Full s U t b k}

theorem endpoints (h : Full s U t b k) :
    ∀ᵐ e : ℝ, e ∈ Icc t (t+1) → ∀ n, Nonempty (EndPoint h n e) := by
  filter_upwards [h.ordinary] with e he
  intro ht n
  have good := he ht n
  exact ⟨⟨good,h.division n (Ioo_subset_Ioc_self good.1)⟩⟩

namespace EndPoint
variable (q : EndPoint h n e)

abbrev period (h : Full s U t b k) (n : ℕ) (e : ℝ) (w : Bool) := h.slabPeriod n e w

def curve (w : Bool) := PeriodicLift.curve (q.division.slabs w) 0 e

include q in
theorem last (w : Bool) :
    (period h n e w).diagram.time (period h n e w).n < e-t :=
  sub_pos.mp (h.slabPeriod_inside n e w q.ordinary).1

theorem duration (w : Bool) : Backward.elapsed (q.division.slabs w) = e-t := by
  rw [q.division.elapsed_slabs,sub_zero]

theorem lift (w : Bool) (u : ℝ) : FiniteStrips.Lift (q.curve w u) :=
  PeriodicLift.lift (q.division.lifted w) _ _ _

theorem terminal (w : Bool) (x : ℝ) : q.curve w e x = x :=
  PeriodicLift.terminal _ _ _ _

/-- The clock is also cut at mixed events, which are invisible in
the physical stage number. An arbitrary further finite set may be
prescribed, for example the crossings of the two boundary curves. -/
structure Partition (q : EndPoint h n e) (w : Bool) (x y : ℝ) (E : Set ℝ) where
  grid : Grid t e
  clock : LiveTransit.Clock (period h n e w).diagram (period h n e w).n grid
  clear : ∀ i < grid.size, ∀ z ∈ grid.cell i, z ∉ (h.slabPath n).events ∧ z ∉ E
  affine : ∀ i < grid.size, grid.cut i < grid.cut (i+1) →
    (∃ c v : ℝ, EqOn (fun z => q.curve w z x) (fun z => c + v*z)
      (Icc (grid.cut i) (grid.cut (i+1)))) ∧
    (∃ c v : ℝ, EqOn (fun z => q.curve w z y) (fun z => c + v*z)
      (Icc (grid.cut i) (grid.cut (i+1))))

theorem partition (w : Bool) (x y : ℝ) (fin : E.Finite) : Nonempty (q.Partition w x y E) := by
  obtain ⟨⟨lt,short⟩,_⟩ := h.slabPath_ordinary n q.ordinary
  obtain ⟨g,⟨clock⟩,clear,affine⟩ :=
    PeriodicLift.refine_avoiding (h.slabPeriod n e w).control.layout lt short.le
      (q.last w) _ (q.duration w) 0 x y (((h.slabPath n).events.finite_toSet).union fin)
  exact ⟨⟨g,clock,fun i hi z hz => not_or.mp (clear i hi z hz),affine⟩⟩

namespace Partition
variable {q} (a : q.Partition w x y E) {i : ℕ} {u : ℝ}

theorem edit (hi : i < (period h n e w).n) :
    ∃ j, j+1 < a.grid.size ∧ a.clock.stage j = i ∧ a.clock.stage (j+1) = i+1 ∧
      a.grid.cut (j+1) = t + (h.scene n).time (i+1) := by
  have eq := a.clock.edit_cut (period h n e w).control.layout (q.last w) hi
  rw [show (period h n e w).diagram.time = _ from h.slabPeriod_time n e w] at eq
  exact eq

theorem ordinary (hi : i < a.grid.size) (hu : u ∈ a.grid.cell i) :
    (h.driver n).endState.OrdinaryTime (u-t) := by
  have lo := a.grid.first.ge.trans (a.grid.mono (Nat.zero_le i))
  have up := (a.grid.mono hi).trans a.grid.last.le
  refine ⟨⟨sub_pos.mpr (lo.trans_lt hu.1),
    (sub_lt_sub_right (hu.2.trans_le up) t).trans q.ordinary.1.2⟩,?_⟩
  have clear := (a.clear i hi u hu).1
  rw [h.slabPath_events] at clear
  exact fun bad => clear (Finset.mem_image.mpr ⟨_,bad,add_sub_cancel _ _⟩)

/-- The positive time cells lie wholly inside the actual stage. -/
theorem stage (hi : i < a.grid.size) (hu : u ∈ a.grid.cell i) :
    a.clock.stage i = ((h.run n).stage u).val := by
  have first := a.clock.start i hi
  have finish := a.clock.finish i hi
  have agree : (period h n e w).diagram.time = (h.scene n).time := h.slabPeriod_time n e w
  have pre : (period h n e w).n ≤ (h.run n).last := Nat.le_of_lt_succ ((h.run n).stage e).isLt
  have valid := a.clock.valid i hi
  have orig := (h.slabProjection n).time u
  rw [agree] at first
  apply le_antisymm
  · cases H : a.clock.stage i with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [H] at first valid
      exact (orig _ (valid.trans pre)).mpr (first.trans hu.1.le)
  rcases valid.eq_or_lt with eq | lt
  · rw [eq]
    have sub : u < e := hu.2.trans_le ((a.grid.mono hi).trans a.grid.last.le)
    by_contra! larger
    have here := (orig _ (larger.trans_le (Nat.le_of_lt_succ ((h.run n).stage u).isLt))).mp larger
    exact lt_irrefl (period h n e w).n (((h.slabProjection n).time e _
      (larger.trans_le (Nat.le_of_lt_succ ((h.run n).stage u).isLt))).mpr (here.trans sub.le))
  rw [PassageCap.span,ite_eq_right lt.ne,PrefixLink.CrossingGeometry.Diagram.dt,agree] at finish
  exact le_of_not_gt fun gt =>
    (hu.2.trans_le finish).not_ge (by linarith only [(orig _ (lt.trans_le pre)).mp gt])

end Partition
end EndPoint
end UnitRuns.Full

end PeriodicEuler
end
end
