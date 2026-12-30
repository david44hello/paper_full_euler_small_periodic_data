-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolFollow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Cycle.Driver.End
open InitialBoundary (orient)
open Backward (Cut Inside)
open AssignedStrips (lo hi)
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (small : m.J * b < 1 / 2)

private theorem wall_passed_shift (x : Cut) (y : ℝ) (k : ℤ) :
    (AssignedStrips.shift x (-k)).passed y ↔ x.passed (y + k) := by
  change (y < x.x + (↑(-k) : ℝ) ∨ y = x.x + (↑(-k) : ℝ) ∧ x.right) ↔
    (y + k < x.x ∨ y + k = x.x ∧ x.right)
  rw [Int.cast_neg, ← sub_eq_add_neg, lt_sub_iff_add_lt, eq_sub_iff_add_eq]

private theorem wall_back_zero (a : Backward.Slab) (g : Backward.Front)
    (hg : g ∈ a.fs) (hw : g.W) (hu : g.x ∈ Ico (0 : ℝ) 1) (x : Cut) :
    (AssignedStrips.shift (a.back ⟨Int.fract x.x, x.right⟩ 0) ⌊x.x⌋).passed
      (g.pos 0) ↔ x.passed g.x := by
  let r : Cut := ⟨Int.fract x.x, x.right⟩
  have hx : (AssignedStrips.shift (a.back r 0) ⌊x.x⌋).x = x.x := by
    change Backward.trace a.c a.fs r 0 + (⌊x.x⌋ : ℝ) = x.x
    rw [a.diagram.terminal]
    change Int.fract x.x + (⌊x.x⌋ : ℝ) = x.x
    rw [Int.fract, sub_add_cancel]
  have hzero : g.pos 0 = g.x := by simp [Backward.Front.pos]
  have tie (e : g.x = x.x) : (a.back r 0).right ↔ x.right := by
    have hfloor : ⌊x.x⌋ = 0 := by
      rw [← e, Int.floor_eq_iff]
      simpa using hu
    have hr : r.x = x.x := by simp [r, Int.fract, hfloor]
    change (∃ f ∈ a.fs, f.W ∧ f.pos 0 = Backward.trace a.c a.fs r 0 ∧
      r.passed f.x) ↔ x.right
    rw [a.diagram.terminal]
    constructor
    · rintro ⟨f, _, _, he, hp⟩
      have he' : f.x = r.x := by simpa [Backward.Front.pos] using he
      rcases hp with lt | ⟨_, hright⟩
      · exact (lt.ne he').elim
      · exact hright
    · intro hright
      have he : g.x = r.x := e.trans hr.symm
      exact ⟨g, hg, hw, hzero.trans he, Or.inr ⟨he, hright⟩⟩
  change (AssignedStrips.shift (a.back r 0) ⌊x.x⌋).passed (g.pos 0) ↔ x.passed g.x
  unfold Backward.Cut.passed
  rw [hzero, hx]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨e, hright⟩
    exact ⟨e, (tie e).mp hright⟩
  · rintro ⟨e, hright⟩
    exact ⟨e, (tie e).mpr hright⟩

private theorem wall_foot_unique {D : AssignedStrips.Run}
    (f : AssignedStrips.Segment D) (h : AssignedStrips.Joins D)
    (ha : AssignedStrips.Arrival D f.foot) :
    ∀ g ∈ f.chart.slab.fs, g.W →
      g.pos f.chart.slab.T = f.f.pos f.chart.slab.T → g = f.f := by
  exact fun g hg hw eq => h f ha g ⟨hg,hw,eq⟩

private theorem wall_unshifted {D : AssignedStrips.Run} (f : AssignedStrips.Segment D)
    (h : AssignedStrips.Joins D) (x : Cut) {t : ℝ}
    (ht : t ∈ Icc 0 f.chart.slab.T)
    (arrival : t = f.chart.slab.T → AssignedStrips.Arrival D f.foot) :
    (f.chart.move t x).passed (f.f.pos t) ↔ x.passed f.f.x := by
  have hf := f.mem
  have hw := f.wave
  have hu := f.unit
  rcases ht.1.eq_or_lt with he | hpos
  · subst t
    exact wall_back_zero f.chart.slab f.f hf hw hu x
  have unique : ∀ g ∈ f.chart.slab.fs, g.W → g.pos t = f.f.pos t → g = f.f := by
    rcases ht.2.eq_or_lt with he | hlt
    · have ha := arrival he
      rw [he]
      exact wall_foot_unique f h ha
    · intro g hg _ eq
      exact f.chart.slab.diagram.unique hg hf ⟨hpos, hlt⟩ eq
  exact f.chart.move_side hf hw hu ht unique x

/-- A transported side on any copy of the physical segment, including
the lower knot if an incoming segment is present there. -/
theorem AssignedStrips.Segment.copy_side {D : AssignedStrips.Run} (f : AssignedStrips.Segment D)
    (h : AssignedStrips.Joins D) (x : Cut) (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc 0 f.chart.slab.T) (arrival : t = f.chart.slab.T → AssignedStrips.Arrival D f.foot) :
    (f.chart.move t x).passed (f.f.pos t + k) ↔ x.passed (f.f.x + k) := by
  rw [← wall_passed_shift (f.chart.move t x) (f.f.pos t) k,
    ← wall_passed_shift x f.f.x k, ← f.chart.move_shift]
  exact wall_unshifted f h (AssignedStrips.shift x (-k)) ht arrival

end PeriodicEuler
end
end
