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

open AssignedStrips AssignedStrips.Chart in
/-- At the bottom of a newborn segment only the closed inequality survives. -/
theorem AssignedStrips.Segment.copy_closed {D : AssignedStrips.Run} (f : AssignedStrips.Segment D)
    (x : Cut) (k : ℤ) :
    (¬ x.passed (f.f.x + k) → (f.chart.move f.chart.slab.T x).x ≤ f.start + k) ∧
    (x.passed (f.f.x + k) → f.start + k ≤ (f.chart.move f.chart.slab.T x).x) := by
  have hm := f.mem
  have hw := f.wave
  have hu := f.unit
  have ht : f.chart.slab.T ∈ Icc (0 : ℝ) f.chart.slab.T :=
    ⟨f.chart.slab.duration.le, le_rfl⟩
  have mono : ∀ {a c : Cut}, a.Before c →
      (f.chart.move f.chart.slab.T a).Before (f.chart.move f.chart.slab.T c) := by
    intro a c hac
    exact f.chart.move_order ht hac
  have moved (a : Cut) (ha : a.x ∈ Ico (0 : ℝ) 1) :
      (f.chart.move f.chart.slab.T (AssignedStrips.shift a k)).x =
        (f.chart.slab.back a f.chart.slab.T).x + k := by
    rw [move_shift, f.chart.move_unit _ ha]
    rfl
  constructor
  · intro hn
    have hbefore : x.Before (AssignedStrips.shift (lo f.f.x) k) := by
      refine ⟨Cut.le_of_not_passed hn, ?_⟩
      intro he hr
      exact (hn (Or.inr ⟨he.symm, hr⟩)).elim
    have hle := (mono hbefore).1
    rw [moved (lo f.f.x) hu] at hle
    have hfront : (f.chart.slab.back (lo f.f.x) f.chart.slab.T).x ≤ f.start :=
      (f.chart.slab.diagram.noncrossing hm hw (lo f.f.x) ht).1.2
        (by simp [lo, Cut.passed])
    exact hle.trans (add_le_add hfront (le_refl (k : ℝ)))
  · intro hp
    have hbefore : (AssignedStrips.shift (hi f.f.x) k).Before x := by
      refine ⟨Cut.le_of_passed hp, ?_⟩
      intro he _
      rcases hp with hlt | ⟨_, hr⟩
      · exact (hlt.ne he).elim
      · exact hr
    have hle := (mono hbefore).1
    rw [moved (hi f.f.x) hu] at hle
    have hfront : f.start ≤ (f.chart.slab.back (hi f.f.x) f.chart.slab.T).x :=
      (f.chart.slab.diagram.noncrossing hm hw (hi f.f.x) ht).1.1
        (by simp [hi, Cut.passed])
    exact (add_le_add hfront (le_refl (k : ℝ))).trans hle

end PeriodicEuler
end
end
