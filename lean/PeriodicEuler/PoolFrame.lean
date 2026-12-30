-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassagePool
public import PeriodicEuler.PoolSuffix
public import PeriodicEuler.PoolFollow
public import PeriodicEuler.PoolIntervals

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

/-- Physical observation interval shared by both orientations and all
competing ends. Its clock starts at zero. -/
structure PoolFrame (z : d.End) (b : ℝ) where
  q : z.Division 0 b
  s : ℝ
  hb : z.OrdinaryTime b
  start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R
  small : m.J * b < 1 / 2

namespace PoolFrame
variable (a : PoolFrame z b) (w : Bool) {E : Compete.End}

def mesh := (a.q.asPool a.start a.hb a.small).mesh w
def n := ((z.physicalRun a.s).stage (a.s+b)).val
def time (i : ℕ) := z.drawing.time (i+1)
def book := a.q.strandBook a.s w a.hb
def record := a.q.packetBook a.s a.hb w
def clip (E : Compete.End) (g : ℕ) := min E.b (a.q.occTop a.s w a.hb g)
def position := a.q.occPosition a.s w a.hb

local notation "D" => a.q.charts w
local notation "M" => a.mesh w
def keep (E : Compete.End) (g : ℕ) :=
  E.Mem M w (a.clip w E g) (a.position w g (a.clip w E g))

def covers (E : Compete.End) (f : AssignedStrips.Segment D) :=
  E.Mem M w (a.q.date f.top.level) (Cell.site w f.top.x)

/-- A passage begins at a hit of an existing contact. The point case
permits a vacant incoming family. -/
structure Valid (E : Compete.End) : Prop where
  good : E.Good M 0
  unit : E.site ∈ Ico (0:ℝ) 1
  hit : E.a < E.b → ∃ i : z.PrefixIndex a.s b, (z.edit i).time = E.a ∧
    (z.edit i).site = E.site ∧ (z.drawing.event i).k ≠ 0

/-- The moving wave is separate from the wall in the open cell
and at every joint through which its name continues. -/
def Clear (E : Compete.End) :=
  ∀ f : AssignedStrips.Segment D, E.a ≤ a.q.date f.foot.level →
    a.q.date f.top.level ≤ E.b →
    ∀ t ∈ Ioo (a.q.date f.foot.level) (a.q.date f.top.level),
    Cell.site w (f.f.pos (a.q.date f.top.level - t)) ≠ E.site

theorem node (t : ℝ) (ht : t ∈ (M).node) :
    a.q.level t < a.q.grid.size ∧ a.q.date (a.q.level t) = t ∧
    (M).ds t = (a.q.slabs w).drop (a.q.level t) :=
  a.q.pool_ds_node a.start a.hb a.small w ht

theorem duration (f : AssignedStrips.Segment D) :
    a.q.date f.top.level - a.q.date f.foot.level = f.chart.slab.T := by
  rw [(a.q.occ_segment_dates w f).1, (a.q.occ_segment_dates w f).2,
    a.q.segment_chart w f, Division.chart_slab, (a.q.lifts _ w).length]

theorem step (f : AssignedStrips.Segment D) {v : ℝ} (hv : v ∈ (M).node)
    (above : a.q.date f.top.level ≤ v) {t : ℝ}
    (ht : t ∈ Ico (a.q.date f.foot.level) (a.q.date f.top.level)) (x : Cut) :
    (M).back v t x =
      f.chart.move (a.q.date f.top.level-t) ((M).back v (a.q.date f.top.level) x) := by
  obtain ⟨_,eq,_⟩ := a.node w v hv
  have lev := a.q.occ_retained w (f := f)
    ((a.q.occ_segment_lt w f).trans_le (above.trans_eq eq.symm))
  let i := a.q.cellIndex w f
  have idx : i.rev.val = f.top.level := by
    simp [i,Division.cellIndex,AssignedStrips.Segment.top]
  have top : a.q.date f.top.level = a.q.grid.cut (i.val+1) := (a.q.occ_segment_dates w f).1
  have foot : a.q.date f.foot.level = a.q.grid.cut i.val := (a.q.occ_segment_dates w f).2
  rw [top,foot] at ht
  have h := a.q.pool_back_step a.start a.hb a.small w i (i := a.q.level v)
    (by rw [idx]; exact lev) ht x
  rw [idx,eq,← top,← show f.chart = a.q.chart w i from a.q.segment_chart w f] at h
  exact h

theorem phases (f : AssignedStrips.Segment D) {v : ℝ} (hv : v ∈ (M).node) :
    a.q.date f.top.level ≤ v ∨ v ≤ a.q.date f.foot.level := by
  have eq := (a.node w v hv).2.1
  rcases le_or_gt (a.q.level v) f.top.level with le|lt
  · exact .inl ((a.q.grid.mono (Nat.sub_le_sub_left le a.q.grid.size)).trans_eq eq)
  exact .inr (eq.ge.trans (a.q.grid.mono (Nat.sub_le_sub_left
    (show f.foot.level ≤ a.q.level v from lt) _)))

theorem mem_site (E : Compete.End) (t x : ℝ) :
    E.Mem M w t (Cell.site w x) ↔
      ∃ k : ℤ, Backward.Inside (E.left M w t) (E.right M w t) (x + k) := by
  change (∃ k : ℤ, Backward.Inside (E.left M w t) (E.right M w t) (Cell.site w (Cell.site w x) + k)) ↔ _
  rw [Cell.site_site,Int.fract]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k-⌊x⌋,by rw [Int.cast_sub, show x + (↑k - ↑⌊x⌋) = x-↑⌊x⌋+k by ring]; exact hk⟩
  rintro ⟨k,hk⟩
  exact ⟨⌊x⌋+k,by rw [Int.cast_add,← add_assoc,sub_add_cancel]; exact hk⟩

theorem eq_center (valid : a.Valid w E) (x : ℝ) (k : ℤ) (eq : x + k = E.center w) :
    Cell.site w x = E.site := by
  have h := congrArg (Cell.site w) eq
  change Cell.site w (x+k) = Cell.site w (Cell.site w E.site) at h
  rw [Cell.site_site,Int.fract_eq_self.mpr valid.unit] at h
  cases w <;> simpa [Cell.site,neg_add,← Int.cast_neg] using h

end PoolFrame
end Cycle.Driver.End

end PeriodicEuler
end
end
