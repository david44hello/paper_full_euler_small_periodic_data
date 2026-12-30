-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallCharge
public import PeriodicEuler.PoolBand

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
open Backward (Cut)
open SourceSplit (Band Survey)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool) {E F : Compete.End}

local notation "M" => a.mesh w
local notation "D" => a.q.charts w

private theorem unshift {x : ℝ} {k : ℤ} {l r : Cut} (h : Backward.Inside l r (x + k)) :
    Backward.Inside (AssignedStrips.shift l (-k)) (AssignedStrips.shift r (-k)) x := by
  simpa using (AssignedStrips.shift_inside l r (x + k) (-k)).mpr h

private theorem exclude_mem (apart : ∀ k l, Compete.End.Apart M w E F k l)
    {t x : ℝ} (he : t ≤ E.b) (hf : t ≤ F.b)
    (left : E.Mem M w t x) (right : F.Mem M w t x) : False := by
  obtain ⟨k, hk⟩ := left
  obtain ⟨l, hl⟩ := right
  exact (apart (-k) (-l)).exclude he hf (unshift hk) (unshift hl)

/-- Compare both strips at the upper knot of the same segment, even if
one strip stops there and the other observes the name later. -/
theorem keep_disjoint (valid : a.Valid w E) (other : a.Valid w F)
    (apart : ∀ k l, Compete.End.Apart M w E F k l) (f : AssignedStrips.Segment D)
    (he : a.q.date f.foot.level < E.b) (hf : a.q.date f.foot.level < F.b)
    (left : a.keep w E ((a.book w).name f)) (right : a.keep w F ((a.book w).name f)) :
    False := by
  obtain ⟨te, ke⟩ := a.keep_iff w valid f he
  obtain ⟨tf, kf⟩ := a.keep_iff w other f hf
  exact a.exclude_mem w apart te tf (ke.mp left) (kf.mp right)

private theorem birth_segment (i : z.PrefixIndex a.s b) {g : ℕ}
    (lab : some g ∈ ((a.run w).vertex i).labels) :
    ∃ f : AssignedStrips.Segment D, f.foot = a.q.point w (z.edit i) ∧
      a.q.date f.foot.level = (z.edit i).time ∧ (a.book w).name f = g := by
  have out : g ∈ (a.record w).occ.outgoing i := by
    rw [Charge.Vertex.labels] at lab
    split at lab
    · simpa [run, StripIncidence.Record.vertex, i.isLt] using lab
    simp at lab
  obtain ⟨f, foot, name⟩ := a.leaves w i out
  exact ⟨f, foot, by rw [foot, a.q.date_edit a.s a.hb], name⟩

/-- An arrival is shared only at its physical edit. A common birth label
would select the same outgoing segment in both strips. -/
theorem cut_disjoint (valid : a.Valid w E) (other : a.Valid w F)
    (apart : ∀ k l, Compete.End.Apart M w E F k l) (i : z.PrefixIndex a.s b) :
    Disjoint ((a.strip w E).cut i) ((a.strip w F).cut i) := by
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨lab, he, _, left⟩ := (a.cut w i l E).mp hl
  obtain ⟨_, hf, _, right⟩ := (a.cut w i l F).mp hr
  cases l with
  | none =>
    have time := (a.stamp i).1
    exact a.exclude_mem w apart (time.le.trans he.le) (time.le.trans hf.le) left right
  | some g =>
    obtain ⟨f, _, time, rfl⟩ := a.birth_segment w i lab
    exact a.keep_disjoint w valid other apart f (time.trans_lt he) (time.trans_lt hf)
      left right

/-- The selected copy starts strictly behind the contact. The moving
left cut keeps that same copy within half a turn of the contact. -/
theorem covers_away (valid : a.Valid w E) (f : AssignedStrips.Segment D)
    (top : a.q.date f.top.level ≤ E.b) (keep : a.covers w E f) :
    f.foot.x ≠ E.center w := by
  obtain ⟨k, hk⟩ := (a.mem_site w _ _ _).mp keep
  have lower : (E.left M w (a.q.date f.foot.level)).x ≤ f.start + k := by
    have ht := left_mem_Ico.mpr (a.q.occ_segment_lt w f)
    rw [Compete.End.left, a.step w f valid.good.last top ht, a.duration]
    exact (f.copy_closed _ k).1 hk.1
  have lo := (valid.good.cone w _).1.trans_le lower
  have hi : f.f.x + k ≤ E.center w := (Cut.le_of_passed hk.2).trans (valid.good.cone w _).2
  have lt : f.start + k < E.center w := by
    unfold AssignedStrips.Segment.start Backward.Front.pos
    linarith only [hi, mul_pos (a.q.occ_segment_speed w f).1 f.chart.slab.duration]
  intro eq
  have pos : E.center w + (↑(⌊f.start⌋ + k) : ℝ) = f.start + k := by
    rw [← eq, Int.cast_add, ← add_assoc]
    exact congrArg (· + (k : ℝ)) f.foot_pos
  have neg : ⌊f.start⌋ + k < 0 := by
    exact_mod_cast (show (↑(⌊f.start⌋ + k) : ℝ) < 0 by linarith only [lt, pos])
  have near : (-1 : ℤ) < ⌊f.start⌋ + k := by
    exact_mod_cast (show (-1 : ℝ) < ↑(⌊f.start⌋ + k) by linarith only [lo, pos])
  omega

variable {L : Localize.LineSolver G base} {fans : LineModels L}
    {r : SoundChoice m fans} (chosen : UnitRuns.Chosen r d)

/-- Every nonempty cut meets the closed band at the edit. At the earlier
tip an arrival fails the right cut and a birth moves away from the wall. -/
theorem cut_hit (valid : a.Valid w E) {W : ℝ}
    (bound : ∀ t ∈ Icc 0 E.b, (E.right M w t).x - (E.left M w t).x ≤ W)
    (i : z.PrefixIndex a.s b) (cut : ((a.strip w E).cut i).Nonempty) :
    (a.band w chosen valid bound).Hit ((a.run w).time i) (Int.fract (z.drawing.site i)) := by
  obtain ⟨l, hl⟩ := cut
  obtain ⟨lab, lt, off, mem⟩ := (a.cut w i l E).mp hl
  obtain ⟨time, site⟩ := a.stamp i
  have pos : 0 ≤ (z.edit i).time := (z.encounter_time _ a.hb i.isLt).1.1.le
  have unit : (z.edit i).site ∈ Ico (0 : ℝ) 1 := (z.edit i).before.site_mem _ _
  change (a.band w chosen valid bound).Hit (z.drawing.time (i.val+1)) _
  rw [time, site]
  cases l with
  | none =>
    change E.Mem M w (z.drawing.time (i.val+1)) (Int.fract (z.drawing.site i)) at mem
    rw [time, site] at mem
    refine a.band_hit w chosen valid bound unit ⟨pos, lt⟩ ?_ ?_
    · intro ha eq
      rw [eq, valid.good.passage_mem w (ha.trans_lt lt) pos lt.le] at mem
      apply off
      unfold wall
      rw [time, site]
      exact ⟨mem.1, lt, eq⟩
    obtain ⟨k, hk⟩ := mem
    exact ⟨k, Cut.le_of_not_passed hk.1, Cut.le_of_passed hk.2⟩
  | some g =>
    obtain ⟨f, foot, date, rfl⟩ := a.birth_segment w i lab
    obtain ⟨top, keep⟩ := a.keep_iff w valid f (date.trans_lt lt)
    have covered := keep.mp mem
    refine a.band_hit w chosen valid bound unit ⟨pos, lt⟩ ?_ ?_
    · intro _ eq
      apply a.covers_away w valid f top covered
      rw [foot]
      change Cell.site w (z.edit i).site = _
      rw [eq]
      rfl
    have loc := a.closed w valid f top covered
    rw [date, foot] at loc
    exact loc

/-- Read a separated family of point and passage strips on the common
physical prefix, using the selected direction's packet labels. -/
def survey {ι : Type} (v : Dense.Run ι) (J : Finset ι) (shape : ι → Compete.End)
    (valid : ∀ i ∈ J, a.Valid w (shape i))
    (apart : ∀ i ∈ J, ∀ l ∈ J, i ≠ l → ∀ k r : ℤ,
      Compete.End.Apart M w (shape i) (shape l) k r)
    (width : ∀ i ∈ J, v.D i = a.width w (shape i))
    (source : ∀ i ∈ J, v.S i = a.source w (shape i)) :
    Survey z.drawing a.n r.chart.cMin v J where
  r := a.run w
  time _ _ := rfl
  edit _ hi := (a.record w).matchesEvent hi
  P i := a.strip w (shape i)
  source := source
  cuts x hx := by
    intro i hi l hl ne
    exact a.cut_disjoint w (valid i hi) (valid l hl) (apart i hi l hl ne) ⟨x, hx⟩
  band i := if hi : i ∈ J then
      a.band w chosen (valid i hi) (fun t ht =>
        (a.band_wide w (valid i hi) t ht).trans_eq (width i hi).symm)
    else Band.inactive w r.chart.cMin (v.D i)
  apart t := by
    intro i hi l hl ne
    change i ∈ J at hi
    change l ∈ J at hl
    simp only [Function.onFun, dite_eq_left hi, dite_eq_left hl]
    exact a.band_disjoint w chosen (valid i hi) _ (valid l hl) _ (apart i hi l hl ne) t
  incident i hi x hx cut _ := by
    rw [dite_eq_left hi]
    exact a.cut_hit w chosen (valid i hi) _ ⟨x, hx⟩ (Finset.ne_empty_iff_nonempty.mp cut)

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
