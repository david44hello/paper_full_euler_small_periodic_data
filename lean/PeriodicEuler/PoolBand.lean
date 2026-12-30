-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolFrame
public import PeriodicEuler.PoolTravel
public import PeriodicEuler.PoolIntervals
public import PeriodicEuler.IntervalSurvey

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
open InitialBoundary (orient)
open SourceSplit (Band)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool) {E F : Compete.End}

def gap (E : Compete.End) (t : ℝ) : ℝ :=
  (E.right (a.mesh w) w t).x - (E.left (a.mesh w) w t).x

/-- Include both endpoints of the local clock when measuring the strip. -/
def width (E : Compete.End) : ℝ :=
  sSup (a.gap w E '' Icc 0 E.b)

theorem width_sup (valid : a.Valid w E) :
    IsLUB (a.gap w E '' Icc 0 E.b) (a.width w E) := by
  have hb := valid.good.start.trans valid.good.order
  refine isLUB_csSup ⟨_, 0, left_mem_Icc.mpr hb, rfl⟩ ⟨1 / 2, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  obtain ⟨lo, hi⟩ := valid.good.cone w t
  exact (sub_le_sub hi lo.le).trans_eq (sub_sub_cancel _ _)

theorem band_wide (valid : a.Valid w E) (t : ℝ) (ht : t ∈ Icc 0 E.b) :
    a.gap w E t ≤ a.width w E :=
  (a.width_sup w valid).1 ⟨t, ht, rfl⟩

theorem width_nonneg (valid : a.Valid w E) : 0 ≤ a.width w E :=
  (sub_nonneg.mpr (valid.good.ordered w 0).1).trans
    (a.band_wide w valid 0 (left_mem_Icc.mpr (valid.good.start.trans valid.good.order)))

variable {L : Localize.LineSolver G base} {fans : LineModels L}
    {r : SoundChoice m fans} (chosen : UnitRuns.Chosen r d) (valid : a.Valid w E)
    {D : ℝ} (width : ∀ t ∈ Icc 0 E.b,
      (E.right (a.mesh w) w t).x - (E.left (a.mesh w) w t).x ≤ D)

/-- The earlier tip can stop at the contact while the later tip still advances. -/
def band : Band r.chart.cMin D where
  w := w
  stop := E.b
  L t := (E.left (a.mesh w) w t).x
  R t := (E.right (a.mesh w) w t).x
  advance := by
    obtain ⟨travel, duration⟩ := a.q.pool_travel w a.hb a.start a.small chosen
    intro s hs t ht lt
    exact (valid.good.left_movement travel duration w hs.1 lt.le ht.2.le).1
  width t ht := width t (Ico_subset_Icc_self ht)
  limits := by
    refine ⟨E.center w - 1 / 2, E.center w, by rw [sub_sub_cancel]; norm_num, ?_⟩
    intro t _
    exact ⟨(valid.good.cone w t).1.le, (valid.good.cone w t).2⟩

private theorem interior_time {c D t x : ℝ} {P : Band c D} (hx : x ∈ P.interior t) :
    t ∈ Ico 0 P.stop := by
  obtain ⟨k, hk⟩ := hx
  by_contra ht
  simp [Band.left, Band.right, ht] at hk

/-- The physical open sections are disjoint at every time, including after
either band has stopped. -/
theorem band_disjoint {D' : ℝ} (valid' : a.Valid w F)
    (width' : ∀ t ∈ Icc 0 F.b,
      (F.right (a.mesh w) w t).x - (F.left (a.mesh w) w t).x ≤ D')
    (apart : ∀ k l, Compete.End.Apart (a.mesh w) w E F k l) (t : ℝ) :
    Disjoint ((a.band w chosen valid width).interior t)
      ((a.band w chosen valid' width').interior t) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he : t ≤ E.b := (interior_time hx).2.le
  have hf : t ≤ F.b := (interior_time hy).2.le
  refine Set.disjoint_left.mp ?_ hx hy
  exact Band.disjoint_of_apart rfl (Compete.End.Apart.intervals apart he hf)

/-- A closed-section hit may lie on a moving edge. After the earlier tip,
exclude the stationary contact itself. -/
theorem band_hit {x t : ℝ} (hx : x ∈ Ico 0 1) (ht : t ∈ Ico 0 E.b)
    (away : E.a ≤ t → x ≠ E.site)
    (loc : ∃ k : ℤ, Int.fract (orient w x) + k ∈
      Icc (E.left (a.mesh w) w t).x (E.right (a.mesh w) w t).x) :
    (a.band w chosen valid width).Hit t x := by
  obtain ⟨k, hk⟩ := loc
  have copy : orient w x + ↑(k - ⌊orient w x⌋) = Int.fract (orient w x) + k := by
    rw [Int.cast_sub, Int.fract]
    ring
  refine ⟨k - ⌊orient w x⌋, ?_⟩
  rw [show (a.band w chosen valid width).w = w from rfl, copy]
  refine ⟨ht, hk, ?_⟩
  intro v hv later
  obtain ⟨travel, duration⟩ := a.q.pool_travel w a.hb a.start a.small chosen
  refine valid.good.right_strict travel duration r.chart.min_pos ht.1 later hv.2.le hk.2 ?_
  intro wall eq
  have h := a.eq_center w valid (Cell.site w x) k eq
  rw [Cell.site_site, Int.fract_eq_self.mpr hx] at h
  exact away wall h

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
