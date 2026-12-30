-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageRows
public import PeriodicEuler.IntervalSite
public import PeriodicEuler.IntervalBand

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open InitialBoundary (orient)
open FiniteStrips (Short Ends Apart)
set_option autoImplicit false

namespace SourceSplit.Band

/-- An index outside the family has no active time. -/
def inactive (w : Bool) (c D : ℝ) : Band c D where
  w := w
  stop := 0
  L _ := 0
  R _ := 0
  advance := by simp
  width := by simp
  limits := ⟨0, 0, by norm_num, by simp⟩

/-- Read an open physical section in the orientation of the moving edges. -/
private theorem oriented {c D x u : ℝ} {P : Band c D} (hx : x ∈ P.interior u) :
    ∃ a : ℤ, orient P.w x + a ∈ Ioo (P.L u) (P.R u) := by
  obtain ⟨a, ha⟩ := hx
  by_cases hu : u ∈ Ico 0 P.stop
  · simp only [left, right, ite_eq_left hu, mem_Ioo] at ha
    cases hw : P.w
    · rw [hw] at ha
      refine ⟨-a, ?_⟩
      simp only [orient, Bool.false_eq_true, ite_false, Int.cast_neg, mem_Ioo] at ha ⊢
      constructor <;> linarith only [ha.1, ha.2]
    rw [hw] at ha
    exact ⟨a, ha⟩
  simp [left, right, hu] at ha

theorem disjoint_of_apart {c D E u : ℝ} {P : Band c D} {Q : Band c E}
    (same : P.w = Q.w) (ap : Apart (P.L u, P.R u) (Q.L u, Q.R u)) :
    Disjoint (P.interior u) (Q.interior u) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha⟩ := oriented hx
  obtain ⟨b, hb⟩ := oriented hy
  rw [same] at ha
  have sep := ap (a-b)
  rw [Int.cast_sub] at sep
  rcases sep with sep | sep
  · linarith only [ha.2, hb.1, sep]
  · linarith only [ha.1, hb.2, sep]

end SourceSplit.Band

namespace UnitRuns.Full.EndPoint
open Localize JointChoice
open Decay (Piece)
open SourceSplit (Band Survey)

variable {G : Gas} {base : State} {m : GasSolver G base} {line : LineInput G base}
    {fans : LineModels line.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k B : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool)

/-- Keep the packet labels of the chosen family on the original local clock. -/
def intervalRun : Charge.Run where
  vertex := (p.register w).vertex
  time i := (h.scene n).time (i+1)

theorem intervalRun_edit {i : ℕ} (hi : i < (h.slabPeriod n e w).n) :
    ((p.intervalRun w).vertex i).Matches ((h.scene n).event i) := by
  have events : (h.slabPeriod n e w).diagram.event = (h.scene n).event := by cases w <;> rfl
  rw [← events]
  exact (p.register w).matchesEvent hi

/-- Subtract the launch time from both time bounds, retaining the assignment
of every incident label, including those on a common boundary. -/
def intervalStrip (I : Piece) : Charge.Strip (p.intervalRun w) where
  start := 0
  stop := e-t
  translate := ((p.register w).strip t e I).translate

theorem intervalStrip_cut (I : Piece) (i : ℕ) :
    (p.intervalStrip w I).cut i = ((p.register w).strip t e I).cut i := by
  have clock : ((p.register w).run t).time i = t + (p.intervalRun w).time i := by
    change t + (h.slabPeriod n e w).diagram.time (i+1) = _
    rw [h.slabPeriod_time]
    rfl
  unfold Charge.Strip.cut
  rw [clock]
  simp only [intervalStrip, StripIncidence.Record.strip, le_add_iff_nonneg_right,
    lt_sub_iff_add_lt']
  rfl

theorem intervalStrip_source (I : Piece) :
    (p.intervalStrip w I).source (h.slabPeriod n e w).n = p.stripSource w I := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Charge.Strip.q, p.intervalStrip_cut]
  rfl

variable (ready : (plan s).ShortReady B b k) (near : e ∈ Ioo t (t+(plan s).θ B))
    {I : Piece} {D : ℝ}

/-- The strip is active until the terminal cut. Both edges advance in
the oriented coordinate, with the weighted width as a uniform bound. -/
def intervalBand (hi : Short I) (width : D = p.stripWidth w I) : Band s.chart.cMin D where
  w := w
  stop := e-t
  L := p.L w I
  R := p.R w I
  advance u hu v hv lt := (p.L_movement w I hu.1 lt.le hv.2.le).1
  width _ hu := (p.R_sub_L_le_stripWidth w hi ⟨hu.1, hu.2.le⟩).trans_eq width.symm
  limits := by
    refine ⟨p.L w I 0, p.R w I (e-t), p.interval_span w hi ready near, ?_⟩
    intro u hu
    exact ⟨sub_nonneg.mp ((mul_nonneg s.chart.min_pos.le (sub_nonneg.mpr hu.1)).trans
      (p.L_movement w I le_rfl hu.1 hu.2.le).1),
      sub_nonneg.mp ((mul_nonneg s.chart.min_pos.le (sub_nonneg.mpr hu.2.le)).trans
        (p.R_movement w I hu.1 hu.2.le le_rfl).1)⟩

/-- Reflection can change the integer used to lift the physical representative. -/
private theorem orient_lift (w : Bool) (x : ℝ) (a : ℤ) :
    ∃ z : ℤ, orient w (Int.fract x) + z = Int.fract (orient w x) + a := by
  cases w
  · refine ⟨a - ⌊-x⌋ - ⌊x⌋, ?_⟩
    simp only [orient, Bool.false_eq_true, ite_false, Int.fract, Int.cast_sub]
    ring
  exact ⟨a, rfl⟩

/-- Incidence holds for every nonempty cut. Strict advance of the right
edge includes hits exactly at that edge, even at zero width. -/
theorem intervalBand_hit (hi : Short I) (width : D = p.stripWidth w I)
    {i : ℕ} (lt : i < (h.slabPeriod n e w).n) (cut : ((p.intervalStrip w I).cut i).Nonempty) :
    (p.intervalBand w ready near hi width).Hit ((p.intervalRun w).time i)
      (Int.fract ((h.scene n).site i)) := by
  have time : (p.intervalRun w).time i ∈ Ico 0 (e-t) := by
    obtain ⟨a, ha⟩ := cut
    exact ⟨(Finset.mem_filter.mp ha).2.1, (Finset.mem_filter.mp ha).2.2.1⟩
  rw [p.intervalStrip_cut] at cut
  have loc := p.intervalSite w hi lt cut
  have site : (h.slabPeriod n e w).diagram.site i = orient w ((h.scene n).site i) := by
    cases w <;> rfl
  rw [site, h.slabPeriod_time] at loc
  obtain ⟨a, ha⟩ := loc
  obtain ⟨z, hz⟩ := orient_lift w ((h.scene n).site i) a
  rw [← hz] at ha
  refine ⟨z, time, ha, ?_⟩
  intro u hu later
  exact ha.2.trans_lt (sub_pos.mp ((mul_pos s.chart.min_pos (sub_pos.mpr later)).trans_le
    (p.R_movement w I time.1 later.le hu.2.le).1))

/-- Survey of the interval columns on the original physical diagram.
Once the width and source readings are supplied, the proof needs no
further endpoint tests. Columns outside the family are unrestricted. -/
def intervalSurvey {ι : Type} (v : Dense.Run ι) (J : Finset ι) (I : ι → Piece)
    (short : ∀ j ∈ J, Short (I j)) (_ends : ∀ j ∈ J, Ends (h.offFronts e w) (I j))
    (apart : (J : Set ι).Pairwise fun i j => Apart (I i) (I j))
    (width : ∀ j ∈ J, v.D j = p.stripWidth w (I j))
    (source : ∀ j ∈ J, v.S j = p.stripSource w (I j)) :
    Survey (h.scene n) (h.slabPeriod n e w).n s.chart.cMin v J where
  r := p.intervalRun w
  time _ _ := rfl
  edit _ hi := p.intervalRun_edit w hi
  P j := p.intervalStrip w (I j)
  source j hj := (source j hj).trans (p.intervalStrip_source w (I j)).symm
  cuts i _ := by
    intro j hj l hl ne
    change Disjoint ((p.intervalStrip w (I j)).cut i) ((p.intervalStrip w (I l)).cut i)
    rw [p.intervalStrip_cut, p.intervalStrip_cut]
    exact (p.register w).disjoint (apart hj hl ne) i
  band j := if hj : j ∈ J then p.intervalBand w ready near (short j hj) (width j hj)
    else Band.inactive w s.chart.cMin (v.D j)
  apart u := by
    intro j hj l hl ne
    change j ∈ J at hj
    change l ∈ J at hl
    simp only [Function.onFun, dite_eq_left hj, dite_eq_left hl]
    exact Band.disjoint_of_apart rfl (p.interval_apart w (apart hj hl ne) u)
  incident j hj i hi cut _ := by
    rw [dite_eq_left hj]
    exact p.intervalBand_hit w ready near (short j hj) (width j hj) hi
      (Finset.ne_empty_iff_nonempty.mp cut)

variable {ι : Type} {v : Dense.Run ι} {J : Finset ι} {q : ι → Piece}
    (short : ∀ j ∈ J, Short (q j)) (ends : ∀ j ∈ J, Ends (h.offFronts e w) (q j))
    (apart : (J : Set ι).Pairwise fun i j => Apart (q i) (q j))
    (width : ∀ j ∈ J, v.D j = p.stripWidth w (q j))
    (source : ∀ j ∈ J, v.S j = p.stripSource w (q j))

/-- The clock change preserves every cut, even outside the survey prefix. -/
theorem intervalSurvey_cut (j : ι) (i : ℕ) :
    ((p.intervalSurvey w ready near v J q short ends apart width source).P j).cut i =
      ((p.register w).strip t e (q j)).cut i :=
  p.intervalStrip_cut w (q j) i

theorem intervalSurvey_band {j : ι} (hj : j ∈ J) :
    (p.intervalSurvey w ready near v J q short ends apart width source).band j =
      p.intervalBand w ready near (short j hj) (width j hj) := by
  simp only [intervalSurvey, dite_eq_left hj]

theorem intervalSurvey_inactive {j : ι} (hj : j ∉ J) :
    (p.intervalSurvey w ready near v J q short ends apart width source).band j =
      Band.inactive w s.chart.cMin (v.D j) := by
  simp only [intervalSurvey, dite_eq_right hj]

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
