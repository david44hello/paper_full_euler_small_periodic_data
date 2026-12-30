-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortFine

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory PrefixLink.CrossingGeometry
set_option autoImplicit false

namespace UnitRuns
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k : ℝ} {p : Sampling.Plan m.F (U t)} {n : ℕ}
    {d : Cycle.Driver m p n} {r : OneStep.Run} {row : ℝ → RunInput.Row}
    {diagram : Diagram}

/-- The local bootstrap and the period control refer to exactly the same
chronology, also when its final step is a simultaneous group of impacts. -/
theorem Matches.stage (h : Matches s d t r row diagram)
    (size : JointChoice.Physical s b k)
    (cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t)
    (he : error m p n ≤ b^2/2) :
    (∀ i ≤ r.last, r.Fits (2*b) (2*k+b^2) i) ∧
    ∃ v, StripProduct.Control diagram r.last (2*b) (2*k+b^2) v s.scale.C := by
  let proj := h.projection.some
  have run := (proj.geometry (b := b) (l := k)).execution
  have geo := run.geometry (zero_lt_one.trans_le s.one)
  have init : diagram.stage 0 = p.initialStage n (p.η n) := by
    rw [h.scene]
    exact d.endState.tracks.start
  have sample := (p.packets (p.initialFans n (p.grid n).grid.positive init)
    geo.physical).sample (envelope p n).1
  exact ⟨fun i hi => (geo.stages size.scale s.constants cap.1 cap.2 he sample i hi).narrow,
    StripProduct.Control.of_execution run size.scale s.constants cap.1 cap.2 he sample⟩

/-- A retained mesh includes the *specific* cyclic driver. Its endpoint
profiles are therefore available to every strip on the interval. -/
structure Full (s : SoundChoice m fans) (U : Flow) (t b k : ℝ) where
  mesh : Sampling.Plan m.F (U t)
  coeff : mesh.coeff = 2*m.L*m.K^2
  size : JointChoice.Physical s b k
  close : ∀ x, U t x ∈ closedBall base s.scale.launchBall
  cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t
  fine : ∀ n, Fine (U := U) (t := t) s mesh b k n
  driver : ∀ n, Cycle.Driver m mesh n
  chosen : ∀ n, Chosen s (driver n)

namespace Full

variable (a : Full s U t b k)

abbrev run (n : ℕ) := (a.driver n).endState.physicalRun t
abbrev rows (n : ℕ) := (a.driver n).endState.physicalRows t fans
abbrev scene (n : ℕ) := (a.driver n).endState.drawing

theorem matchesAt (n : ℕ) : Matches s (a.driver n) t (a.run n) (a.rows n) (a.scene n) :=
  ⟨a.chosen n,rfl,rfl,rfl⟩

theorem stages (n : ℕ) :
    (∀ i ≤ (a.run n).last, (a.run n).Fits (2*b) (2*k+b^2) i) ∧
    ∃ v, StripProduct.Control (a.scene n) (a.run n).last (2*b) (2*k+b^2) v s.scale.C :=
  (a.matchesAt n).stage a.size a.cap (a.fine n).accuracy

theorem path (n : ℕ) :
    ∃ w : PhysicalPath fans (a.run n) (a.rows n) t s.scale.C (error m a.mesh n),
      w.Fits m.frozenBox.chart ∧ w.m = m ∧ w.region = closedBall base s.scale.R ∧
      w.speed = s.scale.c ∧ w.δ = a.mesh.η n ∧
      w.events = (a.driver n).endState.ticketTimes.image (t + ·) :=
  (a.matchesAt n).physical a.close (a.stages n).1 (a.fine n).line

def unit : UnitRuns s U t b k a.mesh where
  R := a.run
  row := a.rows
  drawing := ⟨m,rfl,s.scale.D.p,rfl,rfl,rfl,a.size.scale,s.constants,vanish a.mesh,a.mesh,
    Eventually.of_forall fun n => (envelope a.mesh n).1,
    fun n => (a.driver n).endState.physicalRun_start t,a.scene,
    Eventually.of_forall fun n => (a.matchesAt n).projection⟩
  mesh := rfl
  close := a.close
  cap := a.cap
  grid := a.size.grid
  selected := Eventually.of_forall fun n => ⟨_,a.matchesAt n⟩

def seq : ShortSequence L.toLineSolver fans m.F U t :=
  ⟨a.run,a.rows,error m a.mesh,_,_,_,_,_,_,_,a.cap.1,a.cap.2,a.unit.drawing,
    fun _ n => ⟨(a.path n).choose⟩⟩

theorem exact (n : ℕ) : a.seq.V n t = a.mesh.sample n := a.unit.start n

theorem accuracy (n : ℕ) : a.seq.runs.mesh.η n ∈ Ioc (0:ℝ) 1 :=
  ⟨(a.mesh.grid n).grid.positive,(a.fine n).mesh⟩

theorem exists_full (s : SoundChoice m fans)
    (cost : (s.scale.c+2) * max m.J m.K ≤ s.scale.H)
    (strict : s.scale.c + m.J < s.scale.C)
    (bv : PeriodBV (U t)) (close : ∀ x, U t x ∈ closedBall base s.scale.launchBall)
    (size : JointChoice.Physical s b k)
    (cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t) :
    Nonempty (Full s U t b k) := by
  obtain ⟨p,coeff,_,_⟩ := ofBV s cost strict bv close size.scale.pos size.scale.nonneg size.grid cap
  obtain ⟨N,good⟩ := fine_tail s p strict size
  choose d chosen using fun n => (good n).driver cost close size cap
  exact ⟨⟨p.tail N,coeff,size,close,cap,good,d,chosen⟩⟩

theorem shifted (m : GasSolver G base) (fans : LineModels L.toLineSolver) (U : Flow)
    (x y b k : ℝ) :
    let s := (SoundChoice.choose m fans).boost
    JointChoice.Launch s U (x+y) → JointChoice.Physical s b k →
    WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k (x+y) →
    Nonempty (Full s (shift U x) y b k) := by
  intro s launch size cap
  exact exists_full s (SoundChoice.choose m fans).scale.boost_cost
    (SoundChoice.choose_margin m fans) launch.small.1
    (fun z => mem_closedBall.mpr ((launch.small.2.1 z).trans (min_le_left _ _))) size cap

end Full
end UnitRuns

end PeriodicEuler
end
end
