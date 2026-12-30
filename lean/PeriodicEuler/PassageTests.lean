-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassagePool
public import PeriodicEuler.PassageAccount
public import PeriodicEuler.ColumnBuild
public import PeriodicEuler.PoolSections

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice SelectedFrames
open SourceSplit (Survey)
open Cycle.Driver.End.Division (Provides)
set_option autoImplicit false

namespace UnitRuns.Full
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ} {ι : Type} {v : Dense.Run ι}
    {h : Full s U t b k} {J : Finset ι}

/-- Data for one disjoint family, using the actual physical event
list. The passages, their lengths, contact tips and product weights
are all calculated from the observed strips. -/
structure Comparison (h : Full s U t b k) (n : ℕ) (v : Dense.Run ι) (J : Finset ι) where
  b' : ℝ
  endTime : (h.driver n).endState.OrdinaryTime b'
  q : (h.driver n).endState.Division 0 b'
  mesh : Bool → Compete.Mesh
  speed : ∀ w, (mesh w).M = m.J
  family : ι → Bool
  shape : ι → Compete.End
  survey : Survey (h.scene n) ((h.run n).stage (t+b')).val s.chart.cMin v J
  fallback : ι
  provide : Provides (q.surveyScene t endTime mesh family shape survey fallback
    (2*b) (2*k+b^2) s.scale.C (plan s).duration speed) v

namespace Comparison
variable (a : h.Comparison n v J)

def last := ((h.run n).stage (t+a.b')).val

theorem control :
    StripProduct.Control (h.scene n) a.last (2*b) (2*k+b^2) s.scale.γ s.scale.C := by
  have le : a.last ≤ (h.run n).last := Nat.le_of_lt_succ ((h.run n).stage (t+a.b')).isLt
  have all := h.slabControl n
  exact ⟨(h.driver n).endState.prefix_layout t a.b',
    fun i hi => all.labels i (hi.trans_le le),fun i hi => all.motion i (hi.trans_le le),
    fun i hi => all.caps i (hi.trans le),fun i hi => all.solver i (hi.trans_le le),
    all.positive,all.speed,all.one,all.small⟩

theorem fixed : ContactRoster.Fixed (h.scene n) a.last := by
  have le : a.last ≤ (h.run n).last := Nat.le_of_lt_succ ((h.run n).stage (t+a.b')).isLt
  exact fun i hi => (h.fullPeriod n).fixed i (hi.trans_le le)

def window : SourceSplit.Window ι ℝ :=
  a.survey.window a.control.layout a.fallback (2*b) (2*k+b^2) s.scale.C (plan s).duration

theorem account : a.window.Accounting v J :=
  a.survey.accounting a.fallback _ a.control a.fixed

theorem placement : a.window.Placement v J :=
  SourceSplit.Survey.placement (plan s) a.survey a.fallback a.control a.fixed

theorem bounds : a.window.A ≤ 2*b ∧ a.window.K ≤ 2*k+b^2 ∧
    a.window.c ≤ s.scale.C ∧ a.window.count ≤ (plan s).passages ∧
    a.window.H ∈ Icc 0 (plan s).duration :=
  ⟨le_rfl,le_rfl,le_rfl,SourceSplit.Survey.two_le_passages _,
    (plan s).duration_pos.le,le_rfl⟩

theorem pool : ∃ d : Compete.Scene a.window, d.Pool v J :=
  ⟨_, a.q.competition t a.endTime a.mesh a.family a.shape a.survey a.fallback
    (2*b) (2*k+b^2) s.scale.C (plan s).duration a.speed s.chart.min_pos a.provide⟩

end Comparison

/-- Initial ownership expressed on the actual signed sampling plan.
The reflected columns will also use the reflected instance. -/
def Allocated (h : Full s U t b k) (n : ℕ) (v : Dense.Run ι)
    (eq : v.ε = h.mesh.η n) (z : Bool) :=
  ∀ I, v.Eligible I → Nonempty (LongBudget.Sections v (launchSample h n z eq) (v.initial I))

theorem allocations (eq : v.ε = h.mesh.η n) (a : h.Allocated n v eq false)
    (I : Finset ι) (hi : v.Eligible I) :
    Nonempty (Dense.Sections v (ShortLink.arcSample (m.F.sounds (h.mesh.sample n)).waves)
      (v.initial I)) := by
  have sample {ε : ℝ} (eq : ε = h.mesh.η n) : (launchSample h n false eq).sampled.waves =
      (m.F.sounds (h.mesh.sample n)).waves := by
    subst ε
    rw [(h.mesh.sampled n).sounds_eq]
    rfl
  rw [← sample eq]
  exact LongBudget.Sections.toDense _ (a I hi).some

structure FamilyData (h : Full s U t b k) (ready : (plan s).ShortReady B b k) (n : ℕ) where
  ι : Type
  run : Dense.Run ι
  same : run.toScale = (plan s).scale ready.threshold ready.dense (h.accuracy n)
  compare : ∀ J, run.disjoint J → Nonempty (h.Comparison n run J)
  allocate : h.Allocated n run (congrArg Dense.Scale.ε same) false

namespace FamilyData
variable {ready : (plan s).ShortReady B b k} (a : h.FamilyData ready n)

def choice (J : Finset a.ι) : SourceSplit.Window a.ι ℝ :=
  if hj : a.run.disjoint J then (a.compare J hj).some.window
  else (a.compare ∅ a.run.empty).some.window

def tests : Tests (plan s) b k ℝ a.run (m.F.sounds (h.mesh.sample n)).waves where
  window := a.choice
  account _ hj := by rw [choice,dite_eq_left hj]; exact (a.compare _ hj).some.account
  place _ hj := by rw [choice,dite_eq_left hj]; exact (a.compare _ hj).some.placement
  bounds _ hj := by rw [choice,dite_eq_left hj]; exact (a.compare _ hj).some.bounds
  pool _ hj := by rw [choice,dite_eq_left hj]; exact (a.compare _ hj).some.pool
  sections := allocations _ a.allocate

end FamilyData
end UnitRuns.Full

end PeriodicEuler
end
end
