-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.JointChoice
public import PeriodicEuler.CycleRegion
public import PeriodicEuler.CycleTravel
public import PeriodicEuler.SpatialRun

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology
namespace PeriodicEuler
open Localize PrefixLink.CrossingGeometry

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}
  {L : LineSolver G base} {models : LineModels L} {s : SoundChoice m models}
  {U : Flow} {u : Profile} {t b k : ℝ} {n : ℕ}

namespace UnitRuns

/-- One tolerance for the signed sample, the path and the inverse-speed estimate. -/
def error (m : GasSolver G base) (p : Sampling.Plan m.F u) (n : ℕ) :=
  max (PrefixLink.samplingError p.W p.coeff (p.η n)) (max (p.η n) (m.M * p.η n))

theorem vanish (p : Sampling.Plan m.F u) : Tendsto (error m p) atTop (𝓝 0) := by
  unfold error
  simpa only [mul_zero, max_self] using
    (PrefixLink.samplingError_tendsto p.W p.coeff p.vanish).max
      (p.vanish.max (p.vanish.const_mul m.M))

theorem envelope (p : Sampling.Plan m.F u) (n : ℕ) :
    PrefixLink.samplingError p.W p.coeff (p.η n) ≤ error m p n ∧
    p.η n ≤ error m p n ∧ m.M * p.η n ≤ error m p n :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem launch_le (s : SoundChoice m models) : s.scale.launchBall ≤ s.scale.R :=
  (min_le_right _ _).trans (by linarith only [s.scale.room.1])

theorem line_le (s : SoundChoice m models) : s.scale.R ≤ L.smallRadius :=
  ((s.region.trans (min_le_left _ _)).trans (min_le_left _ _)).trans models.standard.small

/-- The stopping scale leaves space for the mesh error even at the full stage caps. -/
theorem line_cap (s : SoundChoice m models) (p : Sampling.Plan m.F u)
    (hk : 0 ≤ k) (grid : 2*b + (2*k+b^2) ≤ s.scale.Δ) :
    ∀ᶠ n in atTop, s.scale.C * (2*b) + (2*k+b^2) + p.η n ≤ L.smallRadius := by
  have large := (mul_le_mul_of_nonneg_left grid (zero_le_one.trans s.one)).trans
    ((mul_le_mul_of_nonneg_right s.scale.speed s.scale.mass.le).trans s.scale.state)
  have extra := le_mul_of_one_le_left (by positivity : 0 ≤ 2*k+b^2) s.one
  filter_upwards [p.vanish.eventually_lt_const (half_pos s.scale.room.1)] with n hn
  linarith only [large,extra,hn,s.scale.room.1,line_le s]

variable {p : Sampling.Plan m.F u} {d : Cycle.Driver m p n}

structure Chosen (s : SoundChoice m models) (d : Cycle.Driver m p n) : Prop where
  box : d.A.D = s.scale.D
  speed : d.A.c = s.scale.c
  radius : d.R = s.scale.R
  gap : d.γ = s.scale.γ
  errors : d.endState.PrefixErrors

/-- The run, rows and diagram are read from the same completed log. -/
structure Matches (s : SoundChoice m models) (d : Cycle.Driver m p n) (t : ℝ)
    (r : OneStep.Run) (row : ℝ → RunInput.Row) (diagram : Diagram) : Prop extends Chosen s d where
  run : r = d.endState.physicalRun t
  rows : row = d.endState.physicalRows t models
  scene : diagram = d.endState.tracks.diagram

variable {r : OneStep.Run} {row : ℝ → RunInput.Row} {diagram : Diagram}

theorem Matches.projection (h : Matches s d t r row diagram) :
    Nonempty (Projection s.scale.D.p p n diagram r t s.scale.C) := by
  refine ⟨⟨d,congrArg (fun D => D.p) h.box,h.scene.symm,?_,?_⟩⟩
  · rw [h.speed]
    exact s.scale.relative
  rw [h.scene,h.run]
  rfl

theorem Matches.physical (h : Matches s d t r row diagram)
    (close : ∀ x, u x ∈ closedBall base s.scale.launchBall)
    (stage : ∀ i ≤ r.last, r.Fits (2*b) (2*k+b^2) i)
    (cap : s.scale.C * (2*b) + (2*k+b^2) + p.η n ≤ L.smallRadius) :
    ∃ w : PhysicalPath models r row t s.scale.C (error m p n),
      w.Fits m.frozenBox.chart ∧ w.m = m ∧ w.region = closedBall base s.scale.R ∧
      w.speed = s.scale.c ∧ w.δ = p.η n ∧ w.events = d.endState.ticketTimes.image (t + ·) := by
  rw [h.run] at stage
  rw [h.run,h.rows]
  have anchor : u ((p.grid n).grid.cut 0) ∈ closedBall base d.R := by
    rw [h.radius]
    exact closedBall_subset_closedBall (launch_le s) (close _)
  have room : FanReadout.bound m.frozenBox models.cone models.height d.A.c ≤ s.scale.C := by
    rw [h.speed]
    exact s.readout
  have radius : d.R ≤ min models.radius m.frozenBox.radius :=
    h.radius.le.trans (s.region.trans (min_le_left _ _))
  have small (v : ℝ) (_ : v ∈ Icc t (t+1)) :=
    d.endState.physicalRun_small t models m.frozenBox room stage (d.mesh.symm ▸ cap) v
  have large : d.A.c ≤ s.scale.C := h.speed.le.trans
    ((le_add_of_nonneg_right (zero_le_one.trans m.one)).trans s.scale.relative)
  obtain ⟨hist⟩ := d.endState.timeline_history_special models.models models.cone t large
  have tol := d.mesh.le.trans (envelope p n).2.1
  refine ⟨d.endState.physicalPath t models m.frozenBox h.errors anchor room radius tol small hist,
    ?_,rfl,congrArg (closedBall base) h.radius,h.speed,d.mesh,rfl⟩
  apply Cycle.Driver.End.physicalPath_fits
  rw [d.mesh]
  exact (envelope p n).2.2

end UnitRuns

/-- A sequence with a fixed launch plan and a selected driver at each sufficiently fine mesh. -/
structure UnitRuns (s : SoundChoice m models) (U : Flow) (t b k : ℝ)
    (p : Sampling.Plan m.F (U t)) where
  R : ℕ → OneStep.Run
  row : ℕ → ℝ → RunInput.Row
  drawing : Drawings G base m.F U t R (UnitRuns.error m p) b k s.c₁
    (closedBall base s.scale.D.p.d) (2*s.scale.D.p.d) s.scale.D.p.L s.scale.C
  mesh : drawing.mesh = p
  close : ∀ x, U t x ∈ closedBall base s.scale.launchBall
  cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t
  grid : 2*b + (2*k+b^2) ≤ s.scale.Δ
  selected : ∀ᶠ n in atTop, ∃ d : Cycle.Driver m p n,
    UnitRuns.Matches s d t (R n) (row n) (drawing.diagram n)

namespace UnitRuns

variable {p : Sampling.Plan m.F (U t)}

/-- No driver is needed at coarse indices. The constant-in-time run still has
the prescribed initial sample, so the full sequence has the initial L¹ limit. -/
theorem ofPlan (s : SoundChoice m models)
    (cost : (s.scale.c+2) * max m.J m.K ≤ s.scale.H)
    (strict : s.scale.c + m.J < s.scale.C) (p : Sampling.Plan m.F (U t))
    (close : ∀ x, U t x ∈ closedBall base s.scale.launchBall)
    (hb : 0 < b) (hk : 0 ≤ k) (grid : 2*b + (2*k+b^2) ≤ s.scale.Δ)
    (cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t) :
    Nonempty (UnitRuns s U t b k p) := by
  classical
  have scale := (s.cycle_caps hb hk grid).1
  let good (n : ℕ) := ∃ d : Cycle.Driver m p n, Chosen s d
  have fine : ∀ᶠ n in atTop, good n := by
    filter_upwards [s.scale.unit cost strict p close scale s.constants.gain cap.1 cap.2 grid]
      with n hn
    obtain ⟨θ,hθ,ready⟩ := hn
    obtain ⟨d,box,speed,_,gap,radius,errors,_⟩ := ready θ hθ le_rfl
    exact ⟨d,box,speed,radius,gap,errors⟩
  let R (n : ℕ) : OneStep.Run := if h : good n then h.choose.endState.physicalRun t
    else ⟨0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => p.sample n⟩
  let row (n : ℕ) : ℝ → RunInput.Row := if h : good n then h.choose.endState.physicalRows t models
    else fun _ => ⟨0,Fin.elim0,Fin.elim0⟩
  let diagram (n : ℕ) := if h : good n then h.choose.endState.tracks.diagram
    else p.initialDiagram n (p.η n)
  have selected : ∀ᶠ n in atTop, ∃ d : Cycle.Driver m p n,
      Matches s d t (R n) (row n) (diagram n) := by
    filter_upwards [fine] with n hn
    exact ⟨hn.choose,hn.choose_spec,dite_eq_left hn,dite_eq_left hn,dite_eq_left hn⟩
  have start (n : ℕ) : (R n).profile t = p.sample n := by
    unfold R
    split
    · exact Cycle.Driver.End.physicalRun_start _ _
    · rfl
  refine ⟨⟨R,row,⟨m,rfl,s.scale.D.p,rfl,rfl,rfl,scale,s.constants,vanish p,p,
    Eventually.of_forall (fun n => (envelope p n).1),start,diagram,?_⟩,rfl,
    close,cap,grid,selected⟩⟩
  filter_upwards [selected] with n hn
  obtain ⟨d,hd⟩ := hn
  exact hd.projection

/-- The gas solver supplies a plan with its own sampling coefficient.
The accuracy is at most one even on the coarse initial segment. -/
theorem ofBV (s : SoundChoice m models)
    (cost : (s.scale.c+2) * max m.J m.K ≤ s.scale.H)
    (strict : s.scale.c + m.J < s.scale.C)
    (bv : PeriodBV (U t)) (close : ∀ x, U t x ∈ closedBall base s.scale.launchBall)
    (hb : 0 < b) (hk : 0 ≤ k) (grid : 2*b + (2*k+b^2) ≤ s.scale.Δ)
    (cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t) :
    ∃ p : Sampling.Plan m.F (U t), p.coeff = 2*m.L*m.K^2 ∧
      (∀ n, p.η n ≤ 1) ∧ Nonempty (UnitRuns s U t b k p) := by
  have inside : s.scale.launchBall ≤ m.radius :=
    (launch_le s).trans (((s.region.trans (min_le_left _ _)).trans
      (min_le_right _ _)).trans m.frozenBox.inside)
  let η (n : ℕ) := 1 / ((n:ℝ)+1)
  have pos (n : ℕ) : 0 < η n := by unfold η; positivity
  have lim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p,mesh,_,coeff,_⟩ := m.sampling_sequence bv
    (fun x => closedBall_subset_closedBall inside (close x)) pos lim
    (bad := ∅) (measure_empty)
  refine ⟨p,coeff,?_,ofPlan s cost strict p close hb hk grid cap⟩
  intro n
  rw [mesh]
  exact (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))

/-- The boosted physical choice discharges both numerical conditions before
the plan or the threshold is chosen. -/
theorem chosen (m : GasSolver G base) (models : LineModels L) :
    let s := (SoundChoice.choose m models).boost
    PeriodBV (U t) → (∀ x, U t x ∈ closedBall base s.scale.launchBall) →
    0 < b → 0 ≤ k → 2*b + (2*k+b^2) ≤ s.scale.Δ →
    WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t →
    ∃ p : Sampling.Plan m.F (U t), p.coeff = 2*m.L*m.K^2 ∧
      (∀ n, p.η n ≤ 1) ∧ Nonempty (UnitRuns s U t b k p) :=
  ofBV (SoundChoice.choose m models).boost (SoundChoice.choose m models).scale.boost_cost
    (SoundChoice.choose_margin m models)

/-- The data available at the launch of a short history. -/
theorem ofLaunch {line : LineInput G base} {fans : LineModels line.toLineSolver}
    (s : SoundChoice m fans) (cost : (s.scale.c+2) * max m.J m.K ≤ s.scale.H)
    (strict : s.scale.c + m.J < s.scale.C)
    (launch : JointChoice.Launch s U t) (size : JointChoice.Physical s b k)
    (cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t) :
    ∃ p : Sampling.Plan m.F (U t), p.coeff = 2*m.L*m.K^2 ∧
      (∀ n, p.η n ≤ 1) ∧ Nonempty (UnitRuns s U t b k p) :=
  ofBV s cost strict launch.small.1
    (fun x => mem_closedBall.mpr ((launch.small.2.1 x).trans (min_le_left _ _)))
    size.scale.pos size.scale.nonneg size.grid cap

variable (h : UnitRuns s U t b k p)

theorem start (n : ℕ) : (h.R n).profile t = p.sample n := by
  rw [h.drawing.start,h.mesh]

theorem initial :
    Tendsto (fun n => FrontConvergence.gap 0 1 ((h.R n).profile t) (U t)) atTop (𝓝 0) :=
  h.drawing.runs.initial

theorem bounded : OneStep.Bounded h.R b k :=
  h.drawing.runs.labels.bounded h.cap.1 h.cap.2

/-- Retain the specific driver used to certify each path and its exceptional times. -/
theorem paths (bound : OneStep.Bounded h.R b k) :
    ∀ᶠ n in atTop, ∃ d : Cycle.Driver m p n,
      Matches s d t (h.R n) (h.row n) (h.drawing.diagram n) ∧
      ∃ w : PhysicalPath models (h.R n) (h.row n) t s.scale.C (error m p n),
        w.Fits m.frozenBox.chart ∧ w.m = m ∧ w.region = closedBall base s.scale.R ∧
        w.speed = s.scale.c ∧ w.δ = p.η n ∧ w.events = d.endState.ticketTimes.image (t + ·) := by
  filter_upwards [h.selected,bound,line_cap s p h.drawing.scale.nonneg h.grid]
    with n hn stage cap
  obtain ⟨d,hd⟩ := hn
  exact ⟨d,hd,hd.physical h.close stage cap⟩

theorem physical (bound : OneStep.Bounded h.R b k) :
    ∀ᶠ n in atTop, ∃ w : PhysicalPath models (h.R n) (h.row n) t s.scale.C (error m p n),
      w.Fits m.frozenBox.chart := by
  filter_upwards [h.paths bound] with n hn
  obtain ⟨_,_,w,fit,_⟩ := hn
  exact ⟨w,fit⟩

/-- A common full-measure set of observations avoids all ticket groups,
including mixed crossings, for each of the selected drivers. -/
theorem ordinary :
    ∀ᵐ v : ℝ, v ∈ Icc t (t+1) → ∀ᶠ n in atTop, ∃ d : Cycle.Driver m p n,
      Matches s d t (h.R n) (h.row n) (h.drawing.diagram n) ∧ d.endState.OrdinaryTime (v-t) := by
  let good (n : ℕ) := ∃ d : Cycle.Driver m p n,
    Matches s d t (h.R n) (h.row n) (h.drawing.diagram n)
  have avoid : ∀ᵐ v : ℝ, ∀ n, ∀ hn : good n,
      v ∈ Icc t (t+1) → hn.choose.endState.OrdinaryTime (v-t) := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro hn
    exact (ae_restrict_iff' measurableSet_Icc).mp (hn.choose.endState.ae_ordinaryTime t)
  filter_upwards [avoid] with v clear
  intro hv
  filter_upwards [h.selected] with n hn
  exact ⟨hn.choose,hn.choose_spec,clear n hn hv⟩

/-- The speed floor is the one fixed before choosing the mesh. -/
theorem flights (_bound : OneStep.Bounded h.R b k) :
    ∃ v > (0:ℝ), ∀ᶠ n in atTop,
      PassageWindow.Flights (h.drawing.diagram n) (h.R n).last t v s.scale.C (h.row n) := by
  refine ⟨s.scale.γ,s.scale.gap,?_⟩
  filter_upwards [h.selected] with n hn
  obtain ⟨d,hd⟩ := hn
  have large : d.A.c + m.J ≤ s.scale.C := by rw [hd.speed]; exact s.scale.relative
  rw [hd.scene,hd.run,hd.rows,← hd.gap]
  exact d.endState.flights models.models models.cone t large

end UnitRuns
end PeriodicEuler
end
end
