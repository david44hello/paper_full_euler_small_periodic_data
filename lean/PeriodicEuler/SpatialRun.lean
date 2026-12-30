-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTracks
public import PeriodicEuler.InitialFans
public import PeriodicEuler.ContactRoster

@[expose] public section
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace PeriodicEuler
open PrefixLink.CrossingGeometry
open Family

variable {G : Gas} {base : State} {F : RiemannSolver} {u : Profile}
  {m : GasSolver G base} {p : PhysicalEvents.Box m} {d : Diagram} {r : OneStep.Run}
  {b l c C : ℝ}

/-- One spatial history at a fixed accuracy. Each event in a controlled
prefix is specified by its three incoming states and the branch used.
The stationary paths are the ones later used to read the contact changes. -/
structure SpatialRun (p : PhysicalEvents.Box m) (d : Diagram) (r : OneStep.Run)
    (C b l : ℝ) : Prop where
  layout : d.Layout r.last
  reads : d.Reads r
  events : Nonempty (BinaryChoice.Log p d r.last)
  stationary : ∀ i < r.last, ∀ f ∈ d.paths i contact,
    ∀ t ∈ Icc (0:ℝ) (d.dt i), f.x t = f.x 0
  speeds : ∀ i < r.last, 0 < d.dt i →
    (∀ j ≤ i, r.Fits (3*b) (3*l+2*b^2) j) →
    ∃ v > 0, d.Motion v C i

namespace SpatialRun

variable (h : SpatialRun p d r C b l)

include h in
theorem labels : ∀ i < r.last, d.Labels i := h.events.some.labels

include h in
theorem execution : d.Execution r (closedBall base p.d) (2*p.d) p.L C b l := by
  refine ⟨h.layout,h.reads,h.labels,?_,?_⟩
  · exact fun i hi _ => h.events.some.resolution i hi
  exact h.speeds

include h in
theorem fixed : ContactRoster.Fixed d r.last := by
  intro i hi f hf
  exact h.stationary i hi f hf _ ⟨sub_nonneg.mpr (h.layout.forward i hi),le_rfl⟩

def contacts (h : SpatialRun p d r C b l) {a z : RunInput.Row} {t : ℝ}
    (first : Crossings.Same (d.stage 0 contact) (ContactRoster.contacts a))
    (last : Crossings.Same (d.stage (r.stage t) contact) (ContactRoster.contacts z)) :
    Drift.Contacts d.history a z (r.stage t) :=
  ContactRoster.history h.layout h.fixed h.labels (Nat.le_of_lt_succ (r.stage t).isLt)
    first last

end SpatialRun

/-- The selected execution fixes the launch, the complete chronology
and all spliced rows. Tracks describe its intervening free flights.
The observation convention and the two masses are computed from those
same rows, even when a group ends at the right endpoint. -/
structure Projection (p : PhysicalEvents.Box m) (plan : Sampling.Plan m.F u) (j : ℕ)
    (d : Diagram) (r : OneStep.Run) (s C : ℝ) where
  driver : Cycle.Driver m plan j
  box : driver.A.D.p = p
  scene : driver.endState.tracks.diagram = d
  large : driver.A.c + m.J ≤ C
  run : d.runAt driver.endState.data.size s r.profile = r

namespace Projection
variable {plan : Sampling.Plan m.F u} {j : ℕ} {s : ℝ} (h : Projection p plan j d r s C)

/-- A general constructor after reading the paths in the chosen log.
In particular there is no new choice of a terminal book. -/
def ofDriver (a : Cycle.Driver m plan j) (s : ℝ) (U : Flow)
    (large : a.A.c + m.J ≤ C) :
    Projection a.A.D.p plan j a.endState.tracks.diagram
      (a.endState.tracks.diagram.runAt a.endState.data.size s U) s C :=
  ⟨a,rfl,rfl,large,rfl⟩

include h

theorem last : h.driver.endState.data.size = r.last :=
  congrArg OneStep.Run.last h.run

theorem reads : d.Reads r :=
  h.run ▸ d.reads_toRun _ _ _

theorem layout : d.Layout r.last := by
  rw [← h.scene,← h.last]
  exact h.driver.endState.tracks.layout

theorem time (t : ℝ) (i : ℕ) (hi : i < r.last) :
    i < (r.stage t).val ↔ s+d.time (i+1) ≤ t := by
  have eq : (d.observe r.last s t).val = (r.stage t).val := by
    exact (congrArg (fun k => (d.observe k s t).val) h.last.symm).trans
      (congrArg (fun z : OneStep.Run => (z.stage t).val) h.run)
  rw [← eq]
  exact h.layout.observe s t hi

theorem stationary : ∀ i < r.last, ∀ f ∈ d.paths i contact,
    ∀ t ∈ Icc (0:ℝ) (d.dt i), f.x t = f.x 0 := by
  rw [← h.scene,← h.last]
  exact fun _ hi _ hf => h.driver.endState.tracks.stationary hi hf

theorem travel : PassageCap.Travel d r.last C := by
  rw [← h.scene,← h.last]
  exact h.driver.endState.tracks.travel h.large

theorem geometry : SpatialRun p d r C b l := by
  refine ⟨h.layout,h.reads,?_,h.stationary,?_⟩
  · have result : Nonempty (BinaryChoice.Log h.driver.A.D.p h.driver.endState.tracks.diagram
        h.driver.endState.data.size) := ⟨h.driver.endState.tracks.log⟩
    rwa [h.scene,h.last,h.box] at result
  intro i hi _ _
  refine ⟨h.driver.γ,h.driver.margin.pos,?_⟩
  have move := h.driver.endState.tracks.motion h.large (hi.trans_eq h.last.symm)
  rwa [h.scene] at move

theorem clock : r.last = h.driver.endState.encounters.length ∧
    ∀ i, ∀ hi : i < h.driver.endState.encounters.length,
      d.point i = (h.driver.endState.encounters.get ⟨i,hi⟩).point ∧
      d.event i = (h.driver.endState.pair ⟨i,hi⟩).choose h.driver.A.θ := by
  refine ⟨h.last.symm,?_⟩
  intro i hi
  have hit := h.driver.endState.tracks.clock hi
  rw [h.scene] at hit
  exact ⟨hit.1,hit.2.1⟩

theorem packets (i : ℕ) (hi : i < h.driver.endState.encounters.length) :
    let e := h.driver.endState.encounters.get ⟨i,hi⟩
    d.primaryFast i = (h.driver.endState.pair ⟨i,hi⟩).fast ∧
    ∀ k, d.output i k = ↑(Cycle.Physical.family e.packet e.names k) := by
  have hit := h.driver.endState.tracks.clock hi
  rw [h.scene] at hit
  exact hit.2.2

theorem start {Q : Sampling.Plan F u} (eq : m.F = F) (same : plan = eq.symm ▸ Q) :
    ∃ ε > 0, ∀ a, Crossings.Same (d.stage 0 a) (Q.initialStage j ε a) := by
  subst F
  subst plan
  refine ⟨Q.η j,(Q.grid j).grid.positive,?_⟩
  intro a
  rw [← h.scene, h.driver.endState.tracks.start]
  exact List.Perm.refl _

end Projection

/-- Data that can vary with the accuracy. Each approximation has
one diagram, even when different rows are observed at different times. -/
structure Drawings (G : Gas) (base : State) (F : RiemannSolver) (U : Flow) (s : ℝ)
    (R : ℕ → OneStep.Run) (err : ℕ → ℝ) (b l c : ℝ) (Ω : Set State) (δ chart C : ℝ) where
  model : GasSolver G base
  same : model.F = F
  rule : PhysicalEvents.Box model
  region : Ω = closedBall base rule.d
  interval : δ = 2*rule.d
  coefficient : chart = rule.L
  scale : OneStep.Scale b l c
  constants : PrefixLink.Constants chart δ C c
  vanish : Tendsto err atTop (𝓝 0)
  mesh : Sampling.Plan F (U s)
  envelope : ∀ᶠ n in atTop, PrefixLink.samplingError mesh.W mesh.coeff (mesh.η n) ≤ err n
  start : ∀ n, (R n).profile s = mesh.sample n
  diagram : ℕ → Diagram
  produced : ∀ᶠ n in atTop, Nonempty
    (Projection rule (same.symm ▸ mesh) n (diagram n) (R n) s C)

namespace Drawings

variable {U : Flow} {s : ℝ} {R : ℕ → OneStep.Run} {err : ℕ → ℝ}
  {Ω : Set State} {δ chart : ℝ}
  (h : Drawings G base F U s R err b l c Ω δ chart C)

theorem geometry : ∀ᶠ n in atTop, SpatialRun h.rule (h.diagram n) (R n) C b l :=
  h.produced.mono fun _ hn => hn.some.geometry

theorem fans : ∀ᶠ n in atTop, ∃ ε > 0, ∀ a,
    Crossings.Same ((h.diagram n).stage 0 a) (h.mesh.initialStage n ε a) :=
  h.produced.mono fun _ hn => hn.some.start h.same rfl

theorem execution {n : ℕ} (run : SpatialRun h.rule (h.diagram n) (R n) C b l) :
    (h.diagram n).Execution (R n) Ω δ chart C b l := by
  have eq : (Ω,δ,chart) = (closedBall base h.rule.d,2*h.rule.d,h.rule.L) :=
    Prod.ext h.region (Prod.ext h.interval h.coefficient)
  exact (congrArg (fun v => (h.diagram n).Execution (R n) v.1 v.2.1 v.2.2 C b l)
    eq).mpr run.execution

def runs : Executions F U s R err b l c Ω δ chart C where
  scale := h.scale
  constants := h.constants
  vanish := h.vanish
  mesh := h.mesh
  envelope := h.envelope
  start := h.start
  events := by
    filter_upwards [h.geometry,h.fans] with n geo fans
    obtain ⟨ε,he,e⟩ := fans
    refine ⟨h.diagram n,h.execution geo,⟨h.mesh.fansOfRosters n he ?_ ?_⟩⟩
    · exact congrArg₂ (· + ·) (roster_same (e fast)) (roster_same (e slow))
    · exact roster_same (e contact)

end Drawings
end PeriodicEuler
end
end
