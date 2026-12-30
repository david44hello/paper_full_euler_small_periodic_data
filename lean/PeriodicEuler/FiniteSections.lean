-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SelectedWindow

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
set_option autoImplicit false

namespace SelectedFrames
open JointChoice UnitRuns

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {u : Profile} {S : Set ℝ} {b k x B T r d A H : ℝ}

/-- One short family on a single mesh. The countable choice across
meshes and the global selection of ordinary endpoints are separate. -/
def HistoriesAt (s : SoundChoice m fans) : Prop :=
  ∀ {U : Flow} {t b k B : ℝ} (f : Full s U t b k)
    (ready : (plan s).Ready B b k) (n : ℕ), Nonempty (f.Reading ready.basic n)

structure LocalSections (s : SoundChoice m fans) : Prop where
  frames : Frames s
  windows : Windows s
  histories : HistoriesAt s

theorem window (m : GasSolver G base) (line : LineTheory G base)
    {hr : 0 < r} {q : Scheme (line.solver r hr) d A H}
    (slice : CylinderSlicing) (mx : MaximalFlow (line.solver r hr) u U S)
    (box : r ≤ m.frozenBox.radius) (eq : q.solver = m.F)
    (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c) (hT : 0 < T) :
    let s := (SoundChoice.choose m (line.fans r hr)).boost
    Windows s → Physical s b k → (plan s).Ready q.p.B b k →
    WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b k x →
    (∀ t ∈ Icc (0:ℝ) T, WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b k (x+t) →
      Launch s U (x+t)) → ∀ g : Graphs G U q.p.domain x T,
      WindowAssembly.Models (g.window (p := q.p.toParameters) (m.working box eq dom hc))
        b k ((plan s).θ q.p.B) ((plan s).long q.p.B) s.coeff := by
  intro s windows size ready start launch g
  rw [ShiftLaunch.models_iff box eq dom hc g]
  have states : LineRange (line.solver r hr) q.p.domain := by
    rw [dom]
    exact line.confined r hr
  have origin : Launch s U x := by
    have atZero := launch 0 (left_mem_Icc.mpr hT.le)
    rw [add_zero] at atZero
    exact atZero start
  obtain ⟨K,hK,law⟩ := line.error r hr
  let W := g.window (p := q.p.toParameters) (m.working box rfl dom hc)
  let P := admissible (b := b) (k := k) W
  have supply (t : ℝ) (ht : P t) :
      ∃ a : ShiftLaunch s (shift U x) t b k r,
        Nonempty (Retained s (shift U x) t b k a.input.R a.input.row a.input.C) := by
    have cap := ht.2.2.1
    have init := launch t ht.1 (by rw [eq]; exact cap)
    exact shift_full m (line.fans r hr) ⟨K,hK,law⟩
      (init.shiftReady origin ht.1.1 mx (line.bounds r hr) slice states box eq dom hc) size cap
  choose selected hsel using supply
  let family : Starts s (shift U x) m.F b k s.c₁ P :=
    ⟨fun t ht => (selected t ht).input,fun t ht => (hsel t ht).some⟩
  exact models W ready windows family

/-- No assumption about a maximal trajectory, a common restart
neighbourhood, a choice of subsequence, or simultaneous realization
over infinitely many time windows occurs in the finite tests. -/
def LocalConstruction (gas : G.Regular base) (line : LineTheory G base) : Prop :=
  ∃ r₁ > (0:ℝ), ∀ r (hr : 0 < r), r ≤ r₁ → r ≤ gas.solver.frozenBox.radius →
    LocalSections (SoundChoice.choose gas.solver (line.fans r hr)).boost

theorem LocalConstruction.joint {gas : G.Regular base} {line : LineTheory G base}
    (a : LocalConstruction gas line) (slice : CylinderSlicing) : Constructions gas line := by
  obtain ⟨r₁,pos,data⟩ := a
  refine ⟨r₁,pos,?_⟩
  intro r hr le box
  let m := gas.solver
  let s := (SoundChoice.choose m (line.fans r hr)).boost
  have all := data r hr le box
  refine ⟨r,hr,?_⟩
  intro u _ U S mx d A H q _ _ eq dom hc gain _ _ room
  obtain ⟨track⟩ := draw_full m (line.fans r hr) box eq dom hc gain room U
  refine ⟨⟨track.draw,?_,?_,?_⟩⟩
  · intro b k T _ _ _ _
    exact pairs track eq all.frames
  · intro x b k T _ phys ready _ hT _ start _ launch
    exact window m line slice mx box eq dom hc hT all.windows phys ready start launch
  intro x y b k _ _ size ready launch cap
  obtain ⟨f⟩ := Full.shifted m (line.fans r hr) U x y b k launch size cap
  exact f.histories ready.basic (all.histories f ready)

end SelectedFrames

variable {G : Gas} {base : State}

/-- Joint conclusion on one maximal solution, reduced to ordinary
line and BV inputs and the per-mesh geometric work of Sections 3–4. -/
theorem periodic_from_finite_sections (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (localSteps : SelectedFrames.LocalConstruction gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ :=
  periodic_common_trajectory gas line slice (JointChoice.finiteConstruction (localSteps.joint slice))

end PeriodicEuler
end
end
