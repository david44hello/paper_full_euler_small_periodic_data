-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TerminalFamily
public import PeriodicEuler.PhysicalReading

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace SelectedFrames
open Localize JointChoice UnitRuns
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}
    {L : LineInput G base} {fans : LineModels L.toLineSolver}

/-- Remaining finite tests. Each driver, its time grid and its pair
of lifts have already been chosen. The first two tests concern single
strips and disjoint layouts. The third concerns the placement of the
maximal point strips in the source budget and the marked crossings. -/
structure OnMeshes (s : SoundChoice m fans) : Prop where
  acoustic : ∀ {U : Flow} {t e b k : ℝ} (h : Full s U t b k) (n : ℕ)
    (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop), (∀ x, good x → p.clear w x) →
      ∃ R, Nonempty (p.Strips w good R)
  layouts : ∀ {U : Flow} {t e b k B : ℝ} (h : Full s U t b k) (n : ℕ)
    (p : h.EndPoint n e) (ready : (plan s).Ready B b k), e ∈ Ioo t (t+(plan s).θ B) →
    ∀ (z : Bool) (good : ℝ → Prop) (clear : ∀ x, good x → p.clear (!z) x),
      ∃ R, ∃ a : p.Strips (!z) good R, Nonempty (Columns ready (a.reading clear))
  traces : ∀ {U : Flow} {t b k B : ℝ} (f : Full s U t b k)
    (ready : (plan s).Ready B b k) (n : ℕ), Nonempty (f.Trace ready.basic n)

theorem OnMeshes.sections {s : SoundChoice m fans} (h : OnMeshes s) : LocalSections s := by
  refine ⟨?_,?_,fun f ready n => ⟨((h.traces f ready n).some.read)⟩⟩
  · intro U t e b k f n p w good clear
    obtain ⟨R,⟨a⟩⟩ := h.acoustic f n p w good clear
    exact ⟨a.reading clear⟩
  intro U t e b k B f n p ready near z good clear
  obtain ⟨R,a,cols⟩ := h.layouts f n p ready near z good clear
  exact ⟨a.reading clear,cols⟩

def MeshConstruction (gas : G.Regular base) (line : LineTheory G base) : Prop :=
  ∃ r₁ > (0:ℝ), ∀ r (hr : 0 < r), r ≤ r₁ → r ≤ gas.solver.frozenBox.radius →
    OnMeshes (SoundChoice.choose gas.solver (line.fans r hr)).boost

theorem MeshConstruction.localSteps {gas : G.Regular base} {line : LineTheory G base}
    (h : MeshConstruction gas line) : LocalConstruction gas line := by
  obtain ⟨r,pos,supply⟩ := h
  exact ⟨r,pos,fun u hu le box => (supply u hu le box).sections⟩

end SelectedFrames

variable {G : Gas} {base : State}

/-- All four global results for one maximal solution from the remaining
finite geometric tests, the line solver and the BV slicing input. -/
theorem periodic_from_meshes (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (localSteps : SelectedFrames.MeshConstruction gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ :=
  periodic_from_finite_sections gas line slice localSteps.localSteps

end PeriodicEuler
end
end
