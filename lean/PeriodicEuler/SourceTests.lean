-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ActualSlots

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

/-- The interval construction is available for each mesh before
imposing the short horizon or a disjointness condition. -/
theorem acoustic_reading (s : SoundChoice m fans) {U : Flow} {t e b k : ℝ}
    (h : Full s U t b k) (n : ℕ) (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop)
    (clear : ∀ x, good x → p.clear w x) :
    Nonempty (Reading p w good) :=
  ⟨(p.acousticStrips w good clear).reading clear⟩

/-- The short family hypotheses. Both refer to finite source tests on
the sampled driver. The individual interval estimates and all marked
routes through mixed and simultaneous edits have already been proved. -/
structure SourceTests (s : SoundChoice m fans) : Prop where
  layouts : ∀ {U : Flow} {t e b k B : ℝ} (h : Full s U t b k) (n : ℕ)
    (p : h.EndPoint n e) (ready : (plan s).Ready B b k), e ∈ Ioo t (t+(plan s).θ B) →
    ∀ (z : Bool) (good : ℝ → Prop) (clear : ∀ x, good x → p.clear (!z) x),
      Nonempty (Columns ready ((p.acousticStrips (!z) good clear).reading clear))
  terminals : ∀ {U : Flow} {t b k B : ℝ} (h : Full s U t b k)
    (ready : (plan s).Ready B b k) (n : ℕ), Nonempty (h.Trace ready.basic n)

theorem SourceTests.meshes {s : SoundChoice m fans} (a : SourceTests s) : OnMeshes s :=
  ⟨fun _ _ p w good clear => ⟨_,⟨p.acousticStrips w good clear⟩⟩,
    fun h n p ready near z good clear => ⟨_,p.acousticStrips (!z) good clear,
      a.layouts h n p ready near z good clear⟩,a.terminals⟩

def SourceConstruction (gas : G.Regular base) (line : LineTheory G base) : Prop :=
  ∃ r₁ > (0:ℝ), ∀ r (hr : 0 < r), r ≤ r₁ → r ≤ gas.solver.frozenBox.radius →
    SourceTests (SoundChoice.choose gas.solver (line.fans r hr)).boost

theorem SourceConstruction.mesh {gas : G.Regular base} {line : LineTheory G base}
    (a : SourceConstruction gas line) : MeshConstruction gas line := by
  obtain ⟨r,pos,test⟩ := a
  exact ⟨r,pos,fun u hu small box => (test u hu small box).meshes⟩

end SelectedFrames

variable {G : Gas} {base : State}

/-- Global existence, entropy payment for clusters, summability and
large-time behaviour on the same solution, from finite source data
and the stated line and BV hypotheses. -/
theorem periodic_from_sources (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (sources : SelectedFrames.SourceConstruction gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ :=
  periodic_from_meshes gas line slice sources.mesh

end PeriodicEuler
end
end
