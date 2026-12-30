-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortComparison
public import PeriodicEuler.ShortIntervals
public import PeriodicEuler.ShortTerminals
public import PeriodicEuler.ShortFamilies

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice
set_option autoImplicit false

variable {G : Gas} {base : State}

namespace SelectedFrames
open UnitRuns

/-- The run is chosen before the observation. Both endpoint directions,
all terminal strips and their competitors use the same scale, upper
mass bound and sampling mesh. -/
theorem families {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} (s : SoundChoice m fans) : Families s := by
  constructor
  · intro U t e b k B h n p ready near z
    let o : h.Observation ready.basic n := ⟨e,p,near⟩
    exact ⟨Full.ShortLabel.data h ready.basic n,o.interval_tags,Full.ShortLabel.allocate h ready.basic n z⟩
  intro U t b k B h ready n
  exact ⟨Full.ShortLabel.data h ready.basic n,h.terminal_assignments ready.basic n⟩

theorem short_families (gas : G.Regular base) (line : LineTheory G base) : ShortFamilies gas line :=
  ⟨1,zero_lt_one,fun _ _ _ _ => families _⟩

end SelectedFrames

/-- All finite tests, including the uniform initial neighbourhood in
the cluster argument, for the prescribed local line and BV inputs. -/
theorem finite_construction (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) : FiniteConstruction gas line :=
  finiteConstruction ((SelectedFrames.short_families gas line).sources.mesh.localSteps.joint slice)

/-- Theorems 1.1, 4.1, 5.4 and 5.5 and Corollary 4.2 with a single
choice of the line solver before the cluster threshold. -/
theorem periodic_data (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ :=
  periodic_common_trajectory gas line slice (finite_construction gas line slice)

/-- Global existence and the large-time conclusions with the gas, line
and general slicing hypotheses made explicit. -/
theorem periodic_existence (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) : CombinedClaim G base :=
  full_euler_periodic gas line slice (finite_construction gas line slice)

end PeriodicEuler
end
end
