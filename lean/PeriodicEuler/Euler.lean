-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

def GlobalClaim (G : Gas) (base : State) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ δ : ℝ, δ ≤ d →
    ∀ u : Profile, Small base u δ → ∃ U : Flow, GlobalBound G u U (C * δ)

theorem CombinedClaim.global {G : Gas} {base : State} (h : CombinedClaim G base) :
    GlobalClaim G base := by
  obtain ⟨d,C,hd,hC,h⟩ := h
  refine ⟨d,C,hd,hC,fun δ hδ u hu => ?_⟩
  obtain ⟨U,hU,_⟩ := h δ hδ u hu
  exact ⟨U,hU⟩

end PeriodicEuler
end
end
