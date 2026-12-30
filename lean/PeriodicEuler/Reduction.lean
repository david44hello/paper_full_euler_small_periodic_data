-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Thermodynamics
public import PeriodicEuler.Uniform
public import PeriodicEuler.Slices

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
namespace PeriodicEuler

/-- A single periodic approximation problem, before the thermodynamic
estimates and the comparison between velocity increments and wave mass. -/
structure Representation (G : Gas) (base : State) (p : Uniform) (δ : ℝ)
    (u : Profile) (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) where
  data : U 0 = u
  init : WaveBounds (soundMass W) K (p.L * δ) (p.L * δ) 0
  contact : ∀ t ≥ 0, 0 ≤ K t
  continuity : (∀ t ≥ 0, PeriodBV (U t)) → RightL1 U
  localTheory : OneStep.LocalTheory G U (soundMass W) K base p.R p.c₁
  domain : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ p.domain
  waves : ∀ b l T, Sound.WaveInputs G U (soundMass W) K p.M p.ρ b l T
  slices : Slices G U W K p
  fronts : FrontWindows G U W K p

variable {G : Gas} {base : State} {p : Uniform} {δ : ℝ} {u : Profile}
  {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ}

def Representation.construction (h : Representation G base p δ u U W K)
    (hu : ∀ x, u x ∈ p.domain) {H : ℝ} (law : Budget.EntropyLaw G (Budget.conservedMean G u) H)
    (avail : p.domain ⊆ law.domain) (cost : H * (p.chart * (2*h.slices.B+1))^2 ≤ p.D) :
    Construction G base p δ u U W K := by
  have eq := h.data
  subst u
  exact ⟨h.data,h.init,h.contact,hu,h.continuity,h.localTheory,h.waves,
    h.slices.stateEstimates law avail cost h.domain,h.fronts,h.slices.velocity_charge⟩

theorem Small.mono {d : ℝ} (h : Small base u δ) (hd : δ ≤ d) : Small base u d :=
  ⟨h.1,fun x => (h.2.1 x).trans hd,h.2.2.weaken hd⟩

/-- The remaining front and wave construction for Theorem 1.1. The
neighbourhood and the two thermodynamic constants are fixed before the
threshold for the initial data and before the solution is chosen. -/
def FrontConstruction (G : Gas) (base : State) : Prop :=
  ∀ d L H : ℝ, 0 < d → 0 < L → 0 < H → ChartBounds G (closedBall base d) L →
    ∃ p : Uniform, p.domain ⊆ closedBall base d ∧ closedBall base p.d₀ ⊆ p.domain ∧
      p.chart = L ∧ p.d₀ ≤ d ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ p.d₀ → ∀ u, Small base u δ →
        ∃ U W K, ∃ h : Representation G base p δ u U W K,
          H * (L * (2*h.slices.B+1))^2 ≤ p.D

/-- Theorem 1.1 under the remaining front construction. This is a
conditional result. No hypothesis on the entropy tangent or the
quadratic remainder is needed beyond the regular gas law. -/
theorem periodic_euler {G : Gas} {base : State} (hG : G.Regular base)
    (h : FrontConstruction G base) : CombinedClaim G base := by
  obtain ⟨d,hd,L,H,hc,hH,law⟩ := hG.exists_entropyLaw_of_small
  obtain ⟨p,hsub,hinit,hL,hd₀,build⟩ := h d L H hd hc.positive hH hc
  have hbase := hinit (mem_closedBall_self p.initial.le)
  have hp : ChartBounds G p.domain p.chart := by
    rw [hL]
    exact ⟨hc.positive, fun x hx y hy => hc.forward x (hsub hx) y (hsub hy),
      fun x hx y hy => hc.backward x (hsub hx) y (hsub hy)⟩
  refine combined_from_trajectories hG hp hbase ?_
  intro δ hpos hδ u hu
  obtain ⟨U,W,K,ht,hcost⟩ := build δ hpos hδ u hu
  obtain ⟨l,hl⟩ := law u (hu.mono (hδ.trans hd₀))
  have hm (x : ℝ) : u x ∈ p.domain := hinit (mem_closedBall.mpr ((hu.2.1 x).trans hδ))
  exact ⟨U,W,K,(ht.construction hm l (hsub.trans hl) (by rw [hL]; exact hcost)).trajectory
    hp hu⟩

end PeriodicEuler
end
end
