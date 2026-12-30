-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Window
public import PeriodicEuler.Charts

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

/-- A single finite-window hypothesis covers both the original time
interval and every restart. Time zero here is the translated initial time. -/
def FrontWindows (G : Gas) (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Uniform) : Prop :=
  ∀ s a k T : ℝ, 0 ≤ s → 0 ≤ a → 0 ≤ k → a + k ≤ p.r → 0 < T →
    (∀ t ∈ Icc 0 T, RegularTime G U (s+t)) →
    WaveBounds (soundMass W) K a k s →
    (∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass W) K a k (s+t)) →
    Nonempty (FrontData (shift U s) (shift W s) (shift K s) p.toParameters a k T)

/-- These inputs still require construction for an arbitrary gas and datum. -/
structure Construction (G : Gas) (base : State) (p : Uniform) (δ : ℝ) (u : Profile)
    (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) where
  data : U 0 = u
  init : WaveBounds (soundMass W) K (p.L * δ) (p.L * δ) 0
  contact : ∀ t ≥ 0, 0 ≤ K t
  validInitial : ∀ x, u x ∈ p.domain
  continuity : (∀ t ≥ 0, PeriodBV (U t)) → RightL1 U
  localTheory : OneStep.LocalTheory G U (soundMass W) K base p.R p.c₁
  waves : ∀ b l T, Sound.WaveInputs G U (soundMass W) K p.M p.ρ b l T
  states : StateEstimates G U W K p
  fronts : FrontWindows G U W K p
  velocityCharge : EntropySolution G u U → VelocityCharge U W

variable {G : Gas} {base : State} {p : Uniform} {δ : ℝ} {u : Profile}
  {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ}

theorem Construction.initial_segment (h : Construction G base p δ u U W K)
    (hc : ChartBounds G p.domain p.chart) (hu : Small base u δ)
    (b l T : ℝ) (hb : 0 < b) (hl : 0 ≤ l) (hr : b+l ≤ p.r) (hT : 0 < T)
    (run : Controlled G U (soundMass W) K b l T) :
    Nonempty (Segment G U W K p.toParameters δ b l T) := by
  have valid : ∀ t ∈ Icc 0 T, RegularTime G U (0+t) := by simpa using run.valid
  have bound : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass W) K b l (0+t) := by
    simpa using run.bounds
  obtain ⟨f⟩ := h.fronts 0 b l T le_rfl hb.le hl hr hT valid run.start bound
  have hv : VarLe (U 0) (h.states.J * δ) := by
    rw [h.data]
    exact hu.2.2.weaken (le_mul_of_one_le_left hu.2.2.1 h.states.Jpos)
  simpa only [shift_zero] using h.states.segment hc le_rfl hT.le valid run.start bound hv f

theorem Construction.later_segments (h : Construction G base p δ u U W K)
    (hc : ChartBounds G p.domain p.chart) (sol : EntropySolution G u U) :
    LaterSegments G U W K p.toParameters p.r := by
  intro s a k hs ha hk hr bounds
  apply Eventually.of_forall
  intro x hx start T hT
  have hx0 := hs.trans hx
  have valid (t : ℝ) (ht : t ∈ Icc 0 T) : RegularTime G U (x+t) :=
    sol.2 _ (add_nonneg hx0 ht.1)
  have bound : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass W) K a k (x+t) := by
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae bounds]
      with t ht using fun hm => ht (hx.trans (le_add_of_nonneg_right hm.1))
  obtain ⟨f⟩ := h.fronts x a k T hx0 ha hk hr hT valid start bound
  have hw := add_le_add start.1 start.2
  have hv := (h.states.size x hx0 (sol.2 _ hx0) (hw.trans hr)).weaken
    (mul_le_mul_of_nonneg_left hw (zero_le_one.trans h.states.Jpos))
  exact h.states.segment hc hx0 hT.le valid start bound hv f

/-- Construct the variation comparisons using the two-sided cubic jump error. -/
theorem Construction.trajectory (h : Construction G base p δ u U W K)
    (hc : ChartBounds G p.domain p.chart) (hu : Small base u δ)
    :
    Trajectory G base p δ u U W K := by
  refine ⟨h.data,h.init,h.contact,h.validInitial,h.states.domain,h.continuity,h.localTheory,
    ?_,h.waves,h.initial_segment hc hu,h.later_segments hc,?_,h.velocityCharge⟩
  · intro t ht v hs
    exact (h.states.size t ht v hs).weaken (mul_le_mul_of_nonneg_right h.states.Jle
      (add_nonneg (soundMass_nonneg W t) (h.contact _ ht)))
  intro sol
  apply Eventually.of_forall
  intro t ht
  obtain ⟨h₁,h₂⟩ := h.states.acoustic t ht (sol.2 t ht)
  have hle := mul_le_mul_of_nonneg_right h.states.Jle (soundMass_nonneg W t)
  refine ⟨h₁.weaken hle,h₂.weaken hle,?_⟩
  linarith only [(abs_le.mp (h.states.contact t ht (sol.2 t ht))).1]

end PeriodicEuler
end
end
