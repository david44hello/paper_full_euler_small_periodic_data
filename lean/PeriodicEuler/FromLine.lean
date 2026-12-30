-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Reduction
public import PeriodicEuler.LineInput
public import PeriodicEuler.PrefixLink

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler

/-- Finite labelled approximations on one interval, with the two limits
separated from the crossing and solver hypotheses. -/
structure LocalRuns (U : Flow) (A K : ℝ → ℝ) (s b l c : ℝ) where
  R : ℕ → OneStep.Run
  err : ℕ → ℝ
  Ω : Set State
  δ : ℝ
  L : ℝ
  C : ℝ
  labels : PrefixLink.Tracking R err (A s) (K s) b l c Ω δ L C
  spatial : OneStep.Bounded R b l → ∀ t ∈ Icc s (s+1),
    OneStep.Spatial R err (U t) (A t) c t
  limits : OneStep.Bounded R b l → (∀ t ∈ Icc s (s+1), A t ≤ OneStep.coarse c * b) →
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      OneStep.GoodLimit R err (U t) (A t) (K t) b c t

/-- This is the unresolved geometric part of the argument for the maximal
flow. It does not ask for a choice of trajectory or for any extension bound. -/
structure TrackingData {G : Gas} {base : State} (L : LineInput G base) (p : Uniform)
    (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) where
  contact : ∀ t ≥ 0, 0 ≤ K t
  domain : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ p.domain
  waves : ∀ b l T, Sound.WaveInputs G U (soundMass W) K p.M p.ρ b l T
  slices : Slices G U W K p
  localSize : (2*slices.B + 1) * p.R ≤ L.smallRadius
  cubic : p.D * p.R^2 ≤ 1
  fronts : FrontWindows G U W K p
  runs : ∀ s : ℝ, 0 ≤ s → (∀ x, dist (U s x) base ≤ p.R) →
    (∀ t ∈ Icc s (s+1), RegularTime G U t) →
    ∀ b l : ℝ, OneStep.Scale b l p.c₁ → 3*b + (3*l + 2*b^2) ≤ p.R →
      WaveBounds (soundMass W) K b l s →
      Nonempty (LocalRuns U (soundMass W) K s b l p.c₁)

variable {G : Gas} {base : State} {L : LineInput G base} {p : Uniform} {δ : ℝ}
  {u : Profile} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ} {R : Set ℝ}

theorem TrackingData.extend (data : TrackingData L p U W K) (mx : MaximalFlow L u U R)
    {s : ℝ} (hs : 0 ≤ s) (hv : s = 0 ∨ RegularTime G U s)
    (close : ∀ x, dist (U s x) base ≤ p.R) (size : soundMass W s + K s ≤ p.R) :
    ∀ t ∈ Icc s (s+1), RegularTime G U t := by
  have hm : s ∈ R := hv.elim (fun h => h.symm ▸ mx.graph.zero_mem)
    (fun h => (mx.domain s).mp h.1)
  have reg := mx.regular _ hm
  let D := data.slices
  let J := 2*D.B + 1
  have hJ : 1 ≤ J := by unfold J; linarith [D.positive]
  have hpos : 0 ≤ p.R := (mul_nonneg (by norm_num) p.hr.le).trans p.localRadius
  have hbound := (D.slice s hs reg).size (zero_le_one.trans p.hD) D.positive data.cubic size
    (D.vy _ hs reg) (D.py _ hs reg)
  apply mx.extend hm _ data.localSize
  exact ⟨reg.1, fun x => (close x).trans (le_mul_of_one_le_left hpos hJ),
    hbound.weaken (mul_le_mul_of_nonneg_left size (zero_le_one.trans hJ))⟩

theorem TrackingData.localTheory (data : TrackingData L p U W K) (mx : MaximalFlow L u U R) :
    OneStep.LocalTheory G U (soundMass W) K base p.R p.c₁ := by
  refine ⟨fun _ hs => data.extend mx hs,?_⟩
  intro s hs hclose hvalid b l scale hsize hw
  obtain ⟨d⟩ := data.runs _ hs hclose hvalid b l scale hsize hw
  exact ⟨d.R,d.err,OneStep.Approximation.of_geometry d.labels d.spatial d.limits⟩

def TrackingData.representation (h : TrackingData L p U W K) (mx : MaximalFlow L u U R)
    (init : WaveBounds (soundMass W) K (p.L * δ) (p.L * δ) 0) :
    Representation G base p δ u U W K :=
  ⟨mx.graph.initial,init,h.contact,mx.rightL1,h.localTheory mx,h.domain,h.waves,h.slices,h.fronts⟩

end PeriodicEuler
end
end
