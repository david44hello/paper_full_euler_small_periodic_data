-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CubicContact
public import PeriodicEuler.WaveMeasure
public import PeriodicEuler.Construction

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

theorem state_variation {u : Profile} {a b c : ℝ} (hv : VarLe (velocity ∘ u) a)
    (hp : VarLe (pressure ∘ u) b) (hs : VarLe (entropy ∘ u) c) :
    VarLe u (a + (b+c)) := by
  refine ⟨add_nonneg hv.1 (add_nonneg hp.1 hs.1), ?_⟩
  rw [ENNReal.ofReal_add hv.1 (add_nonneg hp.1 hs.1), ENNReal.ofReal_add hp.1 hs.1]
  apply iSup_le
  rintro ⟨n,f,hf,hmem⟩
  refine le_trans ?_ (add_le_add ((eVariationOn.sum_le (n := n) hf hmem).trans hv.2)
    (add_le_add ((eVariationOn.sum_le (n := n) hf hmem).trans hp.2)
      ((eVariationOn.sum_le (n := n) hf hmem).trans hs.2)))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Function.comp_apply, velocity, pressure, entropy, Prod.edist_eq]
  exact sup_le (le_self_add) ((sup_le le_self_add le_add_self).trans le_add_self)

/-- The acoustic measures include the atomless pressure term. The
contact measure agrees with the entropy derivative away from the jumps.
The two acoustic atoms may both contribute at a single contact. -/
structure MeasuredSlice (u : Profile) (W : Waves) (K D : ℝ) where
  acoustic : Acoustic.Slice u
  waves : W = acoustic.waves
  μ : SignedMeasure Circle
  mass : μ.totalVariation.real univ = K
  diffuse : diffuseMass (acoustic.bv.entropy_profile.circleDerivative) = diffuseMass μ
  jumps : ∀ x : Circle, periodJump (entropy ∘ u) x ≠ 0 ∨ μ {x} ≠ 0 →
    CompoundContact (periodJump (entropy ∘ u) x) (μ {x}) (acoustic.μz {x}) (acoustic.μw {x}) D

namespace MeasuredSlice
variable {u : Profile} {W : Waves} {K D : ℝ}

def contacts (m : MeasuredSlice u W K D) : ContactSlice (entropy ∘ u) W K D :=
  ContactSlice.ofSigned m.acoustic.bv.entropy_profile m.μ m.acoustic.μz m.acoustic.μw
    m.mass (congrArg (fun w : Waves => (w.z : Measure Circle)) m.waves.symm)
    (congrArg (fun w : Waves => (w.w : Measure Circle)) m.waves.symm) m.diffuse m.jumps

theorem size (m : MeasuredSlice u W K D) {B r : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hr : D * r^2 ≤ 1) (hs : W.total + K ≤ r)
    (hv : VarLe (velocity ∘ u) (B * W.total))
    (hp : VarLe (pressure ∘ u) (B * W.total)) :
    VarLe u ((2*B+1) * (W.total + K)) := by
  have hk := m.contacts.nonneg
  have ha : 0 ≤ W.total := add_nonneg measureReal_nonneg measureReal_nonneg
  have har : W.total ≤ r := (le_add_of_nonneg_right hk).trans hs
  have hs' : D * W.total^3 ≤ W.total := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_left ha
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha har 2) hD).trans hr)
  have hl := (m.contacts.compare hD le_rfl).1.trans (add_le_add_right hs' K)
  have hsvar : VarLe (entropy ∘ u) (K + W.total) :=
    ⟨add_nonneg hk ha, (ENNReal.le_ofReal_iff_toReal_le
      m.acoustic.bv.entropy_profile.2.2 (add_nonneg hk ha)).mpr hl⟩
  exact (state_variation hv hp hsvar).weaken (by linarith only [mul_nonneg hB hk])

end MeasuredSlice

/-- A single family of signed decompositions gives both contact comparisons
and the ordinary-time acoustic bound used for all-time shock decay. -/
structure Slices (G : Gas) (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Uniform) where
  B : ℝ
  positive : 0 ≤ B
  small : p.D * p.r ^ 2 ≤ 1
  fits : 2*B + 1 ≤ p.C
  slice : ∀ t ≥ 0, RegularTime G U t → MeasuredSlice (U t) (W t) (K t) p.D
  vy : ∀ t ≥ 0, RegularTime G U t → VarLe (field U velocity t) (B * soundMass W t)
  py : ∀ t ≥ 0, RegularTime G U t → VarLe (field U pressure t) (B * soundMass W t)

variable {G : Gas} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ} {p : Uniform}

theorem Slices.velocity_charge (h : Slices G U W K p) {u : Profile}
    (sol : EntropySolution G u U) : VelocityCharge U W := by
  apply Acoustic.velocityCharge
  apply Filter.Eventually.of_forall
  intro t ht
  let q := h.slice t ht (sol.2 t ht)
  exact ⟨q.acoustic,q.waves⟩

def Slices.stateEstimates (h : Slices G U W K p)
    {H : ℝ} (law : Budget.EntropyLaw G (Budget.conservedMean G (U 0)) H)
    (havail : p.domain ⊆ law.domain) (bound : H * (p.chart * (2*h.B+1))^2 ≤ p.D)
    (hd : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ p.domain) :
    StateEstimates G U W K p where
  J := 2*h.B+1
  H := H
  Jpos := by linarith [h.positive]
  Jle := h.fits
  law := law
  available := havail
  cost := bound
  domain := hd
  size t ht hv hm := (h.slice t ht hv).size (zero_le_one.trans p.hD) h.positive h.small hm
    (h.vy t ht hv) (h.py t ht hv)
  contact t ht hv := (h.slice t ht hv).contacts.error (zero_le_one.trans p.hD)
  acoustic t ht hv := by
    have hh := mul_le_mul_of_nonneg_right (show h.B ≤ 2*h.B+1 by linarith [h.positive])
      (soundMass_nonneg W t)
    exact ⟨(h.vy _ ht hv).weaken hh,(h.py _ ht hv).weaken hh⟩

end PeriodicEuler
end
end
