-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Main

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler
open Budget

/-- A single entropy chart about the conserved mean suffices for all
restarts. J is the wave-to-variation constant, chosen before the constants
in the entropy and sound estimates. -/
structure StateEstimates (G : Gas) (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Uniform) where
  J : ℝ
  H : ℝ
  Jpos : 1 ≤ J
  Jle : J ≤ p.C
  law : EntropyLaw G (conservedMean G (U 0)) H
  available : p.domain ⊆ law.domain
  cost : H * (p.chart * J)^2 ≤ p.D
  domain : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ p.domain
  size : ∀ t ≥ 0, RegularTime G U t → soundMass W t + K t ≤ p.r →
    VarLe (U t) (J * (soundMass W t + K t))
  contact : ∀ t ≥ 0, RegularTime G U t →
    |variation (field U entropy t) - K t| ≤ p.D * (soundMass W t)^3
  acoustic : ∀ t ≥ 0, RegularTime G U t →
    VarLe (field U velocity t) (J * soundMass W t) ∧
    VarLe (field U pressure t) (J * soundMass W t)

variable {G : Gas} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ} {p : Uniform}
  {s T a k δ : ℝ}

theorem shift_zero {X : Type*} (f : ℝ → X) : shift f 0 = f := by
  funext x; simp [shift]

theorem StateEstimates.thermal (e : StateEstimates G U W K p)
    (hc : ChartBounds G p.domain p.chart) (hs : 0 ≤ s) (hT : 0 ≤ T)
    (valid : ∀ t ∈ Icc 0 T, RegularTime G U (s+t))
    (osc : VarLe (U s) (e.J * δ)) :
    Nonempty (Thermal G (shift U s) T δ p.D) := by
  have init : RegularTime G U s := by simpa using valid 0 (left_mem_Icc.mpr hT)
  have he : conservedMean G (shift U s 0) = conservedMean G (U 0) := by
    rw [shift,add_zero]
    exact conserved_mean hs init.2.2.1 init.2.2.2
  have aux (m : State)
      (eq : m = conservedMean G (U 0)) :
      ∃ L : EntropyLaw G m e.H, p.domain ⊆ L.domain := by
    subst m; exact ⟨e.law,e.available⟩
  obtain ⟨law, hsub⟩ := aux _ he
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) : MapsTo (shift U s t) (Icc 0 1) law.domain :=
    fun x _ => hsub (e.domain (s+t) (add_nonneg hs ht.1) (valid t ht) x)
  refine ⟨⟨e.H, p.chart * e.J, law, e.cost, ?_, hmem, ?_⟩⟩
  · intro t ht
    have ht0 := add_nonneg hs ht.1
    have v := valid t ht
    refine ⟨(components v.2.2.1 (right_mem_Icc.mpr ht0)).1,
      (conserved_mean ht0 v.2.2.1 v.2.2.2).trans he.symm, ?_⟩
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    exact ((v.2.2.1 entropy (by simp)).2 _ (right_mem_Icc.mpr ht0)).congr_fun
      (fun x hx => (law.represents _ (hmem t ht hx)).symm) measurableSet_Icc
  · intro x _ y _
    simp only [shift,add_zero,mul_assoc]
    exact (hc.forward _ (e.domain _ hs init x) _ (e.domain _ hs init y)).trans
      (mul_le_mul_of_nonneg_left (osc.osc init.1.1 x y) hc.positive.le)

theorem StateEstimates.segment (e : StateEstimates G U W K p)
    (hc : ChartBounds G p.domain p.chart) (hs : 0 ≤ s) (hT : 0 ≤ T)
    (valid : ∀ t ∈ Icc 0 T, RegularTime G U (s+t))
    (start : WaveBounds (soundMass W) K a k s)
    (bound : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass W) K a k (s+t))
    (osc : VarLe (U s) (e.J * δ))
    (fronts : FrontData (shift U s) (shift W s) (shift K s) p.toParameters a k T) :
    Nonempty (Segment G (shift U s) (shift W s) (shift K s) p.toParameters δ a k T) := by
  obtain ⟨th⟩ := e.thermal hc hs hT valid osc
  have hD := zero_le_one.trans p.hD
  have est (t : ℝ) (ht : t ∈ Icc 0 T) (hw : WaveBounds (soundMass W) K a k (s+t)) :
      |variation (field (shift U s) entropy t) - shift K s t| ≤ p.D * a^3 :=
    (e.contact _ (add_nonneg hs ht.1) (valid _ ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (soundMass_nonneg _ _) hw.1 3) hD)
  refine ⟨⟨fronts,th,?_,?_⟩⟩
  · have h := est 0 (left_mem_Icc.mpr hT) (by simpa using start)
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)
  · filter_upwards [bound] with t h
    intro ht
    have hl := (abs_le.mp (est t ht (h ht))).1
    linarith

end PeriodicEuler
end
end
