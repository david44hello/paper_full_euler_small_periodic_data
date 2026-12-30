-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineSource
public import PeriodicEuler.SliceBox

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
namespace PeriodicEuler
open WeakPeriod

variable {G : Gas} {base : State} {R T : ℝ}

/-- Only the values on the closed time interval enter the balances,
including both endpoint traces. -/
theorem LineBalance.congr {U V : Flow} (law : LineBalance G U T) (hT : 0 ≤ T)
    (agree : EqOn V U (Icc 0 T)) : LineBalance G V T := by
  have pair (f : State → ℝ) (ψ : ScalarField) {t : ℝ} (ht : t ∈ Icc 0 T) :
      localPair (field V f) ψ t = localPair (field U f) ψ t := by
    unfold localPair field
    rw [agree ht]
  have integral (f q : State → ℝ) (ψ : ScalarField) :
      localIntegral (field V f) (field V q) ψ T =
        localIntegral (field U f) (field U q) ψ T := by
    unfold localIntegral timeTerm field
    congr 1
    · apply intervalIntegral.integral_congr
      intro x _
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hT]
      intro t ht
      simp only [agree ht]
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hT]
      intro t ht
      simp only [agree ht]
  constructor <;> intro ψ hψ <;>
    rw [pair _ ψ (right_mem_Icc.mpr hT), pair _ ψ (left_mem_Icc.mpr hT)]
  · rw [integral]
    exact law.mass ψ hψ
  · rw [integral]
    exact law.momentum ψ hψ
  · rw [integral]
    exact law.energy ψ hψ
  · intro hn
    change localIntegral (field V entropy) (field V (fun _ => 0)) ψ T ≤ _
    rw [integral]
    exact law.entropyLaw ψ hψ hn

namespace SmallSemigroup
variable (a : SmallSemigroup G base R)

/-- Joint measurability restricts to every fixed time. Invariance keeps
each step in the compact state ball, so the same bound gives integrability
on the whole box and on every spatial slice, including the traces. -/
theorem field_integrableOn {P : Flow} (hP : a.member P) (hT : T ∈ Icc (0 : ℝ) 1)
    {W : Set ℝ} (window : IsCompact W) {f : State → ℝ}
    (cont : ContinuousOn f (closedBall base R)) :
    IntegrableOn (Function.uncurry (field P f)) (Icc 0 T ×ˢ W) ∧
      ∀ t ∈ Icc 0 T, IntegrableOn (field P f t) W := by
  obtain ⟨u, hu, rfl⟩ := hP
  have sub : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hT.2
  refine Slab.field_integrableOn window ?_ (isCompact_closedBall base R) cont ?_
  · intro t ht
    rw [a.path_eq (sub ht)]
    exact a.inside _ (a.invariant u hu t (sub ht))
  · have eq : (fun p : ↥(Icc (0 : ℝ) T) × ℝ => a.path u p.1 p.2) =
        (fun p => a.S u p.1 p.2) :=
      funext fun p => congrFun (a.path_eq (sub p.1.property) u) p.2
    rw [eq]
    exact a.measurable u hu T hT

/-- The line balances and regularity of the six observables supply the
local weak laws on each unit-time trajectory of the semigroup. -/
theorem local_laws
    (smooth : ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
        entropy] : List (State → ℝ)), ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x)
    (P : Flow) (hP : a.member P) (T : ℝ) (hT : T ∈ Icc (0 : ℝ) 1) :
    LocalLaws G P T := by
  have law : LineBalance G P T := by
    obtain ⟨u, hu, rfl⟩ := hP
    exact (a.solution u hu T hT).congr hT.1 fun _ ht => a.path_eq ⟨ht.1, ht.2.trans hT.2⟩ u
  have box (L : ℝ) (f : State → ℝ) (hf : ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x) :=
    a.field_integrableOn hP hT (show IsCompact (Icc 0 L) from isCompact_Icc)
      (f := f) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  have integrals (f q : State → ℝ) (hf : ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x)
      (hq : ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 q x) :
      Integrals (field P f) (field P q) T := by
    obtain ⟨bf, sf⟩ := box 2 f hf
    obtain ⟨bq, sq⟩ := box 2 q hq
    exact integrals_of_integrable hT.1 bf bq sf sq
  refine ⟨fun f hf => box 1 f (smooth f hf), ⟨?_, law.mass⟩, ⟨?_, law.momentum⟩,
    ⟨?_, law.energy⟩, ?_, law.entropyLaw⟩
  · exact integrals G.volumeAt (fun z => -velocity z) (smooth _ (by simp))
      (fun x hx => (smooth velocity (by simp) x hx).neg)
  · exact integrals velocity pressure (smooth _ (by simp)) (smooth _ (by simp))
  · exact integrals G.energyAt (fun z => pressure z * velocity z)
      (smooth _ (by simp)) (smooth _ (by simp))
  · exact integrals entropy (fun _ => 0) (smooth _ (by simp)) (fun _ _ => contDiffAt_const)

end SmallSemigroup
end PeriodicEuler
end
end
