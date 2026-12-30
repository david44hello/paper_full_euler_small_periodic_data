-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WeakPeriod
public import PeriodicEuler.Localize

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace PeriodicEuler
namespace WeakPeriod

/-- Local weak balance on two space periods, with zero test values
on both lateral boundaries. Periodicity is not part of the input. -/
def Law (f flux : ScalarField) (T : ℝ) : Prop :=
  Integrals f flux T ∧ ∀ ψ, LocalTest ψ →
    localPair f ψ T - localPair f ψ 0 = localIntegral f flux ψ T

structure LocalLaws (G : Gas) (V : Flow) (T : ℝ) : Prop where
  fields : LocalFields G V T
  mass : Law (field V G.volumeAt) (field V (fun v => -velocity v)) T
  momentum : Law (field V velocity) (field V pressure) T
  energy : Law (field V G.energyAt) (field V (fun v => pressure v * velocity v)) T
  entropy_integrals : Integrals (field V entropy) (fun _ _ => 0) T
  entropy_law : ∀ ψ, LocalTest ψ → (∀ t x, 0 ≤ ψ t x) →
    localIntegral (field V entropy) (fun _ _ => 0) ψ T ≤
      localPair (field V entropy) ψ T - localPair (field V entropy) ψ 0

variable {G : Gas} {V U : Flow} {T : ℝ}

structure Agreement (U V : Flow) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  periodic : ∀ t ∈ Icc 0 T, Function.Periodic (U t) 1
  agree : ∀ t ∈ Icc 0 T, EqOn (U t) (V t) (Icc 0 2)

namespace Agreement

variable (h : Agreement U V T)

include h

theorem compare (g : State → ℝ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc (0:ℝ) 1) :
    field U g t x = field V g t x :=
  congrArg g (h.agree _ ht (Icc_subset_Icc le_rfl (by norm_num : (1:ℝ) ≤ 2) hx))

theorem periodicOn (g : State → ℝ) {t x : ℝ} (ht : t ∈ uIcc 0 T) (hx : x ∈ Icc (0:ℝ) 1) :
    field V g t (x+1) = field V g t x := by
  rw [uIcc_of_le h.nonneg] at ht
  have hx' : x+1 ∈ Icc (0:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact (congrArg g (h.agree _ ht hx')).symm.trans
    ((congrArg g (h.periodic t ht x)).trans (h.compare g ht hx))

theorem pair (g : State → ℝ) (φ : ScalarField) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pairing (field U g) φ t = pairing (field V g) φ t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ hx => congrArg (· * _) (h.compare g ht hx)

theorem weak (g q : State → ℝ) (φ : ScalarField) :
    weakIntegral (field U g) (field U q) φ T = weakIntegral (field V g) (field V q) φ T := by
  unfold weakIntegral
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.nonneg]
    exact fun _ ht => congrArg (· * _) (h.compare g ht hx)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.nonneg]
    intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ hx => congrArg (· * _) (h.compare q ht hx)

theorem transfer {g q : State → ℝ} (l : Law (field V g) (field V q) T) :
    Conserves (field U g) (field U q) T := by
  intro φ hφ
  rw [h.pair g φ (right_mem_Icc.mpr h.nonneg),h.pair g φ (left_mem_Icc.mpr h.nonneg),
    h.weak g q φ]
  exact conservation ⟨l.1,fun _ ht _ hx => ⟨h.periodicOn g ht hx,h.periodicOn q ht hx⟩⟩
    l.2 φ hφ

theorem balance (l : LocalLaws G V T) : Balance G U T := by
  refine ⟨h.transfer l.mass,h.transfer l.momentum,h.transfer l.energy,?_⟩
  intro φ hφ hn
  change weakIntegral (field U entropy) (field U (fun _ => 0)) φ T ≤ _
  rw [h.pair entropy φ (right_mem_Icc.mpr h.nonneg),h.pair entropy φ (left_mem_Icc.mpr h.nonneg),
    h.weak entropy (fun _ => 0) φ]
  exact inequality ⟨l.entropy_integrals,fun _ ht _ hx => ⟨h.periodicOn entropy ht hx,rfl⟩⟩
    l.entropy_law hφ hn

theorem integrable (l : LocalFields G V T) : LocalFields G U T := by
  intro f hf
  obtain ⟨hfst,hsnd⟩ := l f hf
  constructor
  · exact hfst.congr_fun (fun z hz => (h.compare f hz.1 hz.2).symm)
      (measurableSet_Icc.prod measurableSet_Icc)
  · exact fun t ht => (hsnd t ht).congr_fun (fun _ hx => (h.compare f ht hx).symm)
      measurableSet_Icc

end Agreement
end WeakPeriod

/-- Local periodic existence. The line solver has finite speed of propagation.
Its weak identities are needed only on the spatial interval from 0 to 2. -/
theorem local_periodic {G : Gas} {base : State} {u : Profile} {δ : ℝ}
    (L : Localize.LineSolver G base)
    (weak : ∀ V, L.line V → ∀ t ∈ Icc (0 : ℝ) 1, WeakPeriod.LocalLaws G V t)
    (hu : Small base u δ) (hd : δ ≤ L.smallRadius) :
    ∃ U, L.Patched u U ∧ U 0 = u ∧ ∀ t ∈ Icc (0:ℝ) 1, RegularTime G U t := by
  obtain ⟨U,hU,h0,hbv,hc⟩ := L.localize hu hd
  obtain ⟨V,hV,heq⟩ := hU.two_periods hu hd
  refine ⟨U,hU,h0,fun t ht => ?_⟩
  have h : WeakPeriod.Agreement U V t :=
    ⟨ht.1,fun r _ => (hbv r).1,fun _ hr => heq _ ⟨hr.1,hr.2.trans ht.2⟩⟩
  have laws := weak V hV t ht
  exact ⟨hbv t,hc t,h.integrable laws.fields,h.balance laws⟩

end PeriodicEuler
end
end
