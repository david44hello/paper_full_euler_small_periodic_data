-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RiemannMeasures

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler

/-! # Wave measurements along a flow

The same solver determines the two acoustic measures and the contact mass at
every time, including the initial profile before local existence is used.
The constants certifying a profile do not enter the measures. -/

namespace RiemannSolver

/-- Extend by zero only on profiles for which no solver bounds are available. -/
def measurements (R : RiemannSolver) (u : Profile) : Waves × ℝ := by
  classical
  exact if h : ∃ B D, R.OnProfile u B D then
    let hu := h.choose_spec.choose_spec
    (hu.waves, hu.K)
  else (⟨0, 0⟩, 0)

def W (R : RiemannSolver) (U : Flow) (t : ℝ) : Waves := (R.measurements (U t)).1

def K (R : RiemannSolver) (U : Flow) (t : ℝ) : ℝ := (R.measurements (U t)).2

variable {R : RiemannSolver} {u : Profile} {U : Flow} {t B D J M : ℝ}

/-- The formulas for all three signed measures are independent of the
choice of bounds witnessing admissibility. -/
theorem OnProfile.measurements_eq (h : R.OnProfile u B D) :
    R.measurements u = (h.waves, h.K) := by
  rw [measurements, dite_eq_left (show ∃ b d, R.OnProfile u b d from ⟨B, D, h⟩)]
  rfl

theorem OnProfile.W_eq (h : R.OnProfile (U t) B D) : R.W U t = h.waves :=
  congrArg Prod.fst h.measurements_eq

theorem OnProfile.K_eq (h : R.OnProfile (U t) B D) : R.K U t = h.K :=
  congrArg Prod.snd h.measurements_eq

theorem K_nonneg (R : RiemannSolver) (U : Flow) (t : ℝ) : 0 ≤ R.K U t := by
  by_cases h : ∃ b d, R.OnProfile (U t) b d
  · obtain ⟨b, d, hu⟩ := h
    rw [hu.K_eq]
    exact hu.K_nonneg
  · rw [K, measurements, dite_eq_right h]

/-- A pointwise bound on the pressure jump across each Riemann fan. -/
def PressureJumps (R : RiemannSolver) (u : Profile) (J : ℝ) : Prop :=
  ∀ x ∈ Ioc (0 : ℝ) 1, |pressure (u x) - pressure (Function.leftLim u x)| ≤
    J * (|R.β (Function.leftLim u x) (u x)| + |R.α (Function.leftLim u x) (u x)|)

theorem PressureJumps.of_parts (h : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ pStar : ℝ,
    |pressure (u x) - pStar| ≤ J * |R.β (Function.leftLim u x) (u x)| ∧
    |pStar - pressure (Function.leftLim u x)| ≤ J * |R.α (Function.leftLim u x) (u x)|) :
    R.PressureJumps u J := by
  intro x hx
  obtain ⟨_, hw, hz⟩ := h x hx
  exact Acoustic.pressure_jump_le hw hz

/-- Pass the local pressure and speed estimates to the signed acoustic slice. -/
theorem OnProfile.acoustic_varLe (h : R.OnProfile u B D) (hJ : 1 ≤ J)
    (hl : ∀ x, J⁻¹ ≤ (R.speed (u x))⁻¹) (hj : R.PressureJumps u J) :
    VarLe (velocity ∘ u) (J * h.waves.total) ∧
    VarLe (pressure ∘ u) (J * h.waves.total) := by
  apply h.acoustic.acoustic_varLe hJ
  · refine Filter.Eventually.of_forall fun q => ?_
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ioc q
    change 1 ≤ J * |(R.speed (Acoustic.trace u x))⁻¹|
    rw [Acoustic.trace_coe h.bv]
    have hpos := zero_lt_one.trans_le hJ
    exact (mul_inv_cancel₀ hpos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left ((hl x).trans (le_abs_self _)) hpos.le)
  · intro x hx
    change _ ≤ J * (|jump u R.β x| + |jump u R.α x|)
    rw [jump_coe hx, jump_coe hx]
    exact hj x hx

/-- An upper bound on inverse speed supplies the speed floor for the
initial estimate. It is needed only on the initial profile. -/
theorem OnProfile.initial_bounds_of_invSpeed (h : R.OnProfile u B D)
    {δ r L : ℝ} (hv : VarLe u δ) (hr : δ ≤ r) (hi : ∀ x, (R.speed (u x))⁻¹ ≤ M)
    (ha : 2 + 2 * B + M ≤ L) (hk : 1 + D * (1 + 2 * B)^3 * r^2 ≤ L) :
    h.waves.total ≤ L * δ ∧ h.K ≤ L * δ := by
  obtain ⟨c, hc, hl⟩ := h.positive
  have hm := (inv_pos.mpr (hc.trans_le (hl 0))).trans_le (hi 0)
  apply h.initial_bounds hv hr (inv_pos.mpr hm) _ _ hk
  · intro x
    exact (inv_le_inv₀ (hc.trans_le (hl x)) (inv_pos.mpr hm)).mp
      (by rw [inv_inv]; exact hi x)
  · rwa [inv_inv]

end RiemannSolver

/-- B bounds the outgoing w strength, J controls the pressure comparison,
and M bounds the initial inverse speed. The acoustic coefficient in
`Slices` is J. The contact estimate uses the initial radius p.d₀. -/
structure ProfileData (R : RiemannSolver) (G : Gas) (U : Flow) (p : Uniform)
    (B J M : ℝ) : Prop where
  initial : R.OnProfile (U 0) B p.D
  regular : ∀ t ≥ 0, RegularTime G U t → R.OnProfile (U t) B p.D
  jumps : ∀ t ≥ 0, RegularTime G U t → R.PressureJumps (U t) J
  lower : ∀ t ≥ 0, RegularTime G U t → ∀ x, J⁻¹ ≤ (R.speed (U t x))⁻¹
  upper : ∀ x, (R.speed (U 0 x))⁻¹ ≤ M
  one : 1 ≤ J
  fits : 2 * J + 1 ≤ p.C
  sound : 2 + 2 * B + M ≤ p.L
  contact : 1 + p.D * (1 + 2 * B)^3 * p.d₀^2 ≤ p.L

namespace ProfileData

variable {R : RiemannSolver} {G : Gas} {U : Flow} {p : Uniform} {B J M : ℝ}
  (h : ProfileData R G U p B J M)

theorem radius (p : Uniform) : p.D * p.r^2 ≤ 1 := by
  have hD := zero_le_one.trans p.hD
  have hH := p.hH
  have hc := p.hc
  have hτ := p.hτ
  have ht : 0 ≤ p.total := by
    unfold Parameters.total contactFactor Parameters.factor
    positivity
  have hDC : p.D ≤ p.C := (le_add_of_nonneg_left ht).trans p.absorb
  have h4 : p.D ≤ 4 * p.C := by linarith only [hDC, hD]
  rw [sq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h4 p.hr.le).trans p.small) p.hr.le).trans
    (by rw [one_mul]; linarith only [p.half])

include h in
theorem acoustic (t : ℝ) (ht : 0 ≤ t) (hv : RegularTime G U t) :
    VarLe (field U velocity t) (J * soundMass (R.W U) t) ∧
    VarLe (field U pressure t) (J * soundMass (R.W U) t) := by
  have hu := h.regular t ht hv
  rw [soundMass, hu.W_eq]
  exact hu.acoustic_varLe h.one (h.lower t ht hv) (h.jumps t ht hv)

/-- All regular slices use the same solver as the initial measurements. -/
def slices : Slices G U (R.W U) (R.K U) p where
  B := J
  positive := zero_le_one.trans h.one
  small := radius p
  fits := h.fits
  slice t ht hv := by
    have hu := h.regular t ht hv
    rw [hu.W_eq, hu.K_eq]
    exact MeasuredSlice.ofRiemann hu
  vy t ht hv := (h.acoustic t ht hv).1
  py t ht hv := (h.acoustic t ht hv).2

include h in
theorem init {base : State} {δ : ℝ} (hu : Small base (U 0) δ) (hd : δ ≤ p.d₀) :
    WaveBounds (soundMass (R.W U)) (R.K U) (p.L * δ) (p.L * δ) 0 := by
  rw [WaveBounds, soundMass, h.initial.W_eq, h.initial.K_eq]
  exact h.initial.initial_bounds_of_invSpeed hu.2.2 hd h.upper h.sound h.contact

end ProfileData
end PeriodicEuler
end
end
