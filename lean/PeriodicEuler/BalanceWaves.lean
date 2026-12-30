-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Sound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler
namespace Sound
set_option autoImplicit false

/-! Lemma 2.7. Integrate the diffuse part against a common dominating
measure on (0,1]. The counting measure indexes individual sound waves
in the Riemann fans, including the fan at the seam. A finite list can
be padded by zero waves. Contacts change neither pressure nor velocity. -/

/-- The order of the arguments of `invSpeed` is entropy, then pressure.
`du` and `dp` are densities of the continuous parts, which may be singular
with respect to Lebesgue measure. -/
structure PeriodWaves where
  U : Profile
  invSpeed : ℝ → ℝ → ℝ
  μ : Measure ℝ
  du : ℝ → ℝ
  dp : ℝ → ℝ
  left : ℕ → State
  right : ℕ → State
  isW : ℕ → Bool

namespace PeriodWaves

variable (D : PeriodWaves)

def ν := D.μ.restrict (Ioc 0 1)
def S₀ := entropy (D.U 0)

def diffuse (g : ℝ → ℝ) (x : ℝ) := g (pressure (D.U x)) * D.dp x

/-- Oriented increment of the pressure primitive, including decreasing p. -/
def jump (g : ℝ → ℝ) (i : ℕ) :=
  ∫ p in pressure (D.left i)..pressure (D.right i), g p

def dφ (x : ℝ) := D.diffuse (D.invSpeed (entropy (D.U x))) x
def δφ (i : ℕ) := D.jump (D.invSpeed (entropy (D.left i))) i

def pressureIntegral := (∫ x, D.dφ x ∂D.ν) + ∫ i, D.δφ i ∂Measure.count

def dw (x : ℝ) := (D.du x + D.dφ x) / 2
def dz (x : ℝ) := (D.du x - D.dφ x) / 2
def σ (i : ℕ) := velocity (D.right i) - velocity (D.left i)
def β (i : ℕ) := if D.isW i then D.σ i else 0
def α (i : ℕ) := if D.isW i then 0 else D.σ i

/-- Apply `f` to each signed density and atom. Use `id` for signed
mass, `abs` for strength and the positive part for rarefactions. -/
def wMass (f : ℝ → ℝ) := (∫ x, f (D.dw x) ∂D.ν) + ∫ i, f (D.β i) ∂Measure.count
def zMass (f : ℝ → ℝ) := (∫ x, f (D.dz x) ∂D.ν) + ∫ i, f (D.α i) ∂Measure.count
def A := D.wMass abs + D.zMass abs

def shock (i : ℕ) := max (-D.σ i) 0
def ΔS (i : ℕ) := entropy (D.right i) - entropy (D.left i)
def remainder (i : ℕ) := D.δφ i - (D.β i - D.α i)

/-- After removing the preceding sound jumps, only contacts contribute
to the change of entropy from the initial trace. The set can stop
inside a fan, before the particular wave whose left trace is used. -/
def FromContacts (K s : ℝ) : Prop :=
  ∃ J : Set ℕ, |s - D.S₀ - ∫ i in J, D.ΔS i ∂Measure.count| ≤ K

def pressures : Set ℝ :=
  (fun x => pressure (D.U x)) '' Icc 0 1 ∪
    ⋃ i, uIcc (pressure (D.left i)) (pressure (D.right i))

/-- Relative Lipschitz estimate in entropy on the local gas chart.
This form uses the positive lower bound for inverse sound speed. -/
def SpeedBound (L s p : ℝ) : Prop :=
  |D.invSpeed s p - D.invSpeed D.S₀ p| ≤ L * |s - D.S₀| * D.invSpeed s p

/-- One-period wave identities and local estimates. `chain` is the BV
chain rule for a primitive with continuous derivative g. `curves`
uses the left entropy throughout each sound jump. -/
structure Identities (K L : ℝ) : Prop where
  contact : 0 ≤ K
  coeff : 0 ≤ L
  periodic : Function.Periodic D.U 1
  w_int : Integrable D.dw D.ν
  z_int : Integrable D.dz D.ν
  β_int : Integrable D.β Measure.count
  α_int : Integrable D.α Measure.count
  velocity_change : (∫ x, D.du x ∂D.ν) + (∫ i, D.σ i ∂Measure.count) =
    velocity (D.U 1) - velocity (D.U 0)
  chain : ∀ g : ℝ → ℝ, ContinuousOn g D.pressures →
    Integrable (D.diffuse g) D.ν ∧ Integrable (D.jump g) Measure.count ∧
    (∫ x, D.diffuse g x ∂D.ν) + (∫ i, D.jump g i ∂Measure.count) =
      ∫ p in pressure (D.U 0)..pressure (D.U 1), g p
  frozen : ContinuousOn (D.invSpeed D.S₀) D.pressures
  continuous : ∀ᵐ x ∂D.ν, D.FromContacts K (entropy (D.U x)) ∧
    D.SpeedBound L (entropy (D.U x)) (pressure (D.U x))
  traces : ∀ i, D.FromContacts K (entropy (D.left i))
  segments : ∀ i, IntervalIntegrable (D.invSpeed (entropy (D.left i))) volume
      (pressure (D.left i)) (pressure (D.right i)) ∧
    ∀ p ∈ uIcc (pressure (D.left i)) (pressure (D.right i)),
      D.SpeedBound L (entropy (D.left i)) p
  curves : ∀ i, |D.remainder i| ≤ L * D.shock i ^ 3 ∧ |D.ΔS i| ≤ L * D.shock i ^ 3

theorem A_nonneg : 0 ≤ D.A := by
  unfold A wMass zMass
  exact add_nonneg (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)) (add_nonneg
    (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))

theorem atom_sum : (fun i => D.β i + D.α i) = D.σ := by
  funext i
  simp only [β, α]
  split <;> simp

theorem atom_abs (i : ℕ) : |D.β i| + |D.α i| = |D.σ i| := by
  simp only [β, α]
  split <;> simp

theorem diffuse_sub : (fun x => D.dw x - D.dz x) = D.dφ := by
  funext x
  unfold dw dz
  ring

variable {D} {K L : ℝ}

/-- Obtain the `curves` field from the endpoint jumps of φ and S in
the wave curve formula. Here φ takes entropy first. Replacing the
right entropy by the left one costs at most C times the entropy jump. -/
theorem curves_at_left {φ : ℝ → ℝ → ℝ} {C : ℝ} (i : ℕ) (hC : 0 ≤ C) (hL : C + C ^ 2 ≤ L)
    (hd : ∀ p ∈ uIcc (pressure (D.left i)) (pressure (D.right i)),
      HasDerivAt (φ (entropy (D.left i))) (D.invSpeed (entropy (D.left i)) p) p)
    (hi : IntervalIntegrable (D.invSpeed (entropy (D.left i))) volume
      (pressure (D.left i)) (pressure (D.right i)))
    (hr : |φ (entropy (D.right i)) (pressure (D.right i)) -
      φ (entropy (D.left i)) (pressure (D.left i)) - (D.β i - D.α i)| ≤ C * D.shock i ^ 3)
    (hs : |D.ΔS i| ≤ C * D.shock i ^ 3)
    (hlip : |φ (entropy (D.right i)) (pressure (D.right i)) -
      φ (entropy (D.left i)) (pressure (D.right i))| ≤ C * |D.ΔS i|) :
    |D.remainder i| ≤ L * D.shock i ^ 3 ∧ |D.ΔS i| ≤ L * D.shock i ^ 3 := by
  have h₀ : 0 ≤ D.shock i ^ 3 := pow_nonneg (le_max_right _ _) 3
  refine ⟨?_, hs.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (sq_nonneg C)).trans hL) h₀)⟩
  have he := (abs_sub _ _).trans (add_le_add hr
    (hlip.trans (mul_le_mul_of_nonneg_left hs hC)))
  unfold remainder δφ jump
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL h₀)
  convert he using 1
  · congr 1
    ring
  · ring

namespace Identities

theorem σ_int (h : D.Identities K L) : Integrable D.σ Measure.count := by
  rw [← D.atom_sum]
  exact h.β_int.add h.α_int

theorem strength (h : D.Identities K L) :
    D.A = (∫ x, |D.dw x| + |D.dz x| ∂D.ν) + (∫ i, |D.σ i| ∂Measure.count) := by
  simp_rw [← D.atom_abs]
  rw [integral_add h.w_int.abs h.z_int.abs, integral_add h.β_int.abs h.α_int.abs]
  unfold A wMass zMass
  ring

theorem σ_le (h : D.Identities K L) (i : ℕ) : |D.σ i| ≤ D.A := by
  rw [h.strength]
  refine le_add_of_nonneg_of_le (integral_nonneg fun _ => add_nonneg
    (abs_nonneg _) (abs_nonneg _)) ?_
  have hi : (∫ j in ({i} : Set ℕ), |D.σ j| ∂Measure.count) ≤
      ∫ j, |D.σ j| ∂Measure.count :=
    setIntegral_le_integral h.σ_int.abs (ae_of_all _ fun _ => abs_nonneg _)
  simpa [integral_singleton, measureReal_def] using hi

theorem endpoint (h : D.Identities K L) : D.U 1 = D.U 0 := by
  simpa using h.periodic 0

/-- The sum of the signed families is the net velocity change. -/
theorem velocity_cancel (h : D.Identities K L) : D.wMass id + D.zMass id = 0 := by
  have hc : (fun x => D.dw x + D.dz x) = D.du := by
    funext x
    unfold dw dz
    ring
  have hv := h.velocity_change
  rw [← hc, ← D.atom_sum, integral_add h.w_int h.z_int,
    integral_add h.β_int h.α_int, h.endpoint, sub_self] at hv
  simp only [wMass, zMass, id_eq]
  linarith only [hv]

/-- At fixed entropy the diffuse and jump integrals telescope together. -/
theorem frozen_zero (h : D.Identities K L) :
    (∫ x, D.diffuse (D.invSpeed D.S₀) x ∂D.ν) +
    (∫ i, D.jump (D.invSpeed D.S₀) i ∂Measure.count) = 0 := by
  rw [(h.chain _ h.frozen).2.2, h.endpoint, intervalIntegral.integral_same]

/-- Summability follows from the sound strength. Each shock contributes
at most its strength times A², and rarefactions contribute zero. -/
theorem shock_cubes (h : D.Identities K L) :
    Integrable (fun i => D.shock i ^ 3) Measure.count ∧
    (∫ i, D.shock i ^ 3 ∂Measure.count) ≤ D.A ^ 3 := by
  have bound (i : ℕ) : 0 ≤ D.shock i ∧ D.shock i ≤ |D.σ i| :=
    ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  have hi := h.σ_int.abs.const_mul (D.A ^ 2)
  have hm : ∀ᵐ i ∂Measure.count, D.shock i ^ 3 ≤ D.A ^ 2 * |D.σ i| := by
    apply ae_of_all
    intro i
    obtain ⟨h₀, hs⟩ := bound i
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ h₀ (hs.trans (h.σ_le i)) 2) hs h₀ (sq_nonneg _)
  have hnn := ae_of_all (Measure.count (α := ℕ)) fun i => pow_nonneg (bound i).1 3
  have hc := hi.mono_nonneg (measurable_of_countable _).aestronglyMeasurable hnn hm
  refine ⟨hc, (integral_mono_ae hc hi hm).trans ?_⟩
  rw [integral_const_mul, pow_succ D.A 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [h.strength]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem cubic_error (h : D.Identities K L) {r : ℕ → ℝ}
    (hr : ∀ i, |r i| ≤ L * D.shock i ^ 3) :
    Integrable r Measure.count ∧ (∫ i, |r i| ∂Measure.count) ≤ L * D.A ^ 3 := by
  obtain ⟨hi, hc⟩ := h.shock_cubes
  have hm := ae_of_all Measure.count hr
  have hi' : Integrable r Measure.count :=
    (hi.const_mul L).mono' (measurable_of_countable _).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hm)
  refine ⟨hi', (integral_mono_ae hi'.abs (hi.const_mul L) hm).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc h.coeff

theorem entropy_osc (h : D.Identities K L) {s : ℝ} (hs : D.FromContacts K s) :
    |s - D.S₀| ≤ K + L * D.A ^ 3 := by
  obtain ⟨J, hJ⟩ := hs
  obtain ⟨hi, hb⟩ := h.cubic_error (r := D.ΔS) fun i => (h.curves i).2
  have hsum : |∫ i in J, D.ΔS i ∂Measure.count| ≤ L * D.A ^ 3 :=
    abs_integral_le_integral_abs.trans ((setIntegral_le_integral hi.abs
      (ae_of_all _ fun _ => abs_nonneg _)).trans hb)
  simpa only [sub_add_cancel] using (abs_add_le _ _).trans (add_le_add hJ hsum)

theorem dφ_int (h : D.Identities K L) : Integrable D.dφ D.ν := by
  rw [← D.diffuse_sub]
  exact h.w_int.sub h.z_int

theorem δφ_int (h : D.Identities K L) : Integrable D.δφ Measure.count := by
  have he : D.δφ = fun i => D.remainder i + (D.β i - D.α i) := by
    funext i
    exact (sub_add_cancel _ _).symm
  rw [he]
  exact (h.cubic_error (r := D.remainder) fun i => (h.curves i).1).1.add
    (h.β_int.sub h.α_int)

/-- The signed difference is the variable-entropy pressure integral
up to the sum of the shock remainders. -/
theorem signed_error (h : D.Identities K L) :
    |D.pressureIntegral - (D.wMass id - D.zMass id)| ≤ L * D.A ^ 3 := by
  have he : D.pressureIntegral - (D.wMass id - D.zMass id) =
      ∫ i, D.remainder i ∂Measure.count := by
    have hi : Integrable (fun i => D.β i - D.α i) Measure.count := h.β_int.sub h.α_int
    simp only [pressureIntegral, wMass, zMass, id_eq, remainder]
    rw [← D.diffuse_sub, integral_sub h.w_int h.z_int,
      integral_sub h.δφ_int hi, integral_sub h.β_int h.α_int]
    ring
  rw [he]
  exact abs_integral_le_integral_abs.trans
    (h.cubic_error (r := D.remainder) fun i => (h.curves i).1).2

/-- Control the amount of pressure integration with its own local
weight. The only excess over A is the cubic error in the atoms. -/
theorem pressure_variation (h : D.Identities K L) :
    (∫ x, |D.dφ x| ∂D.ν) + (∫ i, |D.δφ i| ∂Measure.count) ≤ D.A + L * D.A ^ 3 := by
  have hc : (∫ x, |D.dφ x| ∂D.ν) ≤ ∫ x, |D.dw x| + |D.dz x| ∂D.ν := by
    rw [← D.diffuse_sub]
    exact integral_mono (h.w_int.sub h.z_int).abs (h.w_int.abs.add h.z_int.abs)
      fun x => abs_sub _ _
  obtain ⟨hi, hr⟩ := h.cubic_error (r := D.remainder) fun i => (h.curves i).1
  have hj : (∫ i, |D.δφ i| ∂Measure.count) ≤
      ∫ i, |D.σ i| + |D.remainder i| ∂Measure.count := by
    refine integral_mono h.δφ_int.abs (h.σ_int.abs.add hi.abs) fun i => ?_
    change |D.δφ i| ≤ |D.σ i| + |D.remainder i|
    calc
      _ = |D.β i - D.α i + D.remainder i| := by rw [remainder, add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left
        ((abs_sub _ _).trans_eq (D.atom_abs i)) _)
  rw [integral_add h.σ_int.abs hi.abs] at hj
  nth_rw 1 [h.strength]
  rw [add_assoc]
  exact add_le_add hc (hj.trans (add_le_add_right hr _))

theorem diffuse_comparison (h : D.Identities K L) :
    ∀ᵐ x ∂D.ν, |D.dφ x - D.diffuse (D.invSpeed D.S₀) x| ≤
      L * (K + L * D.A ^ 3) * |D.dφ x| := by
  filter_upwards [h.continuous] with x hx
  obtain ⟨hs, hg⟩ := hx
  have hL := h.coeff
  have hp := hg.trans (le_abs_self _)
  rw [abs_mul, abs_of_nonneg (mul_nonneg hL (abs_nonneg _))] at hp
  unfold dφ diffuse
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.entropy_osc hs) hL) (abs_nonneg _))) (abs_nonneg _)

/-- Compare the two oriented pressure integrals across a single
wave, with the same left entropy along its entire pressure segment. -/
theorem jump_comparison (h : D.Identities K L) (i : ℕ) :
    |D.δφ i - D.jump (D.invSpeed D.S₀) i| ≤ L * (K + L * D.A ^ 3) * |D.δφ i| := by
  obtain ⟨hi, hg⟩ := h.segments i
  have hf : IntervalIntegrable (D.invSpeed D.S₀) volume
      (pressure (D.left i)) (pressure (D.right i)) :=
    (h.frozen.mono (fun _ hp => Or.inr (mem_iUnion.mpr ⟨i, hp⟩))).intervalIntegrable
  let c := L * |entropy (D.left i) - D.S₀|
  have hc : 0 ≤ c := mul_nonneg h.coeff (abs_nonneg _)
  suffices he : |D.δφ i - D.jump (D.invSpeed D.S₀) i| ≤ c * |D.δφ i| from
    he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.entropy_osc (h.traces i)) h.coeff) (abs_nonneg _))
  unfold δφ jump
  rw [← intervalIntegral.integral_sub hi hf, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le ?_ (hi.const_mul c)).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with p hp
    rw [Real.norm_eq_abs]
    exact hg p (uIoc_subset_uIcc hp)
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc]

private theorem compare_integrals {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {c : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, |f x - g x| ≤ c * |f x|) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ c * ∫ x, |f x| ∂μ := by
  rw [← integral_sub hf hg, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hf.sub hg).abs
    (hf.abs.const_mul c) h)

/-- Subtract the frozen integral before estimating either contribution. -/
theorem pressure_le (h : D.Identities K L) :
    |D.pressureIntegral| ≤ L * (K + L * D.A ^ 3) * (D.A + L * D.A ^ 3) := by
  obtain ⟨hf, hj, _⟩ := h.chain _ h.frozen
  have hd := compare_integrals h.dφ_int hf h.diffuse_comparison
  have ha := compare_integrals h.δφ_int hj (ae_of_all _ h.jump_comparison)
  have he := (abs_add_le _ _).trans (add_le_add hd ha)
  rw [sub_add_sub_comm, h.frozen_zero, sub_zero, ← mul_add] at he
  have hL := h.coeff
  have hK := h.contact
  have hA := D.A_nonneg
  exact he.trans (mul_le_mul_of_nonneg_left h.pressure_variation (by positivity))

/-- The two signed masses have opposite signs and equal magnitudes. -/
theorem signed_le (h : D.Identities K L) :
    |D.wMass id| + |D.zMass id| ≤
      L * (K + L * D.A ^ 3) * (D.A + L * D.A ^ 3) + L * D.A ^ 3 := by
  calc
    _ = |D.wMass id - D.zMass id| := by
      rw [eq_neg_of_add_eq_zero_right h.velocity_cancel, abs_neg, sub_neg_eq_add,
        ← two_mul, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = |D.pressureIntegral - (D.pressureIntegral - (D.wMass id - D.zMass id))| := by
      rw [sub_sub_cancel]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add h.pressure_le h.signed_error)

end Identities

def balanceConstant (L : ℝ) := L * (1 + L) ^ 2 + L

/-- Lemma 2.7, with a common constant for the two cubic estimates and
the relative Lipschitz estimate. Only the sound strength needs a cap. -/
theorem Identities.signed_balance (h : D.Identities K L) (hsmall : D.A ≤ 1) :
    |D.wMass id| + |D.zMass id| ≤ balanceConstant L * (K + D.A ^ 2) * D.A := by
  have hA := D.A_nonneg
  have hL := h.coeff
  have hK := h.contact
  have hc : D.A ^ 3 ≤ D.A ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hsmall
  have ha : D.A ^ 3 ≤ D.A := hc.trans (by rw [sq]; exact mul_le_of_le_one_right hA hsmall)
  have hs : K + L * D.A ^ 3 ≤ (1 + L) * (K + D.A ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_left hc hL, sq_nonneg D.A, mul_nonneg hL hK]
  have hp : D.A + L * D.A ^ 3 ≤ (1 + L) * D.A := by
    linarith only [mul_le_mul_of_nonneg_left ha hL]
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hs hL) hp (by positivity) (by positivity)
  refine h.signed_le.trans ((add_le_add_left hprod _).trans ?_)
  unfold balanceConstant
  linarith only [show 0 ≤ L * K * D.A by positivity]

private theorem split_mass {f : ℝ → ℝ} {g : ℕ → ℝ} {μ : Measure ℝ}
    (hf : Integrable f μ) (hg : Integrable g Measure.count) :
    let m := fun r : ℝ → ℝ => (∫ x, r (f x) ∂μ) + ∫ i, r (g i) ∂Measure.count
    m abs = m (·⁺) + m (·⁻) ∧ m id = m (·⁺) - m (·⁻) := by
  dsimp only [id_eq]
  have h₁ := integral_abs_eq_two_mul_integral_posPart_sub_integral hf
  have h₂ := integral_abs_eq_two_mul_integral_negPart_add_integral hf
  have h₃ := integral_abs_eq_two_mul_integral_posPart_sub_integral hg
  have h₄ := integral_abs_eq_two_mul_integral_negPart_add_integral hg
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

end PeriodWaves

/-- Supply the period balance in `Sound.Waves` with the actual negative
masses as witnesses. The common bootstrap constant may be enlarged. -/
theorem PeriodBalance.of_waves {D : PeriodWaves} {K L B : ℝ}
    (h : D.Identities K L) (hsmall : D.A ≤ 1) (hB : PeriodWaves.balanceConstant L ≤ B) :
    PeriodBalance D.A K (D.wMass (·⁺)) (D.zMass (·⁺)) B := by
  have hw : D.wMass abs = D.wMass (·⁺) + D.wMass (·⁻) ∧
      D.wMass id = D.wMass (·⁺) - D.wMass (·⁻) := PeriodWaves.split_mass h.w_int h.β_int
  have hz : D.zMass abs = D.zMass (·⁺) + D.zMass (·⁻) ∧
      D.zMass id = D.zMass (·⁺) - D.zMass (·⁻) := PeriodWaves.split_mass h.z_int h.α_int
  refine ⟨D.A_nonneg, D.wMass (·⁻), D.zMass (·⁻), congrArg₂ (· + ·) hw.1 hz.1, ?_⟩
  rw [← hw.2, ← hz.2]
  exact (h.signed_balance hsmall).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (add_nonneg h.contact (sq_nonneg _))) D.A_nonneg)

end Sound
end PeriodicEuler
end
end
