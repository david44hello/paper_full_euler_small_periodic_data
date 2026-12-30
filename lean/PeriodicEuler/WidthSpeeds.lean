-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Width
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace Width

set_option autoImplicit false

/-! Lemma 3.3, the speed error on one open interval of regular motion.
Cuts 0 and n+1 are the strip boundaries. Front i occupies cut i+1 and
separates cells i and i+1. Empty cells allow either side assignment when
a boundary follows a rarefaction. -/

/-- The exact speed is needed only for a shock. All strengths are
computed from the states. -/
inductive Subflight.Kind where
  | shock (speed : ℝ)
  | rare
  | contact
  | nonphysical

structure Subflight where
  n : ℕ
  state : ℕ → State
  x : ℕ → ℝ
  v : ℕ → ℝ
  kind : ℕ → Subflight.Kind
  family : ℕ → Bool

namespace Subflight

variable (p : Subflight) (c : State → ℝ) (cMax : ℝ)

def pos (t : ℝ) (i : ℕ) := p.x i + t * p.v i

/-- The values on the cuts do not enter the integral. -/
structure Cells (U : Flow) (I : Set ℝ) : Prop where
  ordered : ∀ t ∈ I, ∀ i < p.n+1, p.pos t i ≤ p.pos t (i+1)
  trace : ∀ t ∈ I, ∀ i < p.n+1, ∀ m ∈ Ioo (p.pos t i) (p.pos t (i+1)),
    U t m = p.state i

def D (U : Flow) (t : ℝ) :=
  weighted cMax (c ∘ U t) (p.pos t 0) (p.pos t (p.n+1))

def root (i : ℕ) := Real.sqrt (c (p.state i))

variable {p c cMax} {U : Flow} {I : Set ℝ} {t : ℝ}

/-- Evaluate the actual spatial integral by adding adjacent cell integrals. -/
theorem Cells.width_eq (h : p.Cells U I) (ht : t ∈ I) (hc : 0 ≤ cMax) (c : State → ℝ) :
    p.D c cMax U t = Real.sqrt cMax * ∑ i ∈ Finset.range (p.n+1),
      (p.pos t (i+1) - p.pos t i) * (p.root c i)⁻¹ := by
  let f := fun m => Real.sqrt (cMax / c (U t m))
  have eq (i : ℕ) (hi : i < p.n+1) :
      EqOn f (fun _ => Real.sqrt cMax * (p.root c i)⁻¹)
        (Ioo (p.pos t i) (p.pos t (i+1))) := by
    intro m hm
    simp only [f, h.trace t ht i hi m hm, root]
    rw [Real.sqrt_div hc, div_eq_mul_inv]
  have hi (i : ℕ) (hi : i < p.n+1) :
      IntervalIntegrable f volume (p.pos t i) (p.pos t (i+1)) := by
    apply (intervalIntegrable_const (c := Real.sqrt cMax * (p.root c i)⁻¹)).congr_uIoo
    rw [uIoo_of_le (h.ordered t ht i hi)]
    exact (eq i hi).symm
  change (∫ m in p.pos t 0..p.pos t (p.n+1), f m) = _
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := p.pos t) hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have hlt := Finset.mem_range.mp hi'
  rw [intervalIntegral.integral_congr_Ioo_of_le (h.ordered t ht i hlt) (eq i hlt),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Discrete integration by parts, retaining both boundary velocities. -/
private theorem sum_cells (n : ℕ) (v r : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n+1), (v (i+1) - v i) * r i =
      v (n+1) * r n - v 0 * r 0 -
        ∑ i ∈ Finset.range n, v (i+1) * (r (i+1) - r i) := by
  induction n with
  | zero => simp [sub_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n)]
    ring

/-- The derivative in boundary and moving jump form. -/
theorem Cells.hasDerivAt (h : p.Cells U I) (ho : IsOpen I) (ht : t ∈ I)
    (hc : 0 ≤ cMax) (c : State → ℝ) :
    HasDerivAt (p.D c cMax U) (Real.sqrt cMax *
      (p.v (p.n+1) * (p.root c p.n)⁻¹ - p.v 0 * (p.root c 0)⁻¹ -
        ∑ i ∈ Finset.range p.n, p.v (i+1) * ((p.root c (i+1))⁻¹ - (p.root c i)⁻¹))) t := by
  have hp (i : ℕ) : HasDerivAt (fun u => p.pos u i) (p.v i) t := by
    simpa only [pos, one_mul] using ((hasDerivAt_id' t).mul_const (p.v i)).const_add (p.x i)
  have hd : HasDerivAt (fun u => ∑ i ∈ Finset.range (p.n+1),
        (p.pos u (i+1) - p.pos u i) * (p.root c i)⁻¹)
      (∑ i ∈ Finset.range (p.n+1), (p.v (i+1) - p.v i) * (p.root c i)⁻¹) t :=
    HasDerivAt.fun_sum fun i _ => ((hp (i+1)).sub (hp i)).mul_const _
  rw [sum_cells (r := fun i => (p.root c i)⁻¹)] at hd
  apply (hd.const_mul (Real.sqrt cMax)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht] with u hu
  exact h.width_eq hu hc c

variable (p c)

/-- The perturbation of a boundary speed from the assigned state speed,
in the normalization D / √cMax. -/
def edge (j i : ℕ) := (p.v j - c (p.state i)) * (p.root c i)⁻¹

def contribution (i : ℕ) :=
  p.root c (i+1) - p.root c i - p.v (i+1) * ((p.root c (i+1))⁻¹ - (p.root c i)⁻¹)

variable {p c}

/-- Telescope the assigned endpoint values of √c across *all* fronts. -/
theorem Cells.deriv_eq (h : p.Cells U I) (ho : IsOpen I) (ht : t ∈ I)
    (hc : 0 ≤ cMax) (hp : ∀ i ≤ p.n, 0 < c (p.state i)) :
    deriv (p.D c cMax U) t = Real.sqrt cMax *
      (p.edge c (p.n+1) p.n - p.edge c 0 0 +
        ∑ i ∈ Finset.range p.n, p.contribution c i) := by
  have he (j i : ℕ) (hi : i ≤ p.n) :
      p.v j * (p.root c i)⁻¹ = p.edge c j i + p.root c i := by
    have hr : p.root c i ≠ 0 := (Real.sqrt_pos.mpr (hp i hi)).ne'
    have hs : c (p.state i) = p.root c i ^ 2 := (Real.sq_sqrt (hp i hi).le).symm
    unfold edge
    rw [hs]
    field_simp
    ring
  rw [(h.hasDerivAt ho ht hc c).deriv, he _ _ le_rfl, he _ _ (Nat.zero_le _)]
  unfold contribution
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub]
  ring

/-! The speed estimate is stated at the arithmetic mean. The conversion
to the geometric mean and the error after multiplication by the jump
of the reciprocal are both proved below. -/

def oriented (w : Bool) (s : ℝ) := if w then s else -s

variable {a b u m A B ε : ℝ}

private theorem reciprocal_jump (ha : 0 < a) (hb : 0 < b)
    (hia : |a⁻¹| ≤ B) (hib : |b⁻¹| ≤ B) (hj : |b - a| ≤ B * m) :
    |b⁻¹ - a⁻¹| ≤ B^3 * m := by
  have he : b⁻¹ - a⁻¹ = -(b - a) * a⁻¹ * b⁻¹ := by
    field_simp
    ring
  rw [he, abs_mul, abs_mul, abs_neg]
  have hB := (abs_nonneg _).trans hia
  calc
    _ ≤ B * m * B * B := by
      exact mul_le_mul (mul_le_mul hj hia (abs_nonneg _) ((abs_nonneg _).trans hj))
        hib (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hj) hB)
    _ = _ := by ring

private theorem geometric_speed (w : Bool) (hB : 0 ≤ B) (hm : 0 ≤ m) (hA : m ≤ A)
    (hj : |b - a| ≤ B * m)
    (hs : |u - oriented w ((a^2 + b^2)/2)| ≤ ε + B * m^2) :
    |u - oriented w (a*b)| ≤ (B + B^2/2) * A^2 + ε := by
  have hd : |oriented w ((a^2 + b^2)/2) - oriented w (a*b)| = |b-a|^2 / 2 := by
    have he : (a^2 + b^2)/2 - a*b = (b-a)^2/2 := by ring
    have he' : -((a^2 + b^2)/2) - -(a*b) = -((b-a)^2/2) := by ring
    cases w <;> simp [oriented, he, he', abs_of_nonneg (show 0 ≤ (b-a)^2/2 by positivity)]
  calc
    _ ≤ _ := abs_sub_le u (oriented w ((a^2 + b^2)/2)) (oriented w (a*b))
    _ ≤ ε + B * m^2 + (B*m)^2 / 2 := by rw [hd]; gcongr
    _ = (B + B^2/2) * m^2 + ε := by ring
    _ ≤ _ := by gcongr

/-- Subtracting twice the w jump leaves precisely the signed geometric
speed defect times the reciprocal jump. For z the main term vanishes. -/
theorem sound_identity (w : Bool) (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    b - a - u * (b⁻¹ - a⁻¹) - 2 * (if w then b - a else 0) =
      -(u - oriented w (a*b)) * (b⁻¹ - a⁻¹) := by
  have h : a*b * (b⁻¹ - a⁻¹) = a-b := by
    field_simp
  cases w <;> simp [oriented] <;> linarith only [h]

def soundRate (B A ε : ℝ) := B^3 * ((B + B^2/2) * A^2 + ε)

private theorem sound_error (w : Bool) (hB : 0 ≤ B) (hm : 0 ≤ m) (hA : m ≤ A)
    (ha : 0 < a) (hb : 0 < b) (hia : |a⁻¹| ≤ B) (hib : |b⁻¹| ≤ B)
    (hj : |b - a| ≤ B * m)
    (hs : |u - oriented w ((a^2 + b^2)/2)| ≤ ε + B * m^2) :
    |b - a - u * (b⁻¹ - a⁻¹) - 2 * (if w then b - a else 0)| ≤ soundRate B A ε * m := by
  rw [sound_identity w ha hb, abs_mul, abs_neg]
  have hg := geometric_speed w hB hm hA hj hs
  exact (mul_le_mul hg (reciprocal_jump ha hb hia hib hj)
    (abs_nonneg _) ((abs_nonneg _).trans hg)).trans_eq (by unfold soundRate; ring)

variable (p c)

def velocityJump (i : ℕ) := velocity (p.state (i+1)) - velocity (p.state i)

def sound (i : ℕ) : ℝ :=
  match p.kind i with
  | .shock _ | .rare => |p.velocityJump i|
  | _ => 0

def contact (i : ℕ) : ℝ :=
  match p.kind i with
  | .contact => |entropy (p.state (i+1)) - entropy (p.state i)|
  | _ => 0

def extra (i : ℕ) : ℝ :=
  match p.kind i with
  | .nonphysical => dist (p.state i) (p.state (i+1))
  | _ => 0

/-- The family flag is true for w. It is ignored for contacts and
nonphysical jumps. -/
def wJump (i : ℕ) : ℝ :=
  match p.kind i with
  | .shock _ | .rare => if p.family i then p.root c (i+1) - p.root c i else 0
  | _ => 0

def J (cMax : ℝ) := 2 * Real.sqrt cMax * ∑ i ∈ Finset.range p.n, p.wJump c i

def V (w : Bool) := ∑ i ∈ Finset.range p.n, if p.family i = w then p.sound i else 0
def K := ∑ i ∈ Finset.range p.n, p.contact i
def E := ∑ i ∈ Finset.range p.n, p.extra i

def mean (i : ℕ) :=
  oriented (p.family i) ((c (p.state i) + c (p.state (i+1)))/2)

/-- The exact shock speed is stored separately from its perturbation.
For rarefactions the prescribed speed is the mean itself. -/
def Motion (B ε : ℝ) (i : ℕ) : Prop :=
  match p.kind i with
  | .shock s => |p.v (i+1) - s| ≤ ε ∧ |s - p.mean c i| ≤ B * |p.velocityJump i|^2
  | .rare => |p.v (i+1) - p.mean c i| ≤ ε
  | .contact => p.v (i+1) = 0
  | .nonphysical => |p.v (i+1)| ≤ B

/-- A boundary follows the characteristic of its assigned state or
a perturbed rarefaction of mesh size at most 2ε. The second state can
lie outside the strip. -/
def Boundary (B ε : ℝ) (j i : ℕ) : Prop :=
  p.v j = c (p.state i) ∨ ∃ other : State,
    |velocity other - velocity (p.state i)| ≤ 2*ε ∧
    |c other - c (p.state i)| ≤ B * |velocity other - velocity (p.state i)| ∧
    |p.v j - (c (p.state i) + c other)/2| ≤ ε

/-- Pointwise inputs only. The coefficient jump bound concerns √c,
before the speed factor and cancellation. -/
structure Local (B A ε : ℝ) : Prop where
  pos : ∀ i ≤ p.n, 0 < c (p.state i)
  inv : ∀ i ≤ p.n, |(p.root c i)⁻¹| ≤ B
  jump : ∀ i < p.n, |p.root c (i+1) - p.root c i| ≤
    B * (p.sound i + p.contact i + p.extra i)
  cap : ∀ i < p.n, p.sound i ≤ A
  motion : ∀ i < p.n, p.Motion c B ε i
  left : p.Boundary c B ε 0 0
  right : p.Boundary c B ε (p.n+1) p.n

variable {p c}

theorem Boundary.error {j i : ℕ} (h : p.Boundary c B ε j i) (hB : 0 ≤ B)
    (hε : 0 ≤ ε) (hi : |(p.root c i)⁻¹| ≤ B) :
    |p.edge c j i| ≤ (1+B)*B*ε := by
  have he : |p.v j - c (p.state i)| ≤ (1+B)*ε := by
    rcases h with h | ⟨other, hs, hj, hv⟩
    · rw [h, sub_self, abs_zero]
      positivity
    have hd := abs_sub_le (p.v j) ((c (p.state i) + c other)/2) (c (p.state i))
    rw [show (c (p.state i) + c other)/2 - c (p.state i) =
      (c other - c (p.state i))/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
    linarith only [hd, hv, hj, mul_le_mul_of_nonneg_left hs hB]
  rw [edge, abs_mul]
  exact (mul_le_mul he hi (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Individual acoustic, contact and nonphysical charges in the normalization
of `contribution`. In particular the perturbation cost is proportional to
the strength, even when the number of fronts is large. -/
theorem Local.front_error (h : p.Local c B A ε) (hB : 0 ≤ B) (i : ℕ) (hi : i < p.n) :
    |p.contribution c i - 2 * p.wJump c i| ≤
      B * p.contact i + soundRate B A ε * p.sound i + (B + B^4) * p.extra i := by
  have ha : 0 < p.root c i := Real.sqrt_pos.mpr (h.pos i hi.le)
  have hb : 0 < p.root c (i+1) := Real.sqrt_pos.mpr (h.pos _ hi)
  have ia := h.inv i hi.le
  have ib := h.inv (i+1) hi
  have hj := h.jump i hi
  have hm := h.motion i hi
  have hc := h.cap i hi
  have hs (σ : ℝ) (hσ : |σ| ≤ A) (hd : |p.root c (i+1) - p.root c i| ≤ B * |σ|)
      (hv : |p.v (i+1) - p.mean c i| ≤ ε + B * |σ|^2) :
      |p.contribution c i - 2 * (if p.family i then p.root c (i+1) - p.root c i else 0)| ≤
        soundRate B A ε * |σ| := by
    apply sound_error (p.family i) hB (abs_nonneg σ) hσ ha hb ia ib hd
    simpa only [mean, root, Real.sq_sqrt (h.pos i hi.le).le, Real.sq_sqrt (h.pos _ hi).le]
      using hv
  cases hk : p.kind i with
  | shock s =>
    simp only [Motion, wJump, contact, sound, extra, hk, mul_zero, zero_add, add_zero]
      at hj hm hc ⊢
    exact hs _ hc hj ((abs_sub_le _ s _).trans (add_le_add hm.1 hm.2))
  | rare =>
    simp only [Motion, wJump, contact, sound, extra, hk, mul_zero, zero_add, add_zero]
      at hj hm hc ⊢
    exact hs _ hc hj (hm.trans (le_add_of_nonneg_right (by positivity)))
  | contact =>
    simp only [Motion, hk] at hm
    simpa only [contribution, wJump, contact, sound, extra, hk, hm, zero_mul, mul_zero,
      sub_zero, zero_add, add_zero] using hj
  | nonphysical =>
    simp only [Motion, wJump, contact, sound, extra, hk, mul_zero, zero_add, add_zero,
      sub_zero] at hj hm ⊢
    have hr := reciprocal_jump ha hb ia ib hj
    unfold contribution
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hj (mul_le_mul hm hr (abs_nonneg _) hB)).trans_eq (by ring)

theorem sound_sum (p : Subflight) :
    ∑ i ∈ Finset.range p.n, p.sound i = p.V true + p.V false := by
  unfold V
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases p.family i <;> simp

theorem V_nonneg (p : Subflight) (w : Bool) : 0 ≤ p.V w := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold sound
  split_ifs
  · split <;> first | exact abs_nonneg _ | exact le_rfl
  · exact le_rfl

theorem K_nonneg (p : Subflight) : 0 ≤ p.K := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold contact
  split <;> first | exact abs_nonneg _ | exact le_rfl

/-- Before applying any smallness or total strength budget. Both
endpoint errors are paid once and the speed perturbations are paid
against the sum of absolute acoustic strengths. -/
theorem speed_charges (h : p.Cells U I) (ho : IsOpen I) (ht : t ∈ I)
    (hc : 0 ≤ cMax) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hL : p.Local c B A ε) :
    |deriv (p.D c cMax U) t - p.J c cMax| ≤ Real.sqrt cMax *
      (2 * ((1+B)*B*ε) + (B * p.K + soundRate B A ε * (p.V true + p.V false) +
        (B + B^4) * p.E)) := by
  have he : |p.edge c (p.n+1) p.n - p.edge c 0 0| ≤ 2 * ((1+B)*B*ε) := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hL.right.error hB hε (hL.inv _ le_rfl))
      (hL.left.error hB hε (hL.inv _ (Nat.zero_le _))))
  have hs := Finset.sum_le_sum (s := Finset.range p.n)
    (fun i hi => hL.front_error hB i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, p.sound_sum] at hs
  have hd : deriv (p.D c cMax U) t - p.J c cMax = Real.sqrt cMax *
      (p.edge c (p.n+1) p.n - p.edge c 0 0 +
        ∑ i ∈ Finset.range p.n, (p.contribution c i - 2 * p.wJump c i)) := by
    rw [h.deriv_eq ho ht hc hL.pos, J, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hd, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add he ((Finset.abs_sum_le_sum_abs ..).trans hs))) (Real.sqrt_nonneg _)

/-- A uniform coefficient for the contact, cubic and mesh terms,
respectively. M bounds the acoustic variation in the strip. -/
def speedConstant (cMax B M : ℝ) := Real.sqrt cMax *
  max B (max (B^3 * (B + B^2/2)) (2*(1+B)*B + B^3*M + (B + B^4)))

variable {L M : ℝ}

/-- Apply the acoustic variation and nonphysical mesh budgets only
after summing the local charges. -/
theorem hspeed (h : p.Cells U I) (ho : IsOpen I) (ht : t ∈ I)
    (hc : 0 ≤ cMax) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hloc : p.Local c B A ε)
    (hV : p.V true + p.V false ≤ M) (hE : p.E ≤ ε)
    (hL : speedConstant cMax B M ≤ L) :
    |deriv (p.D c cMax U) t - p.J c cMax| ≤
      L * (p.K + A^2 * (p.V true + p.V false) + ε) := by
  let C := B^3 * (B + B^2/2)
  let F := 2*(1+B)*B + B^3*M + (B + B^4)
  let R := Real.sqrt cMax
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have h₁ : R * B ≤ L :=
    (mul_le_mul_of_nonneg_left (le_max_left B (max C F)) hR).trans hL
  have h₂ : R * C ≤ L :=
    (mul_le_mul_of_nonneg_left ((le_max_left C F).trans (le_max_right B _)) hR).trans hL
  have h₃ : R * F ≤ L :=
    (mul_le_mul_of_nonneg_left ((le_max_right C F).trans (le_max_right B _)) hR).trans hL
  refine (speed_charges h ho ht hc hB hε hloc).trans ?_
  calc
    _ ≤ R * B * p.K + R * C * (A^2 * (p.V true + p.V false)) + R * F * ε := by
      have hv := mul_le_mul_of_nonneg_left hV (show 0 ≤ R*B^3*ε by positivity)
      have he := mul_le_mul_of_nonneg_left hE (show 0 ≤ R*(B+B^4) by positivity)
      unfold C F soundRate
      dsimp only [R] at hv he ⊢
      linarith only [hv, he]
    _ ≤ _ := by
      rw [mul_add L, mul_add L]
      have hv := add_nonneg (p.V_nonneg true) (p.V_nonneg false)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ p.K_nonneg)
        (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg _) hv)))
        (mul_le_mul_of_nonneg_right h₃ hε)

end Subflight

/-- The `hspeed` argument of `piece_of_front_errors` for a regular
subflight. The global functions only have to agree on the open piece. -/
theorem hspeed_of_subflight {I : Set ℝ} {D J w z k : ℝ → ℝ} {U : Flow}
    {p : Subflight} {c : State → ℝ} {cMax B A ε M L : ℝ}
    (ho : IsOpen I) (cells : p.Cells U I) (hc : 0 ≤ cMax) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hloc : p.Local c B A ε) (hV : p.V true + p.V false ≤ M) (hE : p.E ≤ ε)
    (hL : Subflight.speedConstant cMax B M ≤ L)
    (hD : EqOn D (p.D c cMax U) I) (hj : ∀ t ∈ I, J t = p.J c cMax)
    (hw : ∀ t ∈ I, w t = p.V true) (hz : ∀ t ∈ I, z t = p.V false)
    (hk : ∀ t ∈ I, k t = p.K) :
    ∀ t ∈ I, |deriv D t - J t| ≤ L * (k t + A ^ 2 * z t + A ^ 2 * w t + ε) := by
  intro t ht
  have he : D =ᶠ[𝓝 t] p.D c cMax U := by
    filter_upwards [ho.mem_nhds ht] with u hu
    exact hD hu
  rw [he.deriv_eq, hj t ht, hw t ht, hz t ht, hk t ht]
  exact (Subflight.hspeed cells ho ht hc hB hε hloc hV hE hL).trans_eq (by ring)

end Width
end PeriodicEuler
end
end
