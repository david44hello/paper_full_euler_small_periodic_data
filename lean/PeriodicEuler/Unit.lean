-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace UnitInteractions

set_option autoImplicit false

/-! Lemma 2.4, on any finite prefix of the interactions in one period.
The constant C ≥ 1 dominates the interaction constants and the relative
speeds in the crossing estimates. A and K bound sound and contact mass. -/

/-- Products for contact/sound, different sound families and one sound
family, followed by changes from superposition and decreases (including
cancellation), in each case for sound and contacts respectively. -/
structure Totals where
  X₁ : ℝ
  X₂ : ℝ
  X₃ : ℝ
  N : ℝ
  M : ℝ
  L : ℝ
  D : ℝ

/-- The two applications of Lemma 2.3. For X₁ add the two sound families,
each with mass bound A and decrease bound L. For X₂ both factors have
these bounds. There is no crossing estimate for X₃. -/
structure Crossings (A K C : ℝ) (t : Totals) : Prop where
  contacts : t.X₁ ≤ 2 * ((1 + C) * A * K + 2 * K * t.L + 2 * A * t.D)
  sounds : t.X₂ ≤ (1 + C) * A ^ 2 + 4 * A * t.L

/-- Scalar input from the interactions. The last bound allows the
separate estimates AL and A² + 2AL in the paper. -/
structure Interactions (A C : ℝ) (t : Totals) : Prop where
  x₁ : 0 ≤ t.X₁
  x₂ : 0 ≤ t.X₂
  x₃ : 0 ≤ t.X₃
  gain : 0 ≤ t.N
  sound : t.N ≤ C * (t.X₁ + A ^ 2 * t.X₂ + A * t.X₃)
  contacts : t.M ≤ C * (A ^ 2 * t.X₁ + A ^ 2 * t.X₂ + A * t.X₃)
  soundLoss : t.L ≤ A + 2 * t.N
  contactLoss : t.D ≤ C * A ^ 2 * t.X₁
  same : t.X₃ ≤ A ^ 2 + 3 * A * t.L

/-- The bounds of Lemma 2.4. In (ii), the initial sound mass plus all
births and increases is bounded by A + N, and the sum of contact maxima
by K + M. In (iii) the left sides are the crossing bounds for one curve
of strength one, with no decreases of its own. -/
structure Estimates (A K C : ℝ) (t : Totals) : Prop where
  contactProducts : t.X₁ ≤ 32 * C * K * A
  soundProducts : t.X₂ + t.X₃ ≤ 32 * C * A ^ 2
  soundChange : t.N ≤ 32 * C ^ 2 * (K + A ^ 2) * A
  contactChange : t.M ≤ 64 * C ^ 2 * A ^ 3
  soundSupply : A + t.N ≤ 2 * A
  contactMaxima : K + t.M ≤ K + 64 * C ^ 2 * A ^ 3
  soundLoss : t.L ≤ 3 * A
  contactLoss : t.D ≤ 32 * C ^ 2 * A ^ 3
  soundCurve : (1 + C) * A + 2 * t.L ≤ 8 * C * A
  contactCurve : (1 + C) * K + 2 * t.D ≤ 64 * C ^ 2 * (K + A ^ 3)

variable {A K C : ℝ} {t : Totals}

/-- Absorb the term from the weakening of contacts, retaining N. -/
theorem contact_feedback (hA : 0 ≤ A) (hK : 0 ≤ K) (hC : 1 ≤ C)
    (hsmall : 8 * C * A ^ 3 ≤ 1) (b : Crossings A K C t) (i : Interactions A C t) :
    t.X₁ ≤ 16 * C * K * (A + t.N) := by
  have h₁ := mul_le_mul_of_nonneg_right hsmall i.x₁
  have h₂ := mul_le_mul_of_nonneg_left i.contactLoss hA
  have h₃ := mul_le_mul_of_nonneg_left i.soundLoss hK
  have h₄ := mul_le_mul_of_nonneg_right hC (mul_nonneg hK hA)
  have h₅ := mul_le_mul_of_nonneg_right hC (mul_nonneg hK i.gain)
  linarith only [b.contacts, h₁, h₂, h₃, h₄, h₅]

/-- Bound both kinds of sound products before absorbing the gain. -/
theorem sound_feedback (hA : 0 ≤ A) (hC : 1 ≤ C)
    (b : Crossings A K C t) (i : Interactions A C t) :
    t.X₂ + t.X₃ ≤ 16 * C * A * (A + t.N) := by
  have h₁ := mul_le_mul_of_nonneg_left i.soundLoss hA
  have h₂ := mul_le_mul_of_nonneg_right hC (sq_nonneg A)
  have h₃ := mul_le_mul_of_nonneg_right hC (mul_nonneg hA i.gain)
  linarith only [b.sounds, i.same, h₁, h₂, h₃, sq_nonneg A, mul_nonneg hA i.gain]

/-- Lemma 2.4, quantitative scalar form. The smallness threshold depends
only on C. The proof never divides by a wave strength. -/
theorem absorb (hA : 0 ≤ A) (hK : 0 ≤ K) (hC : 1 ≤ C)
    (hsmall : 32 * C ^ 2 * (A + K) ≤ 1)
    (b : Crossings A K C t) (i : Interactions A C t) : Estimates A K C t := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hc₂ : C ≤ C ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_left hC hc
  have hca : C ^ 2 * A ≤ C ^ 2 * (A + K) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK) (sq_nonneg _)
  have ha : A ≤ 1 := by
    linarith only [hsmall, hca, hA, mul_le_mul_of_nonneg_right (hC.trans hc₂) hA]
  have hk : K ≤ 1 := by
    linarith only [hsmall, mul_nonneg (sq_nonneg C) hA, hK,
      mul_le_mul_of_nonneg_right (hC.trans hc₂) hK]
  have ha₂ : A ^ 2 ≤ A := by simpa [sq] using mul_le_mul_of_nonneg_left ha hA
  have ha₃ : A ^ 3 ≤ A := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ha₂ hA).trans (by simpa [sq] using ha₂)
  have hsmall₁ : 8 * C * A ^ 3 ≤ 1 := by
    linarith only [hsmall, hca, mul_le_mul hc₂ ha₃ (pow_nonneg hA 3) (sq_nonneg C)]
  have h₁ := contact_feedback hA hK hC hsmall₁ b i
  have h₂₃ := sound_feedback hA hC b i
  have hweight : A ^ 2 * t.X₂ + A * t.X₃ ≤ A * (t.X₂ + t.X₃) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha₂ i.x₂) le_rfl
  have hg : t.N ≤ 16 * C ^ 2 * (K + A ^ 2) * (A + t.N) := calc
    t.N ≤ C * (t.X₁ + (A ^ 2 * t.X₂ + A * t.X₃)) := by rw [← add_assoc]; exact i.sound
    _ ≤ C * (16 * C * K * (A + t.N) + A * (16 * C * A * (A + t.N))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁
        (hweight.trans (mul_le_mul_of_nonneg_left h₂₃ hA))) hc
    _ = _ := by ring
  have hs : 32 * C ^ 2 * (K + A ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [ha₂] : K + A ^ 2 ≤ A + K)
      (by positivity : 0 ≤ 32 * C ^ 2)).trans hsmall
  have supply : A + t.N ≤ 2 * A := by
    linarith only [hg, mul_le_mul_of_nonneg_right hs (add_nonneg hA i.gain)]
  have hN : t.N ≤ 32 * C ^ 2 * (K + A ^ 2) * A := by
    linarith only [hg, mul_le_mul_of_nonneg_left supply
      (by positivity : 0 ≤ 16 * C ^ 2 * (K + A ^ 2))]
  have hx : t.X₁ ≤ 32 * C * K * A := by
    linarith only [h₁, mul_le_mul_of_nonneg_left supply (by positivity : 0 ≤ 16 * C * K)]
  have hy : t.X₂ + t.X₃ ≤ 32 * C * A ^ 2 := by
    linarith only [h₂₃, mul_le_mul_of_nonneg_left supply (by positivity : 0 ≤ 16 * C * A)]
  have hL : t.L ≤ 3 * A := by linarith only [i.soundLoss, supply]
  have hD : C * A ^ 2 * t.X₁ ≤ 32 * C ^ 2 * A ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C * A ^ 2),
      mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 32 * C ^ 2 * A ^ 3)]
  have hM : t.M ≤ 64 * C ^ 2 * A ^ 3 := by
    linarith only [i.contacts, hD,
      mul_le_mul_of_nonneg_left (hweight.trans (mul_le_mul_of_nonneg_left hy hA)) hc]
  have hd := i.contactLoss.trans hD
  refine ⟨hx, hy, hN, hM, supply, by linarith only [hM], hL, hd, ?_, ?_⟩
  · linarith only [hL, mul_le_mul_of_nonneg_right hC hA]
  · linarith only [hd, hK, mul_le_mul_of_nonneg_right hC hK,
      mul_le_mul_of_nonneg_right hc₂ hK]

/-- The decrease in a square, charging only positive losses. Capping the
outgoing mass at the incoming mass also covers a split at birth (p = 0). -/
theorem square_drop {p : ℝ} (h : p ≤ A) (q : ℝ) :
    p ^ 2 - min p q ^ 2 ≤ 2 * A * max (p - q) 0 := by
  rcases le_total p q with h' | h'
  · rw [min_eq_left h', max_eq_right (sub_nonpos.mpr h')]
    simp
  · rw [min_eq_right h', max_eq_left (sub_nonneg.mpr h')]
    have hb : p + q ≤ 2 * A := by linarith only [h, h']
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h')]

/-- For opposite signs the exact superposition loss alone pays for the
product. This includes the case of complete cancellation. -/
theorem opposite_product {x y : ℝ} (hxy : x * y ≤ 0) (h : |x| + |y| ≤ A) :
    2 * |x * y| ≤ A * (|x| + |y| - |x + y|) := by
  have hd := square_drop h |x + y|
  rw [min_eq_right (abs_add_le x y), max_eq_left (sub_nonneg.mpr (abs_add_le x y)),
    sq_abs] at hd
  have hp : |x| * |y| = -(x * y) := by rw [← abs_mul, abs_of_nonpos hxy]
  rw [abs_of_nonpos hxy]
  linarith only [hd, hp, sq_abs x, sq_abs y]

/-- The square of the sum of the two incoming magnitudes contains
twice the product. Using all sound squares handles both signs at once. -/
theorem pair_square {x y : ℝ} (u : ℝ) (h : |x| + |y| ≤ A) :
    2 * |x * y| ≤ min (|x| + |y|) |u| ^ 2 - x ^ 2 - y ^ 2 +
      2 * A * max (|x| + |y| - |u|) 0 := by
  rw [abs_mul]
  linarith only [sq_abs x, sq_abs y,
    square_drop h |u|]

/-- Choose the first family at each event to include one incoming sound
wave. Its incoming signed strengths are x,y, the other family's is z and
the incoming contact is k. Missing fronts have strength zero. The outputs
u,v,l are the two signed sound strengths and the signed contact. Count a
new rarefaction fan by its total strength. -/
structure Event where
  x : ℝ
  y : ℝ
  z : ℝ
  k : ℝ
  u : ℝ
  v : ℝ
  l : ℝ

namespace Event

def X₁ (e : Event) := |e.k * e.x|
def X₂ (e : Event) := |e.x * e.z|
def X₃ (e : Event) := |e.x * e.y|
def N (e : Event) := |e.u - (e.x + e.y)| + |e.v - e.z|
def M (e : Event) := |e.l - e.k|
def L (e : Event) := max (|e.x| + |e.y| - |e.u|) 0 + max (|e.z| - |e.v|) 0
def D (e : Event) := max (|e.k| - |e.l|) 0
def increase (e : Event) := max (|e.u| - (|e.x| + |e.y|)) 0 + max (|e.v| - |e.z|) 0
def massChange (e : Event) := |e.u| + |e.v| - (|e.x| + |e.y| + |e.z|)

/-- Lower bound for the increment of the sum of all sound squares.
A family with incoming mass has at most one outgoing front. A family
with no incoming mass contributes zero here even if it emits a fan. -/
def squareChange (e : Event) :=
  min (|e.x| + |e.y|) |e.u| ^ 2 - e.x ^ 2 - e.y ^ 2 +
  (min |e.z| |e.v| ^ 2 - e.z ^ 2)

variable {e : Event}

theorem square_bound (h : |e.x| + |e.y| + |e.z| ≤ A) :
    2 * e.X₃ ≤ e.squareChange + 2 * A * e.L := by
  have hxy : |e.x| + |e.y| ≤ A := (le_add_of_nonneg_right (abs_nonneg e.z)).trans h
  have hz : |e.z| ≤ A := (le_add_of_nonneg_left (by positivity : 0 ≤ |e.x| + |e.y|)).trans h
  unfold X₃ squareChange L
  linarith only [pair_square e.u hxy, sq_abs e.z,
    square_drop hz |e.v|]

theorem increase_le (e : Event) : e.increase ≤ e.N := by
  unfold increase N
  refine add_le_add (max_le ?_ (abs_nonneg _)) (max_le ?_ (abs_nonneg _))
  · exact (sub_le_sub_left (abs_add_le e.x e.y) _).trans (abs_sub_abs_le_abs_sub _ _)
  · exact abs_sub_abs_le_abs_sub _ _

theorem balance (e : Event) : e.massChange = e.increase - e.L := by
  have aux (a b : ℝ) : a - b = max (a - b) 0 - max (b - a) 0 := by
    rcases le_total a b with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  unfold massChange increase L
  linarith only [aux |e.u| (|e.x| + |e.y|), aux |e.v| |e.z|]

/-- The three estimates of Lemma 2.1, including the zero-error case
of the simplified solver. -/
inductive Solver (C : ℝ) (e : Event) : Prop where
  | contact (hy : e.y = 0) (hz : e.z = 0)
      (hs : |e.u - e.x| + |e.v| ≤ C * |e.k * e.x|)
      (hk : |e.l - e.k| ≤ C * |e.k| * |e.x| ^ 3)
  | different (hy : e.y = 0) (hk : e.k = 0)
      (hs : |e.u - e.x| + |e.v - e.z| + |e.l| ≤
        C * |e.x * e.z| * (e.x ^ 2 + e.z ^ 2))
  | same (hz : e.z = 0) (hk : e.k = 0)
      (hs : |e.u - (e.x + e.y)| + |e.v| + |e.l| ≤
        C * |e.x * e.y| * (|e.x| + |e.y|))

/-- Preserve the extra A² on contact changes. Only the contact/sound
case can contribute to contact losses. -/
theorem bounds (hC : 0 ≤ C) (ha : |e.x| + |e.y| + |e.z| ≤ A) (hs : Solver C e) :
    e.N ≤ C * (e.X₁ + A ^ 2 * e.X₂ + A * e.X₃) ∧
    e.M ≤ C * (A ^ 2 * e.X₁ + A ^ 2 * e.X₂ + A * e.X₃) ∧
    e.D ≤ C * A ^ 2 * e.X₁ := by
  have hxy : |e.x| + |e.y| ≤ A := (le_add_of_nonneg_right (abs_nonneg e.z)).trans ha
  cases hs with
  | contact hy hz hs hk =>
    have hx : |e.x| ≤ A := (le_add_of_nonneg_right (abs_nonneg e.y)).trans hxy
    have hM : |e.l - e.k| ≤ C * A ^ 2 * |e.k * e.x| := calc
      _ ≤ C * |e.k| * |e.x| ^ 3 := hk
      _ = C * |e.k * e.x| * |e.x| ^ 2 := by rw [abs_mul]; ring
      _ ≤ C * |e.k * e.x| * A ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by positivity)
      _ = _ := by ring
    simp only [N, M, D, X₁, X₂, X₃, hy, hz, mul_zero, add_zero, abs_zero, sub_zero]
    refine ⟨hs, by linarith only [hM], (max_le ?_ (abs_nonneg _)).trans hM⟩
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  | different hy hk hs =>
    have hxz : |e.x| + |e.z| ≤ A := by linarith only [ha, abs_nonneg e.y]
    have hsq : e.x ^ 2 + e.z ^ 2 ≤ A ^ 2 := by
      linarith only [sq_abs e.x, sq_abs e.z, mul_nonneg (abs_nonneg e.x) (abs_nonneg e.z),
        pow_le_pow_left₀ (by positivity : 0 ≤ |e.x| + |e.z|) hxz 2]
    have h := hs.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    simp only [N, M, D, X₁, X₂, X₃, hy, hk, mul_zero, zero_mul, add_zero, zero_add,
      abs_zero, sub_zero, zero_sub, max_eq_right (neg_nonpos.mpr (abs_nonneg e.l))]
    exact ⟨by linarith only [h, abs_nonneg e.l],
      by linarith only [h, abs_nonneg (e.u - e.x), abs_nonneg (e.v - e.z)], le_rfl⟩
  | same hz hk hs =>
    have h := hs.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
    simp only [N, M, D, X₁, X₂, X₃, hz, hk, mul_zero, zero_mul, add_zero, zero_add,
      abs_zero, sub_zero, zero_sub, max_eq_right (neg_nonpos.mpr (abs_nonneg e.l))]
    exact ⟨by linarith only [h, abs_nonneg e.l],
      by linarith only [h, abs_nonneg (e.u - (e.x + e.y)), abs_nonneg e.v], le_rfl⟩

end Event

/-- Sound fronts in one period, with neither positions nor family
labels needed for the mass and square calculations. -/
def mass (s : Multiset ℝ) : ℝ := (s.map abs).sum
def squares (s : Multiset ℝ) : ℝ := (s.map (fun x => x ^ 2)).sum

/-- A missing front contributes no entry. -/
def front (x : ℝ) : Multiset ℝ := if x = 0 then 0 else {x}

@[simp] theorem mass_add (s t : Multiset ℝ) : mass (s + t) = mass s + mass t := by
  simp [mass]

@[simp] theorem squares_add (s t : Multiset ℝ) :
    squares (s + t) = squares s + squares t := by simp [squares]

@[simp] theorem mass_front (x : ℝ) : mass (front x) = |x| := by
  by_cases hx : x = 0 <;> simp [front, hx, mass]

@[simp] theorem squares_front (x : ℝ) : squares (front x) = x ^ 2 := by
  by_cases hx : x = 0 <;> simp [front, hx, squares]

theorem mass_nonneg (s : Multiset ℝ) : 0 ≤ mass s := by
  induction s using Multiset.induction_on with
  | empty => simp [mass]
  | cons x s ih => simpa [mass] using add_nonneg (abs_nonneg x) ih

theorem squares_bounds (s : Multiset ℝ) : 0 ≤ squares s ∧ squares s ≤ mass s ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [mass, squares]
  | cons x s ih =>
    rw [show squares (x ::ₘ s) = x ^ 2 + squares s by simp [squares],
      show mass (x ::ₘ s) = |x| + mass s by simp [mass]]
    refine ⟨add_nonneg (sq_nonneg x) ih.1, ?_⟩
    linarith only [ih.2, sq_abs x, mul_nonneg (abs_nonneg x) (mass_nonneg s)]

/-- A family with incoming mass p has at most one outgoing front.
When p vanishes, allow a new fan with total strength |u|. -/
structure Output (p u : ℝ) (s : Multiset ℝ) : Prop where
  total : mass s = |u|
  continuing : p ≠ 0 → s = front u

theorem Output.lower {p u : ℝ} {s : Multiset ℝ} (h : Output p u s) (hp : 0 ≤ p) :
    min p |u| ^ 2 ≤ squares s := by
  by_cases he : p = 0
  · rw [he, min_eq_left (abs_nonneg _)]
    simpa using (squares_bounds s).1
  · rw [h.continuing he, squares_front]
    exact (pow_le_pow_left₀ (le_min hp (abs_nonneg u)) (min_le_right p |u|) 2).trans_eq
      (sq_abs _)

/-- One binary event changing the sound fronts. The untouched multiset r
is shared by the two sides. -/
inductive Event.Step (e : Event) : Multiset ℝ → Multiset ℝ → Prop where
  | mk (r s t : Multiset ℝ) (hu : Output (|e.x| + |e.y|) e.u s) (hv : Output |e.z| e.v t) :
      e.Step (front e.x + front e.y + front e.z + r) (s + t + r)

theorem Event.Step.account {e : Event} {s t : Multiset ℝ}
    (h : e.Step s t) (ha : mass s ≤ A) :
    |e.x| + |e.y| + |e.z| ≤ A ∧
    mass t - mass s = e.increase - e.L ∧
    2 * e.X₃ ≤ squares t - squares s + 2 * A * e.L := by
  cases h with
  | mk r s t hu hv =>
    simp only [mass_add, mass_front, hu.total, hv.total, squares_add, squares_front] at ha ⊢
    have hxyz : |e.x| + |e.y| + |e.z| ≤ A := by linarith only [ha, mass_nonneg r]
    refine ⟨hxyz, ?_, ?_⟩
    · rw [← e.balance]
      unfold Event.massChange
      ring
    · have he := Event.square_bound hxyz
      unfold Event.squareChange at he
      linarith only [he, hu.lower (by positivity), hv.lower (abs_nonneg _)]

open Finset

/-- Sums on the first n physical interactions, counting births in the
increases. Nonphysical crossings leave physical strengths unchanged. -/
def totals (f : ℕ → Event) (n : ℕ) : Totals where
  X₁ := ∑ j ∈ range n, (f j).X₁
  X₂ := ∑ j ∈ range n, (f j).X₂
  X₃ := ∑ j ∈ range n, (f j).X₃
  N := ∑ j ∈ range n, (f j).N
  M := ∑ j ∈ range n, (f j).M
  L := ∑ j ∈ range n, (f j).L
  D := ∑ j ∈ range n, (f j).D

/-- The hypotheses needed from the front tracking construction in addition
to crossings. The event numbered j changes state j into state j + 1. -/
structure Prefix (A C : ℝ) (f : ℕ → Event) (w : ℕ → Multiset ℝ) (n : ℕ) : Prop where
  size : ∀ j ≤ n, mass (w j) ≤ A
  step : ∀ j < n, (f j).Step (w j) (w (j + 1))
  solver : ∀ j < n, Event.Solver C (f j)

variable {f : ℕ → Event} {w : ℕ → Multiset ℝ} {n : ℕ}

theorem increase_sum (f : ℕ → Event) (n : ℕ) :
    (∑ j ∈ range n, (f j).increase) ≤ (totals f n).N :=
  sum_le_sum fun j _ => (f j).increase_le

/-- Telescoping the sound mass and the sum of all sound squares gives
the loss bound and a stronger estimate than the split into shock pairs
and opposite-sign pairs in Lemma 2.4. -/
theorem Prefix.telescope (p : Prefix A C f w n) :
    (totals f n).L ≤ A + (totals f n).N ∧
    2 * (totals f n).X₃ ≤ A ^ 2 + 2 * A * (totals f n).L := by
  have step (j : ℕ) (hj : j ∈ range n) :=
    (p.step j (mem_range.mp hj)).account (p.size j (mem_range.mp hj).le)
  have hm := sum_congr (s₁ := range n) rfl (fun j hj => (step j hj).2.1)
  have hs := sum_le_sum (s := range n) (fun j hj => (step j hj).2.2)
  rw [sum_range_sub (fun j => mass (w j)), sum_sub_distrib] at hm
  rw [← mul_sum, sum_add_distrib, sum_range_sub (fun j => squares (w j)), ← mul_sum] at hs
  have hsq := (squares_bounds (w n)).2.trans
    (pow_le_pow_left₀ (mass_nonneg _) (p.size n le_rfl) 2)
  have hi := increase_sum f n
  simp only [totals] at hi ⊢
  constructor
  · linarith only [hm, hi, p.size 0 (Nat.zero_le n), mass_nonneg (w n)]
  · linarith only [hs, hsq, (squares_bounds (w 0)).1]

/-- Sum all three local estimates with their respective powers of A. -/
theorem Prefix.aggregate (p : Prefix A C f w n) (hC : 0 ≤ C) :
    Interactions A C (totals f n) := by
  have hb (j : ℕ) (hj : j ∈ range n) :=
    Event.bounds hC ((p.step j (mem_range.mp hj)).account (p.size j (mem_range.mp hj).le)).1
      (p.solver j (mem_range.mp hj))
  have hN : 0 ≤ (totals f n).N := by
    simp only [totals, Event.N]
    exact sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hL : 0 ≤ (totals f n).L := by
    simp only [totals, Event.L]
    exact sum_nonneg fun j _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hA : 0 ≤ A := (mass_nonneg _).trans (p.size 0 (Nat.zero_le n))
  obtain ⟨hl, hx⟩ := p.telescope
  refine ⟨?_, ?_, ?_, hN, ?_, ?_, by linarith only [hl, hN], ?_, ?_⟩
  · simp only [totals, Event.X₁]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · simp only [totals, Event.X₂]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · simp only [totals, Event.X₃]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · simpa only [totals, sum_add_distrib, ← mul_sum] using
      sum_le_sum (s := range n) (fun j hj => (hb j hj).1)
  · simpa only [totals, sum_add_distrib, ← mul_sum] using
      sum_le_sum (s := range n) (fun j hj => (hb j hj).2.1)
  · simpa only [totals, ← mul_sum] using
      sum_le_sum (s := range n) (fun j hj => (hb j hj).2.2)
  · linarith only [hx, sq_nonneg A, mul_nonneg hA hL]

/-- Lemma 2.3 applied separately to each of the two sound families
against contacts and once to the two sound families against each other. -/
theorem Crossings.of_families {xw xz : ℝ} (split : t.X₁ = xw + xz)
    (hw : xw ≤ (1 + C) * A * K + 2 * K * t.L + 2 * A * t.D)
    (hz : xz ≤ (1 + C) * A * K + 2 * K * t.L + 2 * A * t.D)
    (hwz : t.X₂ ≤ (1 + C) * A * A + 2 * A * t.L + 2 * A * t.L) :
    Crossings A K C t := by
  exact ⟨by linarith only [split, hw, hz], by linarith only [hwz]⟩

/-- Lemma 2.4 on every finite prefix, including the empty one. -/
theorem unit_interactions (p : Prefix A C f w n) (hK : 0 ≤ K) (hC : 1 ≤ C)
    (hsmall : 32 * C ^ 2 * (A + K) ≤ 1) (b : Crossings A K C (totals f n)) :
    Estimates A K C (totals f n) :=
  absorb ((mass_nonneg _).trans (p.size 0 (Nat.zero_le n))) hK hC hsmall b
    (p.aggregate (zero_le_one.trans hC))

/-- Initial mass plus all increases, counting new waves at birth. -/
theorem Estimates.supply (h : Estimates A K C (totals f n)) (h₀ : mass (w 0) ≤ A) :
    mass (w 0) + ∑ j ∈ range n, (f j).increase ≤ 2 * A :=
  (add_le_add h₀ (increase_sum f n)).trans h.soundSupply

/-- Specialize Lemma 2.3 to a fixed curve, or a fixed contact for the
sound estimate. Its prescribed unit weight has zero loss. -/
theorem Estimates.curves (h : Estimates A K C t) {s k : ℝ}
    (hs : s ≤ (1 + C) * A * 1 + 2 * 1 * t.L + 2 * A * 0)
    (hk : k ≤ (1 + C) * K * 1 + 2 * 1 * t.D + 2 * K * 0) :
    s ≤ 8 * C * A ∧ k ≤ 64 * C ^ 2 * (K + A ^ 3) := by
  simp only [mul_one, mul_zero, add_zero] at hs hk
  exact ⟨hs.trans h.soundCurve, hk.trans h.contactCurve⟩

/-- Give each contact a label for its lifetime, with signed strength zero
outside it. At a step only the contact of that interaction can change,
including from zero at birth. Each label may peak at a different time. -/
theorem Estimates.contact_peaks (h : Estimates A K C (totals f n))
    {ι : Type*} (I : Finset ι) (k : ℕ → ι → ℝ)
    (h₀ : ∑ i ∈ I, |k 0 i| ≤ K)
    (change : ∀ j < n, ∑ i ∈ I, |k (j + 1) i - k j i| ≤ (f j).M) :
    (∑ i ∈ I, (range (n + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos n)⟩
      (fun j => |k j i|)) ≤ K + 64 * C ^ 2 * A ^ 3 := by
  have peak (i : ι) (m : ℕ) (hm : m ≤ n) :
      |k m i| ≤ |k 0 i| + ∑ j ∈ range n, |k (j + 1) i - k j i| := calc
    _ = |k 0 i| + ∑ j ∈ range m, (|k (j + 1) i| - |k j i|) := by
      rw [sum_range_sub (fun j => |k j i|)]
      ring
    _ ≤ |k 0 i| + ∑ j ∈ range m, |k (j + 1) i - k j i| :=
      add_le_add le_rfl (sum_le_sum fun j _ => abs_sub_abs_le_abs_sub _ _)
    _ ≤ _ := add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono hm)
      fun _ _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ i ∈ I, (|k 0 i| + ∑ j ∈ range n, |k (j + 1) i - k j i|) := by
      refine sum_le_sum fun i _ => sup'_le _ _ ?_
      exact fun m hm => peak i m (Nat.le_of_lt_succ (mem_range.mp hm))
    _ ≤ K + (totals f n).M := by
      rw [sum_add_distrib, sum_comm]
      exact add_le_add h₀ (sum_le_sum fun j hj => change j (mem_range.mp hj))
    _ ≤ _ := h.contactMaxima

/-- The total product bound at the start of the proof of Lemma 2.5. -/
theorem Estimates.physical_products (h : Estimates A K C t)
    {Δ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hC : 0 ≤ C) (hΔ : A + K ≤ Δ) :
    t.X₁ + t.X₂ + t.X₃ ≤ 32 * C * Δ ^ 2 := by
  have hprod := mul_le_mul hΔ ((le_add_of_nonneg_right hK).trans hΔ) hA
    ((add_nonneg hA hK).trans hΔ)
  linarith only [h.contactProducts, h.soundProducts, mul_le_mul_of_nonneg_left hprod hC]

end UnitInteractions
end PeriodicEuler
end
end
