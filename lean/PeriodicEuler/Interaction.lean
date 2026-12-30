-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Unit

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Interaction

set_option autoImplicit false

/-! Lemma 2.1. The state space can be the Euler chart. We use a common
bound L for derivatives, smooth shock factors and state displacements.
The comparison of jumps across the two paths is an explicit input. -/

variable {L δ x y : ℝ}

/-- A local Lipschitz bound on the derivative of a two-variable map.
Only the rectangle between the axes and the given point is used. -/
structure Regular (F : ℝ × ℝ → ℝ) (L x y : ℝ) : Prop where
  diff : ∀ p ∈ uIcc 0 x ×ˢ uIcc 0 y, DifferentiableAt ℝ F p
  lip : ∀ p ∈ uIcc 0 x ×ˢ uIcc 0 y, ∀ q ∈ uIcc 0 x ×ˢ uIcc 0 y,
    ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖

/-- Mean value applied to the difference of the vertical slices. -/
theorem Regular.rectangle {F : ℝ × ℝ → ℝ} (h : Regular F L x y) :
    |(F (x,y) - F (0,y)) - (F (x,0) - F (0,0))| ≤ L * |x * y| := by
  let f (t : ℝ) := F (x,t) - F (0,t)
  let d (t : ℝ) := fderiv ℝ F (x,t) - fderiv ℝ F (0,t)
  have slice (a : ℝ) (ha : a ∈ uIcc 0 x) (t : ℝ) (ht : t ∈ uIcc 0 y) :
      HasDerivAt (fun s => F (a,s)) (fderiv ℝ F (a,t) (0,1)) t :=
    (h.diff (a,t) ⟨ha, ht⟩).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id' t))
  have hd (t : ℝ) (ht : t ∈ uIcc 0 y) :
      HasDerivWithinAt f (d t (0,1)) (uIcc 0 y) t :=
    ((slice x right_mem_uIcc t ht).sub (slice 0 left_mem_uIcc t ht)).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ uIcc 0 y) : ‖d t (0,1)‖ ≤ L * |x| := by
    have hL := h.lip (x,t) ⟨right_mem_uIcc, ht⟩ (0,t) ⟨left_mem_uIcc, ht⟩
    refine ((d t).le_opNorm (0,1)).trans ?_
    simpa [d, Prod.norm_def, Real.norm_eq_abs] using hL
  have hm := (convex_uIcc (𝕜 := ℝ) 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => d t (0,1)) hd hb left_mem_uIcc right_mem_uIcc
  simpa only [f, Real.norm_eq_abs, sub_zero, abs_mul, mul_assoc] using hm

/-- A scalar solver defect at fixed left state, with both one-wave
consistency identities. No product estimate is assumed. -/
def Axes (L x y q : ℝ) : Prop :=
  ∃ F, Regular F L x y ∧ (∀ t ∈ uIcc 0 x, F (t,0) = 0) ∧
    (∀ t ∈ uIcc 0 y, F (0,t) = 0) ∧ F (x,y) = q

theorem Axes.bound {q : ℝ} (h : Axes L x y q) : |q| ≤ L * |x * y| := by
  obtain ⟨F, hf, h₁, h₂, rfl⟩ := h
  simpa only [h₁ x right_mem_uIcc, h₂ y right_mem_uIcc, h₁ 0 left_mem_uIcc,
    sub_zero] using hf.rectangle

/-- The shock size vanishes identically on rarefactions. -/
def shock (x : ℝ) := max (-x) 0

theorem shock_bounds (x : ℝ) : 0 ≤ shock x ∧ shock x ≤ |x| :=
  ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩

theorem shock_lip (x y : ℝ) : |shock x - shock y| ≤ |x - y| := by
  simpa only [shock, neg_sub_neg, abs_sub_comm y x] using abs_max_sub_max_le_abs (-x) (-y) 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- Smooth coefficient in the shock-size coordinate on a local state
chart. We only need the quantitative C¹ data of the smooth factor. -/
structure Cubic (Ω : Set E) (δ L : ℝ) where
  factor : ℝ × E → ℝ
  convex : Convex ℝ Ω
  bound : ∀ p ∈ Icc 0 δ ×ˢ Ω, |factor p| ≤ L
  diff : ∀ p ∈ Icc 0 δ ×ˢ Ω, DifferentiableAt ℝ factor p
  deriv : ∀ p ∈ Icc 0 δ ×ˢ Ω, ‖fderiv ℝ factor p‖ ≤ L

namespace Cubic

variable (g : Cubic Ω δ L) {U V : E}

def jump (x : ℝ) (U : E) := shock x ^ 3 * g.factor (shock x, U)

@[simp] theorem rarefaction (hx : 0 ≤ x) (U : E) : g.jump x U = 0 := by
  simp [jump, shock, max_eq_right (neg_nonpos.mpr hx)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem mem (hx : |x| ≤ δ) (hu : U ∈ Ω) : (shock x, U) ∈ Icc 0 δ ×ˢ Ω :=
  ⟨⟨(shock_bounds x).1, (shock_bounds x).2.trans hx⟩, hu⟩

theorem size (hx : |x| ≤ δ) (hu : U ∈ Ω) : |g.jump x U| ≤ L * |x| ^ 3 := by
  rw [jump, abs_mul, abs_pow, abs_of_nonneg (shock_bounds x).1, mul_comm]
  exact mul_le_mul (g.bound _ (mem hx hu))
    (pow_le_pow_left₀ (shock_bounds x).1 (shock_bounds x).2 3)
    (pow_nonneg (shock_bounds x).1 3) ((abs_nonneg _).trans (g.bound _ (mem hx hu)))

theorem state (hx : |x| ≤ δ) (hu : U ∈ Ω) (hv : V ∈ Ω) :
    |g.jump x U - g.jump x V| ≤ L * |x| ^ 3 * dist U V := by
  have h := ((convex_Icc 0 δ).prod g.convex).norm_image_sub_le_of_norm_fderiv_le
    g.diff g.deriv (mem hx hv) (mem hx hu)
  have hb : |g.factor (shock x,U) - g.factor (shock x,V)| ≤ L * dist U V := by
    simpa [Prod.norm_def, Real.norm_eq_abs, dist_eq_norm] using h
  rw [jump, jump, ← mul_sub, abs_mul, abs_pow, abs_of_nonneg (shock_bounds x).1,
    mul_right_comm L, mul_comm (L * dist U V)]
  exact mul_le_mul (pow_le_pow_left₀ (shock_bounds x).1 (shock_bounds x).2 3) hb
    (abs_nonneg _) (by positivity)

private theorem cube_diff {R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |shock x ^ 3 - shock y ^ 3| ≤ 3 * R ^ 2 * |x - y| := by
  obtain ⟨hx₀,hx₁⟩ := shock_bounds x
  obtain ⟨hy₀,hy₁⟩ := shock_bounds y
  have hR := hx₀.trans (hx₁.trans hx)
  have hq : shock x ^ 2 + shock x * shock y + shock y ^ 2 ≤ 3 * R ^ 2 := by
    linarith only [pow_le_pow_left₀ hx₀ (hx₁.trans hx) 2,
      pow_le_pow_left₀ hy₀ (hy₁.trans hy) 2, mul_le_mul (hx₁.trans hx) (hy₁.trans hy) hy₀ hR]
  rw [show shock x ^ 3 - shock y ^ 3 =
    (shock x ^ 2 + shock x * shock y + shock y ^ 2) * (shock x - shock y) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ shock x ^ 2 + shock x * shock y + shock y ^ 2)]
  exact mul_le_mul hq (shock_lip x y) (abs_nonneg _) (by positivity)

/-- The strength derivative is quadratic, even on segments crossing zero.
R can be smaller than the chart radius. -/
theorem strength {R : ℝ} (hL : 0 ≤ L) (hr : R ≤ 1) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hxd : |x| ≤ δ) (hyd : |y| ≤ δ) (hu : U ∈ Ω) :
    |g.jump x U - g.jump y U| ≤ 4 * L * R ^ 2 * |x - y| := by
  have h := ((convex_Icc 0 δ).prod g.convex).norm_image_sub_le_of_norm_fderiv_le
    g.diff g.deriv (mem hyd hu) (mem hxd hu)
  have hb : |g.factor (shock x,U) - g.factor (shock y,U)| ≤ L * |x - y| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (shock_lip x y) hL)
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  have hR := (abs_nonneg x).trans hx
  have hpow : |shock y ^ 3| ≤ R ^ 2 := by
    rw [abs_pow, abs_of_nonneg (shock_bounds y).1]
    refine (pow_le_pow_left₀ (shock_bounds y).1 ((shock_bounds y).2.trans hy) 3).trans ?_
    simpa only [pow_succ R 2, mul_one] using mul_le_mul_of_nonneg_left hr (sq_nonneg R)
  calc
    _ = |(shock x ^ 3 - shock y ^ 3) * g.factor (shock x,U) +
          shock y ^ 3 * (g.factor (shock x,U) - g.factor (shock y,U))| := by
      unfold jump
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul (cube_diff hx hy) (g.bound _ (mem hxd hu))
        (abs_nonneg _) (by positivity)) (mul_le_mul hpow hb (abs_nonneg _) (sq_nonneg _))).trans ?_
      exact le_of_eq (by ring))

private theorem cancel_ordered (hL : 0 ≤ L) (hδ : δ ≤ 1) (hu : U ∈ Ω)
    (hs : |x| + |y| ≤ δ) (hxy : |y| ≤ |x|) :
    |g.jump (x + y) U - g.jump x U - g.jump y U| ≤
      10 * L * |x * y| * (|x| + |y|) := by
  have hx : |x| ≤ |x| + |y| := le_add_of_nonneg_right (abs_nonneg _)
  have hy := hxy.trans hx
  have hd := g.strength hL (hs.trans hδ) (abs_add_le x y) hx
    ((abs_add_le x y).trans hs) (hx.trans hs) hu
  rw [add_sub_cancel_left] at hd
  have he : |g.jump y U| ≤ L * (|x| + |y|) ^ 2 * |y| := by
    refine (g.size (hy.trans hs) hu).trans ?_
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy 2) hL) (abs_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add hd he).trans ?_)
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add le_rfl hxy :
    |x| + |y| ≤ |x| + |x|) (by positivity : 0 ≤ L * |y| * (|x| + |y|))]

/-- Cubic cancellation for two shocks, a shock and a rarefaction in
either order (including exact cancellation), or two rarefactions.
Compare the sum with the larger input, changing strength by the smaller. -/
theorem cancel (hL : 0 ≤ L) (hδ : δ ≤ 1) (hu : U ∈ Ω) (hs : |x| + |y| ≤ δ) :
    |g.jump (x + y) U - g.jump x U - g.jump y U| ≤
      10 * L * |x * y| * (|x| + |y|) := by
  rcases le_total |y| |x| with h | h
  · exact g.cancel_ordered hL hδ hu hs h
  · rw [add_comm x y, sub_right_comm, mul_comm x y, add_comm |x| |y|]
    exact g.cancel_ordered hL hδ hu ((add_comm _ _).le.trans hs) h

end Cubic

/-- A uniform chart size for all three interactions. -/
structure Scale (L δ : ℝ) : Prop where
  one : 1 ≤ L
  nonneg : 0 ≤ δ
  small : 42 * L ^ 2 * δ ≤ 1

namespace Scale

variable (h : Scale L δ)
include h

theorem pos : 0 ≤ L := zero_le_one.trans h.one

theorem sq : L ≤ L ^ 2 := by
  simpa [pow_two] using mul_le_mul_of_nonneg_left h.one h.pos

theorem radius : 2 * δ ≤ 1 := by
  linarith only [h.small, h.nonneg, mul_le_mul_of_nonneg_right (h.one.trans h.sq) h.nonneg]

theorem unit : δ ≤ 1 := by linarith only [h.radius, h.nonneg]

theorem scaled : L * δ ≤ 1 := by
  linarith only [h.small, mul_le_mul_of_nonneg_right h.sq h.nonneg, mul_nonneg h.pos h.nonneg]

theorem square : δ ^ 2 ≤ δ := by
  simpa [pow_two] using mul_le_mul_of_nonneg_left h.unit h.nonneg

theorem cube : δ ^ 3 ≤ δ := by
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right h.square h.nonneg).trans (by simpa [pow_two] using h.square)

theorem absorb {T B : ℝ} (ht : 0 ≤ T) (hT : T ≤ B + 21 * L ^ 2 * δ * T) :
    T ≤ 2 * B := by
  linarith only [hT, mul_le_mul_of_nonneg_right h.small ht]

end Scale

/-- Move the left state at the *incoming* strength first, then the
strength. This preserves the cubic power on the state displacement. -/
theorem Cubic.change (g : Cubic Ω δ L) (h : Scale L δ) {U V : E} {w T : ℝ}
    (hu : U ∈ Ω) (hv : V ∈ Ω) (hx : |x| ≤ δ) (hy : |y| ≤ δ)
    (hxy : |x - y| ≤ T) (hd : dist U V ≤ L * (w + T)) :
    |g.jump x U - g.jump y V| ≤ L ^ 2 * |x| ^ 3 * w + 5 * L ^ 2 * δ * T := by
  have hL := h.pos
  have hT := (abs_nonneg _).trans hxy
  have h₁ := (g.state hx hu hv).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have h₂ := (g.strength hL h.unit hx hy hx hy hv).trans
    (mul_le_mul_of_nonneg_left hxy (by positivity))
  have h₃ := mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (abs_nonneg x) hx 3).trans h.cube) (by positivity : 0 ≤ L ^ 2 * T)
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul h.sq h.square (sq_nonneg _) (sq_nonneg _)) hT
  refine (abs_sub_le _ (g.jump x V) _).trans ?_
  linarith only [h₁, h₂, h₃, h₄]

/-- Contact contribution to the oriented φ jump. F(p,t) is φ at pressure
offset p and entropy offset t from the contact's left entropy, with lower
pressure limit the outer left pressure. The sign is reversed if the first
family is z. The pressure offset is a geometric input. -/
def ContactPhi (L δ l c : ℝ) : Prop :=
  ∃ (F : ℝ × ℝ → ℝ) (p : ℝ), Regular F L p l ∧ |p| ≤ L * δ ∧
    (∀ t ∈ uIcc 0 l, F (0,t) = 0) ∧ c = F (p,l) - F (p,0)

theorem ContactPhi.bound {l c : ℝ} (h : ContactPhi L δ l c) (hL : 0 ≤ L) :
    |c| ≤ L ^ 2 * δ * |l| := by
  obtain ⟨F, p, hf, hp, hz, rfl⟩ := h
  have hb := hf.rectangle
  rw [hz l right_mem_uIcc, hz 0 left_mem_uIcc, sub_zero, sub_zero, abs_mul] at hb
  refine hb.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ L * |l|)]

/-- Jump identities across the outer states for two incoming sounds.
a and b are the signed family totals before interaction. The orientation
of φ makes the linear part of its jump a - b. -/
structure Comparison (L δ a b u v l r₀ r₁ s₀ s₁ : ℝ) : Prop where
  velocity : a + b = u + v
  phi : ∃ c, ContactPhi L δ l c ∧ a - b + r₀ = u - v + r₁ + c
  entropy : s₀ = s₁ + l

def error (a b u v l : ℝ) := |u - a| + |v - b| + |l|

variable {a b u v l r₀ r₁ s₀ s₁ B : ℝ}

theorem Comparison.estimate (p : Comparison L δ a b u v l r₀ r₁ s₀ s₁)
    (h : Scale L δ)
    (hr : |r₀ - r₁| ≤ B + 10 * L ^ 2 * δ * error a b u v l)
    (hs : |s₀ - s₁| ≤ B + 10 * L ^ 2 * δ * error a b u v l) :
    error a b u v l ≤ 4 * B := by
  obtain ⟨c, hc, hφ⟩ := p.phi
  have hl : |l| ≤ error a b u v l := le_add_of_nonneg_left (by positivity)
  have he : |u - a| + |v - b| = |r₀ - r₁ - c| := by
    rw [show v - b = -(u - a) by linarith only [p.velocity], abs_neg,
      show r₀ - r₁ - c = (u - a) * 2 by linarith only [hφ, p.velocity],
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hc' := (hc.bound h.pos).trans
    (mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg _) h.nonneg))
  rw [show s₀ - s₁ = l by linarith only [p.entropy]] at hs
  have ht := (abs_nonneg l).trans hl
  have he' : error a b u v l ≤ 2 * B + 21 * L ^ 2 * δ * error a b u v l := by
    have ha := (abs_sub (r₀ - r₁) c).trans (add_le_add hr hc')
    unfold error at *
    linarith only [he, ha, hs]
  linarith only [h.absorb ht he']

variable {k z : ℝ}

/-- Case (i). U and V are the left states of the incident and transmitted
sound. W is the left state of the reflected sound. The displacement bound
allows either ordering of the contact and sound. Only the reflected
strength needs the two-variable solver regularity. -/
structure Contact (Ω : Set E) (δ L x k u v l : ℝ) where
  s : Cubic Ω δ L
  t : Cubic Ω δ L
  U : E
  V : E
  W : E
  hU : U ∈ Ω
  hV : V ∈ Ω
  hW : W ∈ Ω
  small : |x| + |k| ≤ δ
  axes : Axes L k x v
  velocity : x = u + v
  entropy : k + s.jump x U = l + s.jump u V + t.jump v W
  shift : dist U V ≤ L * (|k| + |v| + |l|)

theorem Contact.estimate (p : Contact Ω δ L x k u v l) (h : Scale L δ) :
    |u - x| + |v| ≤ 2 * L * |k * x| ∧ |l - k| ≤ 40 * L ^ 2 * |k| * |x| ^ 3 := by
  have hL := h.pos
  have hx : |x| ≤ δ := (le_add_of_nonneg_right (abs_nonneg _)).trans p.small
  have hk : |k| ≤ δ := (le_add_of_nonneg_left (abs_nonneg _)).trans p.small
  have hv := p.axes.bound
  have hu : |u - x| = |v| := by rw [p.velocity, sub_add_cancel_left, abs_neg]
  refine ⟨by linarith only [hu, hv], ?_⟩
  rw [abs_mul] at hv
  have hvx : |v| ≤ |x| := by
    linarith only [hv, mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hk hL).trans h.scaled) (abs_nonneg x)]
  have hvk : |v| ≤ |k| := by
    linarith only [hv, mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx hL).trans h.scaled) (abs_nonneg k)]
  have hu' : |u| ≤ |x| + |v| := by
    rw [show u = x - v by linarith only [p.velocity]]
    exact abs_sub _ _
  have huδ := hu'.trans ((add_le_add le_rfl hvk).trans p.small)
  have hd : dist p.U p.V ≤ L * (3 * |k| + |l - k|) := by
    refine p.shift.trans (mul_le_mul_of_nonneg_left ?_ hL)
    linarith only [hvk, abs_sub_abs_le_abs_sub l k]
  have hs := (p.s.state hx p.hU p.hV).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have ht : |p.s.jump x p.V - p.s.jump u p.V| ≤
      4 * L * (2 * |x|) ^ 2 * (L * (|k| * |x|)) := by
    have hr : 2 * |x| ≤ 1 := by linarith only [hx, h.radius]
    refine (p.s.strength hL hr (by linarith only [abs_nonneg x])
      (by linarith only [hu', hvx]) hx huδ p.hV).trans ?_
    rw [abs_sub_comm x u, hu]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hw : |p.t.jump v p.W| ≤ L * (|x| ^ 2 * (L * (|k| * |x|))) := by
    refine (p.t.size (hvx.trans hx) p.hW).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg v) hvx 2) hv (abs_nonneg _) (sq_nonneg _)
  have he : |l - k| ≤ |p.s.jump x p.U - p.s.jump x p.V| +
      |p.s.jump x p.V - p.s.jump u p.V| + |p.t.jump v p.W| := by
    rw [show l - k = p.s.jump x p.U - p.s.jump u p.V - p.t.jump v p.W by
      linarith only [p.entropy]]
    exact (abs_sub _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  have hδ := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg x) hx 3).trans h.cube)
    (by positivity : 0 ≤ L ^ 2 * |l - k|)
  have hb : |l - k| ≤ 20 * L ^ 2 * |k| * |x| ^ 3 + 21 * L ^ 2 * δ * |l - k| := by
    linarith only [he, hs, ht, hw, hδ, mul_nonneg (mul_nonneg (sq_nonneg L) h.nonneg)
      (abs_nonneg (l - k))]
  linarith only [h.absorb (abs_nonneg _) hb]

/-- Case (ii), in the order x then z before the interaction, v then
contact then u after it. U is the outer left state. P and Q are the left
states of z and u. The velocity, φ and S equations use this same ordering. -/
structure Different (Ω : Set E) (δ L x z u v l : ℝ) where
  r : Cubic Ω δ L
  s : Cubic Ω δ L
  r' : Cubic Ω δ L
  s' : Cubic Ω δ L
  U : E
  P : E
  Q : E
  hU : U ∈ Ω
  hP : P ∈ Ω
  hQ : Q ∈ Ω
  hx : |x| ≤ δ
  hz : |z| ≤ δ
  hu : |u| ≤ δ
  hv : |v| ≤ δ
  before : dist P U ≤ L * |x|
  after : dist U Q ≤ L * (|v| + |l|)
  compare : Comparison L δ x z u v l
    (r.jump x U + r'.jump z P) (r.jump u Q + r'.jump v U)
    (s.jump x U + s'.jump z P) (s.jump u Q + s'.jump v U)

private theorem Different.remainder (p : Different Ω δ L x z u v l) (h : Scale L δ)
    (g f : Cubic Ω δ L) :
    |g.jump x p.U + f.jump z p.P - (g.jump u p.Q + f.jump v p.U)| ≤
      L ^ 2 * |x * z| * (x ^ 2 + z ^ 2) + 10 * L ^ 2 * δ * error x z u v l := by
  have ht : 0 ≤ error x z u v l := by unfold error; positivity
  have h₁ : |x - u| ≤ error x z u v l := by
    rw [abs_sub_comm]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have h₂ : |z - v| ≤ error x z u v l := by
    rw [abs_sub_comm]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hQ : dist p.U p.Q ≤ L * (|z| + error x z u v l) := by
    refine p.after.trans (mul_le_mul_of_nonneg_left ?_ h.pos)
    unfold error
    linarith only [abs_sub_abs_le_abs_sub v z, abs_nonneg (u - x)]
  have hP := p.before.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) h.pos)
  have hw := g.change h p.hU p.hQ p.hx p.hu h₁ hQ
  have hz := f.change h p.hP p.hU p.hz p.hv h₂ hP
  rw [add_sub_add_comm, abs_mul, ← sq_abs x, ← sq_abs z]
  exact (abs_add_le _ _).trans ((add_le_add hw hz).trans (le_of_eq (by ring)))

theorem Different.estimate (p : Different Ω δ L x z u v l) (h : Scale L δ) :
    |u - x| + |v - z| + |l| ≤ 4 * L ^ 2 * |x * z| * (x ^ 2 + z ^ 2) := by
  exact (p.compare.estimate h (p.remainder h p.r p.r') (p.remainder h p.s p.s')).trans
    (le_of_eq (by ring))

/-- Case (iii). U, P are the left states of the two incoming sounds.
Q, W are the left states of u, v. The shift bound also covers the
orientation in which Q = U. -/
structure Same (Ω : Set E) (δ L x y u v l : ℝ) where
  r : Cubic Ω δ L
  s : Cubic Ω δ L
  r' : Cubic Ω δ L
  s' : Cubic Ω δ L
  U : E
  P : E
  Q : E
  W : E
  hU : U ∈ Ω
  hP : P ∈ Ω
  hQ : Q ∈ Ω
  hW : W ∈ Ω
  small : |x| + |y| ≤ δ
  hu : |u| ≤ δ
  hv : |v| ≤ δ
  before : dist P U ≤ L * |x|
  after : dist U Q ≤ L * (|v| + |l|)
  compare : Comparison L δ (x + y) 0 u v l
    (r.jump x U + r.jump y P) (r.jump u Q + r'.jump v W)
    (s.jump x U + s.jump y P) (s.jump u Q + s'.jump v W)

private theorem four_terms (a b b' c d e : ℝ) :
    |a + b - (c + d)| ≤ |e - a - b'| + |b - b'| + |e - c| + |0 - d| := by
  rw [show a + b - (c + d) = -(e - a - b') + (b - b') + (e - c) + (0 - d) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  simpa only [abs_neg] using abs_add_le (-(e - a - b')) (b - b')

private theorem Same.remainder (p : Same Ω δ L x y u v l) (h : Scale L δ)
    (g f : Cubic Ω δ L) :
    |g.jump x p.U + g.jump y p.P - (g.jump u p.Q + f.jump v p.W)| ≤
      11 * L ^ 2 * |x * y| * (|x| + |y|) + 10 * L ^ 2 * δ * error (x + y) 0 u v l := by
  let T := error (x + y) 0 u v l
  have hL := h.pos
  have hy : |y| ≤ δ := (le_add_of_nonneg_left (abs_nonneg _)).trans p.small
  have hu : |x + y - u| ≤ T := by
    rw [abs_sub_comm]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hv : |v| + |l| ≤ T := by
    simp only [T, error, sub_zero, add_assoc]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hQ : dist p.U p.Q ≤ L * (0 + T) := by
    rw [zero_add]
    exact p.after.trans (mul_le_mul_of_nonneg_left hv hL)
  have hW : dist p.W p.W ≤ L * (0 + T) := by
    have ht := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hv
    rw [dist_self, zero_add]
    exact mul_nonneg hL ht
  have h₁ := g.cancel hL h.unit p.hU p.small
  have h₂ := (g.state hy p.hP p.hU).trans
    (mul_le_mul_of_nonneg_left p.before (by positivity))
  have h₃ := g.change h p.hU p.hQ ((abs_add_le x y).trans p.small) p.hu hu hQ
  have h₄ := f.change (x := 0) h p.hW p.hW (by simpa using h.nonneg) p.hv
    (by rw [zero_sub, abs_neg]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans hv) hW
  rw [f.rarefaction le_rfl] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h.sq
    (by positivity : 0 ≤ |x * y| * (|x| + |y|))
  have h₆ : L * |y| ^ 3 * (L * |x|) ≤ L ^ 2 * |x * y| * (|x| + |y|) := by
    have hy₂ : |y| ^ 2 ≤ |x| + |y| :=
      (by simpa [pow_two] using mul_le_mul_of_nonneg_right (hy.trans h.unit) (abs_nonneg y) :
        |y| ^ 2 ≤ |y|).trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hy₂ (by positivity : 0 ≤ L ^ 2 * |x| * |y|)]
  refine (four_terms _ _ (g.jump y p.U) _ _ (g.jump (x+y) p.U)).trans ?_
  change _ ≤ 11 * L ^ 2 * |x * y| * (|x| + |y|) + 10 * L ^ 2 * δ * T
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem Same.estimate (p : Same Ω δ L x y u v l) (h : Scale L δ) :
    |u - (x + y)| + |v| + |l| ≤ 44 * L ^ 2 * |x * y| * (|x| + |y|) := by
  have hb := p.compare.estimate h (p.remainder h p.r p.r') (p.remainder h p.s p.s')
  rw [error, sub_zero] at hb
  exact hb.trans (le_of_eq (by ring))

open UnitInteractions

/-- Local wave data for a physical event, in the coordinates used by
`UnitInteractions.Event`. Missing incoming fronts have strength zero. -/
inductive Inputs (Ω : Set E) (δ L : ℝ) (e : Event) : Prop where
  | contact (hy : e.y = 0) (hz : e.z = 0) (p : Contact Ω δ L e.x e.k e.u e.v e.l)
  | different (hy : e.y = 0) (hk : e.k = 0) (p : Different Ω δ L e.x e.z e.u e.v e.l)
  | same (hz : e.z = 0) (hk : e.k = 0) (p : Same Ω δ L e.x e.y e.u e.v e.l)

/-- Lemma 2.1 supplies the solver hypothesis of Lemma 2.4 with any
common constant C at least 44 L². -/
theorem Inputs.solver {e : Event} {C : ℝ} (i : Inputs Ω δ L e) (h : Scale L δ)
    (hC : 44 * L ^ 2 ≤ C) : Event.Solver C e := by
  cases i with
  | contact hy hz p =>
    obtain ⟨hs, hk⟩ := p.estimate h
    refine .contact hy hz (hs.trans ?_) (hk.trans ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith only [h.sq, sq_nonneg L, hC]) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [sq_nonneg L, hC]) (abs_nonneg _)) (by positivity)
  | different hy hk p =>
    refine .different hy hk ((p.estimate h).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [sq_nonneg L, hC]) (abs_nonneg _)) (by positivity)
  | same hz hk p =>
    refine .same hz hk ((p.estimate h).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (abs_nonneg _)) (by positivity)

end Interaction
end PeriodicEuler
end
end
