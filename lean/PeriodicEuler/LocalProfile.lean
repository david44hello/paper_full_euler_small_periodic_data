-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Ordinary
public import PeriodicEuler.Interaction

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # Local estimates for the three-wave Riemann solver

The gas law determines the sound speed and its pressure derivative. The wave
data below describe the solver in velocity coordinates. All estimates are
uniform on a single closed state ball, including pairs on the diagonal. -/

variable {G : Gas} {base : State}

/-- Lagrangian sound speed in the pressure chart. -/
def Gas.soundSpeed (G : Gas) (x : State) : ℝ :=
  Real.sqrt (-deriv (fun v => G.p v (entropy x)) (G.volumeAt x))

private theorem smooth_volume_deriv {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => deriv (fun v => f (v, y.2)) y.1) z := by
  let F := fun (y : ℝ × ℝ) (v : ℝ) => f (v, y.2)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z, z.1) :=
    hf.comp (z, z.1) (f := fun w : (ℝ × ℝ) × ℝ => (w.2, w.1.2)) (by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => fderiv ℝ (F y) y.1) z :=
    ContDiffAt.fderiv (f := F) (g := Prod.fst) hF contDiffAt_fst (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

namespace Gas.Regular

/-- The supplied continuous branch agrees near the base with the smooth
local inverse of the map from volume and entropy to pressure and entropy. -/
theorem vol_smooth (h : G.Regular base) : ContDiffAt ℝ ∞ G.vol base.2 := by
  obtain ⟨V, hV, ha, he, _, hsign, hinv⟩ := h.localLaw
  let a := (G.volumeAt base, entropy base)
  let P := fun z : ℝ × ℝ => G.p z.1 z.2
  let F := fun z : ℝ × ℝ => (P z, z.2)
  let g := fun y : ℝ × ℝ => (G.vol y, y.2)
  have hp : ContDiffAt ℝ ∞ P a :=
    (smooth_volume_deriv (he.contDiffAt (hV.mem_nhds ha))).neg
  have hf : ContDiffAt ℝ ∞ F a := hp.prodMk contDiffAt_snd
  let D := fderiv ℝ P a
  have hd : HasFDerivAt P D a := (hp.differentiableAt (by simp)).hasFDerivAt
  have haxis : D (1, 0) ≠ 0 := by
    have hc : HasDerivAt (fun v => (v, a.2)) (1, 0) a.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have hv : deriv (fun v => G.p v a.2) a.1 = D (1, 0) :=
      (hd.comp_hasDerivAt_of_eq a.1 hc rfl).deriv
    rw [← hv]
    exact (hsign a ha).2.1.ne
  have hreg : ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt F (L : _ →L[ℝ] _) a := by
    let L := D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hi : Function.Injective L := by
      apply (injective_iff_map_eq_zero L).2
      rintro ⟨v, s⟩ hs
      change (D (v, s), s) = (0, 0) at hs
      simp only [Prod.mk.injEq] at hs
      obtain ⟨hv, rfl⟩ := hs
      have hz : v • D (1, 0) = 0 := by
        rw [← map_smul]
        simpa using hv
      have := (smul_eq_zero.mp hz).resolve_right haxis
      subst v
      rfl
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,
      hd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := a))⟩
  obtain ⟨L, hL⟩ := hreg
  let e := hf.toOpenPartialHomeomorph F hL (by simp)
  have hs : a ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hg : ContinuousAt g base.2 := h.chart.prodMk continuousAt_snd
  have hfg : ∀ᶠ y in 𝓝 base.2, F (g y) = y :=
    hinv.mono fun y hy => Prod.ext hy.2.2 rfl
  have hi : ContDiffAt ℝ ∞ e.symm (F a) := hf.to_localInverse hL (by simp)
  rw [show F a = base.2 from hfg.self_of_nhds] at hi
  apply hi.fst.congr_of_eventuallyEq
  filter_upwards [hfg, hg.preimage_mem_nhds (e.open_source.mem_nhds hs)] with y hy hy'
  have heq : e.symm y = g y := by
    calc
      e.symm y = e.symm (F (g y)) := congrArg e.symm hy.symm
      _ = g y := e.left_inv hy'
  exact (congrArg Prod.fst heq).symm

/-- The same local gas law works at every sufficiently close state. -/
theorem eventually_regular (h : G.Regular base) : ∀ᶠ x in 𝓝 base, G.Regular x := by
  obtain ⟨V, hV, _, he, hc, hsign, hinv⟩ := h.localLaw
  have hsv : ContDiffAt ℝ 1 G.vol base.2 := h.vol_smooth.of_le (by simp)
  have hs := continuousAt_snd (p := base)
  filter_upwards [hs.tendsto.eventually hinv.eventually_nhds,
    hs.tendsto.eventually (hsv.eventually (by simp))] with x hx hx'
  exact ⟨hx.self_of_nhds.2.1, ⟨V, hV, hx.self_of_nhds.1, he, hc, hsign, hx⟩, hx'.continuousAt⟩

theorem soundSpeed_pos (h : G.Regular base) : 0 < G.soundSpeed base := by
  obtain ⟨_, _, ha, _, _, hsign, _⟩ := h.localLaw
  exact Real.sqrt_pos.2 (neg_pos.mpr (hsign _ ha).2.1)

theorem soundSpeed_smooth (h : G.Regular base) : ContDiffAt ℝ ∞ G.soundSpeed base := by
  obtain ⟨V, hV, ha, he, _, hsign, _⟩ := h.localLaw
  have hp : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => G.p z.1 z.2)
      (G.volumeAt base, entropy base) :=
    (smooth_volume_deriv (he.contDiffAt (hV.mem_nhds ha))).neg
  have hg : ContDiffAt ℝ ∞ (fun x => (G.volumeAt x, entropy x)) base :=
    (h.vol_smooth.comp base contDiffAt_snd).prodMk contDiffAt_snd.snd
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => deriv (fun v => G.p v z.2) z.1)
      (G.volumeAt base, entropy base) := smooth_volume_deriv hp
  have hd : ContDiffAt ℝ ∞
      (fun x => -deriv (fun v => G.p v (entropy x)) (G.volumeAt x)) base :=
    (hv.comp base hg).neg
  exact hd.sqrt (neg_ne_zero.mpr (hsign _ ha).2.1.ne)

/-- Differentiation at fixed velocity and entropy gives a strictly positive
pressure slope, using both signs in the local gas law. -/
theorem soundSpeed_pressure_pos (h : G.Regular base) :
    0 < deriv (fun p => G.soundSpeed (velocity base, p, entropy base)) (pressure base) := by
  obtain ⟨_, _, ha, _, _, hsign, hinv⟩ := h.localLaw
  obtain ⟨_, hp, hpp⟩ := hsign _ ha
  let f := fun v => G.p v (entropy base)
  let g := fun p => G.vol (p, entropy base)
  let p := pressure base
  have hv : ContinuousAt (fun t => (t, entropy base)) p :=
    continuousAt_id.prodMk continuousAt_const
  have hfg : ∀ᶠ t in 𝓝 p, f (g t) = t :=
    (hv.tendsto.eventually hinv).mono fun _ ht => ht.2.2
  have hd : HasDerivAt g (deriv f (g p))⁻¹ p :=
    HasDerivAt.of_local_left_inverse (h.chart.comp (f := fun t => (t, entropy base)) hv)
      (differentiableAt_of_deriv_ne_zero hp.ne).hasDerivAt hp.ne hfg
  have hd' : HasDerivAt (deriv f) (deriv (deriv f) (g p)) (g p) :=
    (differentiableAt_of_deriv_ne_zero hpp.ne').hasDerivAt
  have hs := ((hd'.comp p hd).neg).sqrt (neg_ne_zero.mpr hp.ne)
  rw [show deriv (fun q => G.soundSpeed (velocity base, q, entropy base)) p = _
    from hs.deriv]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hpp (inv_lt_zero'.mpr hp)))
    (mul_pos (by norm_num) h.soundSpeed_pos)

end Gas.Regular

namespace LocalProfile

/-- Pressure and entropy jumps are oriented from left to right. We use
the forward z-curve through the left datum and the backward w-curve
through the right datum. The coefficient may have either sign. -/
structure Curve (base : State) (slope : ℝ) where
  dp : ℝ × State → ℝ
  smooth : ContDiffAt ℝ 1 dp (0, base)
  zero : ∀ᶠ x in 𝓝 base, dp (0, x) = 0
  tangent : HasDerivAt (fun t => dp (t, base)) slope 0
  factor : ℝ × State → ℝ
  cont : ContinuousAt factor (0, base)

variable {m : ℝ}

def Curve.ds (a : Curve base m) (σ : ℝ) (x : State) : ℝ :=
  Interaction.shock σ ^ 3 * a.factor (σ, x)

@[simp] theorem Curve.ds_rare (a : Curve base m) {σ : ℝ} (h : 0 ≤ σ) (x : State) :
    a.ds σ x = 0 := by
  simp [ds, Interaction.shock, max_eq_right (neg_nonpos.mpr h)]

/-- The derivative in both variables yields one pressure constant for
every nearby state, by comparison with the zero wave at that state. -/
theorem Curve.bounds (a : Curve base m) :
    ∃ K D : ℝ, 0 ≤ K ∧ 1 ≤ D ∧ ∀ᶠ u : ℝ × State in 𝓝 (0, base),
      |a.dp u| ≤ K * |u.1| ∧ RiemannSolver.Increment D u.1 (a.ds u.1 u.2) := by
  obtain ⟨K, V, hV, hK⟩ := a.smooth.exists_lipschitzOnWith
  let D := |a.factor (0, base)| + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (abs_nonneg _)
  have hfac : ∀ᶠ u in 𝓝 ((0 : ℝ), base), |a.factor u| < D :=
    a.cont.abs.eventually (gt_mem_nhds (lt_add_one _))
  have hz : ContinuousAt (fun u : ℝ × State => ((0 : ℝ), u.2)) (0, base) :=
    continuousAt_const.prodMk continuousAt_snd
  refine ⟨K, D, K.coe_nonneg, hD, ?_⟩
  filter_upwards [hV, hz.preimage_mem_nhds hV, continuousAt_snd.tendsto.eventually a.zero,
    hfac] with u hu hu' h0 hf
  refine ⟨?_, fun hs => ?_, fun hs => a.ds_rare hs _⟩
  · have h := hK.dist_le_mul u hu (0, u.2) hu'
    simpa [Real.dist_eq, h0, Prod.dist_eq] using h
  · rw [ds, abs_mul, abs_pow, Interaction.shock, max_eq_left (neg_nonneg.mpr hs.le),
      abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right hf.le (by positivity)

/-- The two pressure tangents are the signed sound speeds. -/
structure Curves (G : Gas) (base : State) where
  z : Curve base (-G.soundSpeed base)
  w : Curve base (G.soundSpeed base)

namespace Curves

variable (a : Curves G base)

/-- With β as the unknown, the candidate common velocity is uᵣ − β.
The residual vanishes precisely when contact pressures agree. -/
def residual (q : (State × State) × ℝ) : ℝ :=
  a.z.dp (velocity q.1.2 - q.2 - velocity q.1.1, q.1.1) + a.w.dp (q.2, q.1.2) -
    (pressure q.1.2 - pressure q.1.1)

private theorem residual_smooth :
    ContDiffAt ℝ 1 a.residual ((base, base), 0) := by
  let Z := fun q : (State × State) × ℝ =>
    (velocity q.1.2 - q.2 - velocity q.1.1, q.1.1)
  let W := fun q : (State × State) × ℝ => (q.2, q.1.2)
  have hz : ContDiffAt ℝ 1 a.z.dp (Z ((base, base), 0)) := by
    simpa [Z] using a.z.smooth
  have hw : ContDiffAt ℝ 1 a.w.dp (W ((base, base), 0)) := a.w.smooth
  exact ((hz.comp _ (show ContDiffAt ℝ 1 Z _ by unfold Z velocity; fun_prop)).add
    (hw.comp _ (show ContDiffAt ℝ 1 W _ by unfold W; fun_prop))).sub
    (show ContDiffAt ℝ 1 (fun q : (State × State) × ℝ =>
      pressure q.1.2 - pressure q.1.1) _ by unfold pressure; fun_prop)

/-- The β derivative of the matching equation is twice the sound speed. -/
theorem residual_deriv :
    HasDerivAt (fun b => a.residual ((base, base), b)) (2 * G.soundSpeed base) 0 := by
  have hz : HasDerivAt (fun t => a.z.dp (t, base)) (-G.soundSpeed base) (-0) := by
    simpa using a.z.tangent
  have hd := (hz.comp 0 (hasDerivAt_id' (0 : ℝ)).neg).add a.w.tangent
  have he : (fun b => a.residual ((base, base), b)) =
      fun b => a.z.dp (-b, base) + a.w.dp (b, base) := by
    ext b
    simp [residual, show velocity base - b - velocity base = -b by ring]
  rw [he]
  simpa [Function.comp_def, two_mul, Pi.add_def] using! hd

private theorem invertible (gas : G.Regular base) :
    (fderiv ℝ a.residual ((base, base), 0) ∘L
      ContinuousLinearMap.inr ℝ (State × State) ℝ).IsInvertible := by
  let L := fderiv ℝ a.residual ((base, base), 0) ∘L
    ContinuousLinearMap.inr ℝ (State × State) ℝ
  have hd := (a.residual_smooth.differentiableAt one_ne_zero).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => ((base, base), t)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h1 : L 1 = 2 * G.soundSpeed base :=
    (hd.comp_hasDerivAt_of_eq 0 hc rfl).unique a.residual_deriv
  have hn : L 1 ≠ 0 := h1 ▸ (mul_pos (by norm_num) gas.soundSpeed_pos).ne'
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro b hb
    have h : b • L 1 = 0 := by rw [← map_smul]; simpa using hb
    exact (smul_eq_zero.mp h).resolve_right hn
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩

/-- A C¹ function of the pair of states, locally unique among small roots. -/
theorem implicit_beta (gas : G.Regular base) :
    ∃ b : State × State → ℝ, ContDiffAt ℝ 1 b (base, base) ∧ b (base, base) = 0 ∧
      (∀ᶠ q in 𝓝 (base, base), a.residual (q, b q) = 0) ∧
      ∀ᶠ q in 𝓝 ((base, base), (0 : ℝ)), a.residual q = 0 ↔ b q.1 = q.2 := by
  have h0 : a.residual ((base, base), 0) = 0 := by
    simp [residual, a.z.zero.self_of_nhds, a.w.zero.self_of_nhds]
  have h := a.residual_smooth
  have hi := a.invertible gas
  refine ⟨_, h.contDiffAt_implicitFunction one_ne_zero hi,
    h.implicitFunction_apply_self one_ne_zero hi, ?_, ?_⟩
  · simpa only [h0] using h.eventually_apply_implicitFunction one_ne_zero hi
  · simpa only [h0] using h.eventually_apply_eq_iff_implicitFunction one_ne_zero hi

/-- The input for an already chosen solver consists of identities and
selection of the small branch. No differentiability or estimates on the
solver are required. -/
structure Solves (R : RiemannSolver) : Prop where
  speed : R.speed =ᶠ[𝓝 base] G.soundSpeed
  small : Tendsto (Function.uncurry R.β) (𝓝 (base, base)) (𝓝 0)
  pressure_jump : ∀ᶠ q : State × State in 𝓝 (base, base),
    pressure q.2 - pressure q.1 = a.z.dp (R.α q.1 q.2, q.1) + a.w.dp (R.β q.1 q.2, q.2)
  z_jump : ∀ᶠ q : State × State in 𝓝 (base, base),
    R.sz q.1 q.2 = a.z.ds (R.α q.1 q.2) q.1
  w_jump : ∀ᶠ q : State × State in 𝓝 (base, base),
    R.sw q.1 q.2 = a.w.ds (R.β q.1 q.2) q.2

/-- Construct the contact traces from the pressure root. Values away from
the local chart play no role. -/
theorem exists_solver (gas : G.Regular base) : ∃ R, a.Solves R := by
  obtain ⟨b, hb, hb0, hr, _⟩ := a.implicit_beta gas
  let R : RiemannSolver := {
    speed := G.soundSpeed
    vStar := fun x y => velocity y - b (x, y)
    sLeft := fun x y => entropy x + a.z.ds (velocity y - b (x, y) - velocity x) x
    sRight := fun x y => entropy y - a.w.ds (b (x, y)) y
  }
  have hβ (x y) : R.β x y = b (x, y) := sub_sub_cancel _ _
  refine ⟨R, .rfl, ?_, ?_, ?_, ?_⟩
  · have he : Function.uncurry R.β = b := funext fun q => hβ q.1 q.2
    rw [he, ← hb0]
    exact hb.continuousAt
  · filter_upwards [hr] with q hq
    rw [hβ]
    exact (sub_eq_zero.mp hq).symm
  · exact Eventually.of_forall fun _ => add_sub_cancel_left _ _
  · exact Eventually.of_forall fun q => by rw [hβ]; exact sub_sub_cancel _ _

variable {a} {R : RiemannSolver}

namespace Solves

/-- Uniqueness identifies the chosen small branch with the implicit
function. At a pure contact, zero is already a root. -/
theorem beta_smooth (h : a.Solves R) (gas : G.Regular base) :
    ContDiffAt ℝ 1 (Function.uncurry R.β) (base, base) ∧
      ∀ᶠ q : State × State in 𝓝 (base, base), velocity q.1 = velocity q.2 →
        pressure q.1 = pressure q.2 → R.β q.1 q.2 = 0 := by
  obtain ⟨b, hb, _, _, huniq⟩ := a.implicit_beta gas
  have hq : Tendsto (fun q : State × State => (q, R.β q.1 q.2))
      (𝓝 (base, base)) (𝓝 ((base, base), 0)) :=
    tendsto_id.prodMk_nhds h.small
  have he : Function.uncurry R.β =ᶠ[𝓝 (base, base)] b := by
    filter_upwards [hq.eventually huniq, h.pressure_jump] with q hu hp
    apply (hu.mp ?_).symm
    simp only [residual, RiemannSolver.β, sub_sub_cancel]
    exact sub_eq_zero.mpr hp.symm
  refine ⟨hb.congr_of_eventuallyEq he, ?_⟩
  filter_upwards [he, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually huniq,
    continuousAt_fst.tendsto.eventually a.z.zero, continuousAt_snd.tendsto.eventually a.w.zero]
    with q hq' hu hz hw
  intro hv hp
  exact hq'.trans (hu.mp (by simp [residual, hv, hp, hz, hw]))

/-- If only entropy changes, both acoustic waves are zero and the
contact carries the entire jump. -/
theorem contact (h : a.Solves R) (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base, base), velocity q.1 = velocity q.2 →
      pressure q.1 = pressure q.2 →
      R.α q.1 q.2 = 0 ∧ R.β q.1 q.2 = 0 ∧ R.sz q.1 q.2 = 0 ∧ R.sw q.1 q.2 = 0 ∧
      R.k q.1 q.2 = entropy q.2 - entropy q.1 := by
  filter_upwards [(h.beta_smooth gas).2, h.z_jump, h.w_jump] with q hb hz hw
  intro hv hp
  have hβ := hb hv hp
  have hα : R.α q.1 q.2 = 0 := sub_eq_zero.mpr ((sub_eq_zero.mp hβ).symm.trans hv.symm)
  have hs : R.sz q.1 q.2 = 0 := hz.trans (a.z.ds_rare hα.ge _)
  have ht : R.sw q.1 q.2 = 0 := hw.trans (a.w.ds_rare hβ.ge _)
  exact ⟨hα, hβ, hs, ht, congrArg₂ (· - ·) (sub_eq_zero.mp ht).symm (sub_eq_zero.mp hs)⟩

/-- A constant pair has no acoustic waves, entropy increments or contact. -/
theorem diagonal (h : a.Solves R) (gas : G.Regular base) :
    ∀ᶠ x in 𝓝 base, R.α x x = 0 ∧ R.β x x = 0 ∧ R.sz x x = 0 ∧ R.sw x x = 0 ∧
      R.k x x = 0 := by
  have hd : Tendsto (fun x => (x, x)) (𝓝 base) (𝓝 (base, base)) :=
    tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [hd.eventually (h.contact gas)] with x hx
  simpa using hx rfl rfl

/-- The full derivative in the two states is bounded on a convex product
neighbourhood. Compare (x,y) with (x,x) there by the mean value theorem. -/
theorem product_bounds (h : a.Solves R) (gas : G.Regular base) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : State × State in 𝓝 (base, base),
      ContDiffAt ℝ 1 (Function.uncurry R.β) q ∧ ‖fderiv ℝ (Function.uncurry R.β) q‖ ≤ B ∧
      |R.β q.1 q.2| ≤ B * dist q.2 q.1 := by
  have hs := (h.beta_smooth gas).1
  let b := Function.uncurry R.β
  obtain ⟨B, hB⟩ := exists_gt ‖fderiv ℝ b (base, base)‖
  have hd : ∀ᶠ q in 𝓝 (base, base), ‖fderiv ℝ b q‖ < B :=
    (hs.continuousAt_fderiv one_ne_zero).norm.tendsto.eventually_lt_const hB
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp ((hs.eventually (by simp)).and hd)
  have hU := closedBall_mem_nhds (base, base) hr
  have he : ContinuousAt (fun q : State × State => (q.1, q.1)) (base, base) :=
    continuousAt_fst.prodMk continuousAt_fst
  refine ⟨B, lt_of_le_of_lt (norm_nonneg _) hB, ?_⟩
  filter_upwards [hU, he.preimage_mem_nhds hU, continuousAt_fst.tendsto.eventually (h.diagonal gas)]
    with q hq hq' hz
  refine ⟨(hu hq).1, (hu hq).2.le, ?_⟩
  have hb := (convex_closedBall (base, base) r).norm_image_sub_le_of_norm_fderiv_le
    (f := b) (𝕜 := ℝ) (C := B) (fun _ hi => (hu hi).1.differentiableAt one_ne_zero)
    (fun _ hi => (hu hi).2.le) (x := (q.1, q.1)) hq' hq
  rw [← dist_eq_norm, ← dist_eq_norm] at hb
  simpa [b, Function.uncurry, hz.2.1, Real.dist_eq, Prod.dist_eq] using hb

theorem linear (h : a.Solves R) (gas : G.Regular base) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q : State × State in 𝓝 (base, base),
      |R.β q.1 q.2| ≤ B * dist q.2 q.1 := by
  obtain ⟨B, hB, hp⟩ := h.product_bounds gas
  exact ⟨B, hB.le, hp.mono fun _ hq => hq.2.2⟩

end Solves
end Curves
end LocalProfile

namespace RiemannSolver

/-- The pressure derivative at fixed velocity and entropy. -/
def pressureSlope (R : RiemannSolver) (x : State) : ℝ :=
  deriv (fun p => R.speed (velocity x, p, entropy x)) (pressure x)

theorem Increment.mono {D D' σ s : ℝ} (h : Increment D σ s) (hd : D ≤ D') :
    Increment D' σ s :=
  ⟨fun hs => (h.shock hs).trans (mul_le_mul_of_nonneg_right hd (by positivity)), h.rare⟩

end RiemannSolver

variable {R : RiemannSolver} {a : LocalProfile.Curves G base}

namespace LocalProfile.Curves.Solves

theorem speed_smooth (h : a.Solves R) (gas : G.Regular base) :
    ContDiffAt ℝ ∞ R.speed base :=
  gas.soundSpeed_smooth.congr_of_eventuallyEq h.speed

theorem slope_pos (h : a.Solves R) (gas : G.Regular base) : 0 < R.pressureSlope base := by
  have hq : ContinuousAt (fun p => (velocity base, p, entropy base)) (pressure base) := by
    fun_prop
  have he : (fun p => R.speed (velocity base, p, entropy base)) =ᶠ[𝓝 (pressure base)]
      fun p => G.soundSpeed (velocity base, p, entropy base) :=
    hq.tendsto.eventually h.speed
  rw [RiemannSolver.pressureSlope, he.deriv_eq]
  exact gas.soundSpeed_pressure_pos

theorem slope_smooth (h : a.Solves R) (gas : G.Regular base) :
    ContDiffAt ℝ ∞ R.pressureSlope base := by
  let F := fun (x : State) (p : ℝ) => R.speed (velocity x, p, entropy x)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (base, pressure base) :=
    (h.speed_smooth gas).comp (base, pressure base)
      (f := fun w : State × ℝ => (w.1.1, w.2, w.1.2.2)) (by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (F x) (pressure x)) base :=
    ContDiffAt.fderiv (f := F) (g := pressure) hF contDiffAt_snd.fst (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- One pair of strictly positive finite bounds works for the speed and
its pressure derivative throughout a neighbourhood. -/
theorem speed_bounds (h : a.Solves R) (gas : G.Regular base) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 base, G.Regular x ∧ ContDiffAt ℝ ∞ R.speed x ∧
      R.speed x ∈ Icc c C ∧ R.pressureSlope x ∈ Icc c C := by
  have hs : 0 < R.speed base := by rw [h.speed.self_of_nhds]; exact gas.soundSpeed_pos
  have hp := h.slope_pos gas
  let c := min (R.speed base) (R.pressureSlope base) / 2
  let C := max (R.speed base) (R.pressureSlope base) + 1
  have hc : c < min (R.speed base) (R.pressureSlope base) := half_lt_self (lt_min hs hp)
  have hC : max (R.speed base) (R.pressureSlope base) < C := lt_add_one _
  have h₁ : Icc c C ∈ 𝓝 (R.speed base) :=
    Icc_mem_nhds (hc.trans_le (min_le_left _ _)) (lt_of_le_of_lt (le_max_left _ _) hC)
  have h₂ : Icc c C ∈ 𝓝 (R.pressureSlope base) :=
    Icc_mem_nhds (hc.trans_le (min_le_right _ _)) (lt_of_le_of_lt (le_max_right _ _) hC)
  refine ⟨c, C, half_pos (lt_min hs hp), ?_⟩
  filter_upwards [gas.eventually_regular, h.speed.eventually_nhds,
    (h.speed_smooth gas).continuousAt.preimage_mem_nhds h₁,
    (h.slope_smooth gas).continuousAt.preimage_mem_nhds h₂] with x hx he h₁' h₂'
  exact ⟨hx, hx.soundSpeed_smooth.congr_of_eventuallyEq he, h₁', h₂'⟩

/-- Both pressure jumps and both shock coefficients are bounded using
their own endpoint. The contact contributes no pressure jump. -/
theorem waves (h : a.Solves R) :
    ∃ K D : ℝ, 0 ≤ K ∧ 1 ≤ D ∧ ∀ᶠ q : State × State in 𝓝 (base, base),
      |pressure q.2 - pressure q.1| ≤ K * (|R.β q.1 q.2| + |R.α q.1 q.2|) ∧
      RiemannSolver.Increment D (R.α q.1 q.2) (R.sz q.1 q.2) ∧
      RiemannSolver.Increment D (R.β q.1 q.2) (R.sw q.1 q.2) := by
  obtain ⟨Kz, Dz, hKz, hDz, hz⟩ := a.z.bounds
  obtain ⟨Kw, Dw, _, _, hw⟩ := a.w.bounds
  have hu : ContinuousAt velocity base := continuousAt_fst
  have ha : Tendsto (Function.uncurry R.α) (𝓝 (base, base)) (𝓝 0) := by
    have hx : ContinuousAt (fun q : State × State => velocity q.1) (base, base) :=
      hu.comp continuousAt_fst
    have hy : ContinuousAt (fun q : State × State => velocity q.2) (base, base) :=
      hu.comp continuousAt_snd
    simpa [Function.uncurry, RiemannSolver.α, RiemannSolver.β] using!
      (hy.tendsto.sub h.small).sub hx.tendsto
  have ht := (ha.prodMk_nhds (continuousAt_fst (p := (base, base))).tendsto).eventually hz
  have ht' := (h.small.prodMk_nhds (continuousAt_snd (p := (base, base))).tendsto).eventually hw
  refine ⟨max Kz Kw, max Dz Dw, hKz.trans (le_max_left _ _), hDz.trans (le_max_left _ _), ?_⟩
  filter_upwards [ht, ht', h.pressure_jump, h.z_jump, h.w_jump] with q hz' hw' hp hs ht
  rw [hp, hs, ht]
  refine ⟨?_, hz'.2.mono (le_max_left _ _), hw'.2.mono (le_max_right _ _)⟩
  rw [add_comm |R.β _ _|, mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (hz'.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    (hw'.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))))

end LocalProfile.Curves.Solves

namespace SolverEstimates

/-- Constructor on a closed ball. The same J controls pressure and the
upper speed, and M is the reciprocal of a common positive lower bound.
The bound B also controls the derivative on the entire product of balls. -/
theorem of_curves (gas : G.Regular base) (h : a.Solves R) :
    ∃ r > 0, ∃ B J M D : ℝ, 1 ≤ J ∧ 0 < M ∧ 1 ≤ D ∧
      SolverEstimates R (closedBall base r) B J M D ∧
      ∀ x ∈ closedBall base r, G.Regular x ∧ ContDiffAt ℝ ∞ R.speed x ∧
        R.pressureSlope x ∈ Icc M⁻¹ J ∧ ∀ y ∈ closedBall base r,
          ContDiffAt ℝ 1 (Function.uncurry R.β) (x, y) ∧
          ‖fderiv ℝ (Function.uncurry R.β) (x, y)‖ ≤ B := by
  obtain ⟨c, C, hc, hs⟩ := h.speed_bounds gas
  obtain ⟨B, hB, hb⟩ := h.product_bounds gas
  obtain ⟨K, D, _, hD, hw⟩ := h.waves
  obtain ⟨U, hU, hu, hpair⟩ := exists_nhds_square (hb.and hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hU.mem_nhds hu) hs)
  let J := max 1 (max C K)
  have hJ : 1 ≤ J := le_max_left _ _
  have hC : C ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hK : K ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have speed (x) (hx : x ∈ closedBall base r) : R.speed x ∈ Icc c C :=
    (hball hx).2.2.2.1
  have pair (x) (hx : x ∈ closedBall base r) (y) (hy : y ∈ closedBall base r) :=
    hpair (a := (x, y)) ⟨(hball hx).1, (hball hy).1⟩
  refine ⟨r, hr, B, J, c⁻¹, D, hJ, inv_pos.mpr hc, hD, ?_, ?_⟩
  · refine ⟨isClosed_closedBall, fun x hx => (hball hx).2.2.1.continuousAt.continuousWithinAt,
      ⟨c, hc, fun x hx => (speed x hx).1⟩, ?_, ?_, fun x hx y hy => (pair x hx y hy).1.2.2,
      ?_, fun x hx y hy => (pair x hx y hy).2.2.1,
      fun x hx y hy => (pair x hx y hy).2.2.2, hB.le⟩
    · intro x hx
      exact (inv_le_inv₀ (zero_lt_one.trans_le hJ) (hc.trans_le (speed x hx).1)).mpr
        ((speed x hx).2.trans hC)
    · intro x hx
      exact (inv_le_inv₀ (hc.trans_le (speed x hx).1) hc).mpr (speed x hx).1
    · intro x hx y hy
      exact (pair x hx y hy).2.1.trans (mul_le_mul_of_nonneg_right hK
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  · intro x hx
    rw [inv_inv]
    obtain ⟨_, hg, hd, _, hl, hh⟩ := hball hx
    refine ⟨hg, hd, ⟨hl, hh.trans hC⟩, fun y hy => ?_⟩
    exact ⟨(pair x hx y hy).1.1, (pair x hx y hy).1.2.1⟩

/-- Restrict the neighbourhood and enlarge the constants independently,
for instance after selecting a common cubic constant in the scheme. -/
theorem mono {V W : Set State} {B J M D B' J' M' D' : ℝ}
    (e : SolverEstimates R V B J M D) (hW : IsClosed W) (hWV : W ⊆ V)
    (hJ : 0 < J) (hb : B ≤ B') (hj : J ≤ J') (hm : M ≤ M') (hd : D ≤ D') :
    SolverEstimates R W B' J' M' D' := by
  obtain ⟨c, hc, hs⟩ := e.positive
  exact ⟨hW, e.continuous.mono hWV, ⟨c, hc, fun x hx => hs x (hWV hx)⟩,
    fun x hx => ((inv_le_inv₀ (hJ.trans_le hj) hJ).mpr hj).trans (e.lower x (hWV hx)),
    fun x hx => (e.upper x (hWV hx)).trans hm,
    fun x hx y hy => (e.linear x (hWV hx) y (hWV hy)).trans
      (mul_le_mul_of_nonneg_right hb dist_nonneg),
    fun x hx y hy => (e.pressure x (hWV hx) y (hWV hy)).trans
      (mul_le_mul_of_nonneg_right hj (add_nonneg (abs_nonneg _) (abs_nonneg _))),
    fun x hx y hy => (e.z x (hWV hx) y (hWV hy)).mono hd,
    fun x hx y hy => (e.w x (hWV hx) y (hWV hy)).mono hd, e.nonneg.trans hb⟩

end SolverEstimates

/-- Starting with just the two wave curves, select a solver and all local
constants before the profile or the line problem is specified. -/
theorem LocalProfile.Curves.exists_solverEstimates (a : LocalProfile.Curves G base)
    (gas : G.Regular base) :
    ∃ R, a.Solves R ∧ ∃ r > 0, ∃ B J M D : ℝ, 1 ≤ J ∧ 0 < M ∧ 1 ≤ D ∧
      SolverEstimates R (closedBall base r) B J M D := by
  obtain ⟨R, hR⟩ := a.exists_solver gas
  obtain ⟨r, hr, B, J, M, D, hJ, hM, hD, e, _⟩ := SolverEstimates.of_curves gas hR
  exact ⟨R, hR, r, hr, B, J, M, D, hJ, hM, hD, e⟩

end PeriodicEuler
end
end
