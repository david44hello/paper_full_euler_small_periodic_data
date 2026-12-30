-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile
public import PeriodicEuler.SideChains

@[expose] public section
noncomputable section
open Filter Set Metric Asymptotics
open scoped Topology NNReal
namespace PeriodicEuler

set_option autoImplicit false

/-! # Diagonal derivatives of the local Riemann solver

Differentiate pressure matching at zero wave strengths. The pressure
jumps vanish along the local zero-strength slice, so the only terms
come from the two sound speed tangents. For entropy the cubic jump
bounds alone give zero derivatives on this slice. -/

variable {base : State} {G : Gas}

namespace LocalProfile.Curve

variable {m : ℝ} (b : Curve base m)

/-- At zero strength the state directions give no pressure change. -/
private theorem dp_deriv :
    ∀ᶠ x in 𝓝 base, ∀ c : ℝ, HasDerivAt (fun t => b.dp (t, x)) c 0 →
      HasFDerivAt b.dp (c • ContinuousLinearMap.fst ℝ ℝ State) (0, x) := by
  have ht : Tendsto (fun x => ((0 : ℝ), x)) (𝓝 base) (𝓝 (0, base)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (b.smooth.eventually (by simp)), b.zero.eventually_nhds]
    with x hd h0
  intro c hc
  let D := fderiv ℝ b.dp (0, x)
  have hD : HasFDerivAt b.dp D (0, x) := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : D (1, 0) = c := by
    have h : HasDerivAt (fun t => (t, x)) (1, 0) (0 : ℝ) :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact (hD.comp_hasDerivAt_of_eq 0 h rfl).unique hc
  have hz : HasFDerivAt (fun y => b.dp (0, y)) (0 : State →L[ℝ] ℝ) x :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq h0
  have hv := (hD.comp x ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))).unique hz
  apply hD.congr_fderiv
  apply ContinuousLinearMap.ext
  rintro ⟨t, v⟩
  have h2 : D (0, v) = 0 := DFunLike.congr_fun hv v
  change D (t, v) = c * t
  rw [show (t, v) = t • ((1 : ℝ), (0 : State)) + (0, v) by simp, map_add, map_smul,
    h1, h2, add_zero, smul_eq_mul, mul_comm]

/-- Local boundedness of the coefficient suffices, even when it has no
derivative at zero. Compare the entropy jump with the smooth cube. -/
private theorem ds_deriv :
    ∀ᶠ x in 𝓝 base, HasFDerivAt (Function.uncurry b.ds) (0 : (ℝ × State) →L[ℝ] ℝ)
      (0, x) := by
  obtain ⟨_, D, _, hD, hb⟩ := b.bounds
  have ht : Tendsto (fun x => ((0 : ℝ), x)) (𝓝 base) (𝓝 (0, base)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hb.eventually_nhds] with x hx
  have hc : HasFDerivAt (fun q : ℝ × State => q.1 ^ 3) (0 : (ℝ × State) →L[ℝ] ℝ) (0, x) := by
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), x))).pow 3
  have ho : (Function.uncurry b.ds) =O[𝓝 ((0 : ℝ), x)] (fun q => q.1 ^ 3) := by
    refine isBigO_iff.mpr ⟨D, ?_⟩
    filter_upwards [hx] with q hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, Function.uncurry_apply_pair]
    rcases lt_or_ge q.1 0 with h | h
    · exact hq.2.shock h
    · rw [hq.2.rare h, abs_zero]
      have := zero_le_one.trans hD
      positivity
  have hsmall : (fun q : ℝ × State => q.1 ^ 3) =o[𝓝 ((0 : ℝ), x)] (· - (0, x)) := by
    simpa using hc.isLittleO
  apply HasFDerivAt.of_isLittleO
  simpa [b.ds_rare (le_refl 0)] using ho.trans_isLittleO hsmall

/-- Away from zero, only negative strengths use the shock factor. -/
private theorem ds_diff
    (hf : ∀ᶠ q in 𝓝 ((0 : ℝ), base), q.1 < 0 → DifferentiableAt ℝ b.factor q) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), base), DifferentiableAt ℝ (Function.uncurry b.ds) q := by
  filter_upwards [hf, continuousAt_snd.tendsto.eventually b.ds_deriv] with q hq hd
  rcases lt_trichotomy q.1 0 with hn | hz | hp
  · have h : DifferentiableAt ℝ (fun y : ℝ × State => (-y.1) ^ 3 * b.factor y) q :=
      (differentiableAt_fst.neg.pow 3).mul (hq hn)
    apply h.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds hn)] with y hy
    change y.1 < 0 at hy
    simp [Function.uncurry, ds, Interaction.shock, max_eq_left (neg_nonneg.mpr hy.le)]
  · rw [← hz] at hd
    exact hd.differentiableAt
  · apply (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds hp)] with y hy
    exact b.ds_rare (le_of_lt hy) y.2

end LocalProfile.Curve

namespace LocalProfile.Curves

variable {a : Curves G base} {R : RiemannSolver}

/-- The two fixed-state tangents in `Curve` also hold at each nearby state,
with the sound speed evaluated at that state. -/
def Tangents (a : Curves G base) : Prop :=
  ∀ᶠ x in 𝓝 base, HasDerivAt (fun t => a.z.dp (t, x)) (-G.soundSpeed x) 0 ∧
    HasDerivAt (fun t => a.w.dp (t, x)) (G.soundSpeed x) 0

namespace Solves

private theorem beta_diff (h : a.Solves R) (gas : G.Regular base) :
    ∀ᶠ q in 𝓝 (base, base), DifferentiableAt ℝ (Function.uncurry R.β) q :=
  ((h.beta_smooth gas).1.eventually (by simp)).mono fun _ hd => hd.differentiableAt one_ne_zero

private theorem alpha_eq (R : RiemannSolver) :
    Function.uncurry R.α = fun q => velocity q.2 - Function.uncurry R.β q - velocity q.1 := by
  funext q
  simp [Function.uncurry, RiemannSolver.α, RiemannSolver.β]

/-- The pressure residual vanishes locally. Its derivative in the direction
`(0, w)` gives `dp = -c (du - dβ) + c dβ`. -/
theorem beta_diagonal (h : a.Solves R) (gas : G.Regular base) (tan : a.Tangents) :
    ∀ᶠ x in 𝓝 base, ∀ w : State, fderiv ℝ (Function.uncurry R.β) (x, x) (0, w) =
      1 / 2 * velocity w + 1 / 2 * (R.speed x)⁻¹ * pressure w := by
  have ht : Tendsto (fun x => (x, x)) (𝓝 base) (𝓝 (base, base)) :=
    tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [tan, a.z.dp_deriv, a.w.dp_deriv, h.speed, gas.eventually_regular,
    h.diagonal gas, ht.eventually (h.beta_diff gas), ht.eventually h.pressure_jump.eventually_nhds]
    with x ht' hz hw hs hg hd hb hp
  intro w
  have hl := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, x))
  have hr := hasFDerivAt_snd (𝕜 := ℝ) (p := (x, x))
  have ha := ((hr.fst.sub hb.hasFDerivAt).sub hl.fst).congr_of_eventuallyEq
    (Eventually.of_forall (congrFun (alpha_eq R)))
  have hz' := hz _ ht'.1
  have hw' := hw _ ht'.2
  rw [← hd.1] at hz'
  rw [← hd.2.1] at hw'
  have hsum := (hz'.comp (x, x) (ha.prodMk hl)).add
    (hw'.comp (x, x) (hb.hasFDerivAt.prodMk hr))
  have he := (hsum.congr_of_eventuallyEq hp).unique (hr.snd.fst.sub hl.snd.fst)
  have eq := DFunLike.congr_fun he ((0 : State), w)
  change -G.soundSpeed x * (velocity w - fderiv ℝ (Function.uncurry R.β) (x, x) (0, w) - 0) +
    G.soundSpeed x * fderiv ℝ (Function.uncurry R.β) (x, x) (0, w) = pressure w - 0 at eq
  rw [hs]
  have hc := hg.soundSpeed_pos
  field_simp
  linarith only [eq]

private theorem alpha_diff {q : State × State}
    (hb : DifferentiableAt ℝ (Function.uncurry R.β) q) :
    DifferentiableAt ℝ (Function.uncurry R.α) q := by
  rw [alpha_eq]
  exact (differentiableAt_snd.fst.sub hb).sub differentiableAt_fst.fst

private theorem k_eq (h : a.Solves R) :
    Function.uncurry R.k =ᶠ[𝓝 (base, base)] fun q =>
      entropy q.2 - a.w.ds (R.β q.1 q.2) q.2 - (entropy q.1 + a.z.ds (R.α q.1 q.2) q.1) := by
  filter_upwards [h.z_jump, h.w_jump] with q hz hw
  simp [Function.uncurry, ← hz, ← hw, RiemannSolver.k, RiemannSolver.sw, RiemannSolver.sz]

/-- The acoustic entropy terms have zero full derivative at equal states.
No differentiability of the shock factors is needed here. -/
theorem k_diagonal (h : a.Solves R) (gas : G.Regular base) :
    ∀ᶠ x in 𝓝 base, ∀ w : State, fderiv ℝ (Function.uncurry R.k) (x, x) (0, w) =
      entropy w := by
  have ht : Tendsto (fun x => (x, x)) (𝓝 base) (𝓝 (base, base)) :=
    tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [a.z.ds_deriv, a.w.ds_deriv, h.diagonal gas, ht.eventually (h.beta_diff gas),
    ht.eventually h.k_eq.eventually_nhds] with x hz hw hd hb he
  intro w
  rw [← hd.1] at hz
  rw [← hd.2.1] at hw
  have hl := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, x))
  have hr := hasFDerivAt_snd (𝕜 := ℝ) (p := (x, x))
  have dz := hz.comp (x, x) ((alpha_diff hb).hasFDerivAt.prodMk hl)
  have dw := hw.comp (x, x) (hb.hasFDerivAt.prodMk hr)
  have dk := (hr.snd.snd.sub dw).sub (hl.snd.snd.add dz)
  rw [(dk.congr_of_eventuallyEq he).fderiv]
  change entropy w - 0 - (0 + 0) = _
  ring

/-- Both diagonal formulas hold on a common closed ball. -/
theorem diagonals (h : a.Solves R) (gas : G.Regular base) (tan : a.Tangents) :
    ∃ r > 0, Sampling.Diagonal R (closedBall base r) (Function.uncurry R.β) (1 / 2) (1 / 2) 0 ∧
      Sampling.Diagonal R (closedBall base r) (Function.uncurry R.k) 0 0 1 := by
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp
    ((h.beta_diagonal gas tan).and (h.k_diagonal gas))
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx w
    simp [(hu hx).1 w]
  · intro x hx w
    simp [(hu hx).2 w]

/-- Differentiability off the diagonal follows if the shock factors are
differentiable at nearby strictly negative strengths. -/
theorem k_diff (h : a.Solves R) (gas : G.Regular base)
    (hfz : ∀ᶠ q in 𝓝 ((0 : ℝ), base), q.1 < 0 → DifferentiableAt ℝ a.z.factor q)
    (hfw : ∀ᶠ q in 𝓝 ((0 : ℝ), base), q.1 < 0 → DifferentiableAt ℝ a.w.factor q) :
    ∀ᶠ q in 𝓝 (base, base), DifferentiableAt ℝ (Function.uncurry R.k) q := by
  have ha : Tendsto (Function.uncurry R.α) (𝓝 (base, base)) (𝓝 0) := by
    have ha' := (alpha_diff (h.beta_diff gas).self_of_nhds).continuousAt.tendsto
    simpa only [Function.uncurry_apply_pair, (h.diagonal gas).self_of_nhds.1] using ha'
  have ht := ha.prodMk_nhds (continuousAt_fst (p := (base, base))).tendsto
  have ht' := h.small.prodMk_nhds (continuousAt_snd (p := (base, base))).tendsto
  filter_upwards [ht.eventually (a.z.ds_diff hfz), ht'.eventually (a.w.ds_diff hfw),
    h.beta_diff gas, h.k_eq.eventually_nhds] with q hz hw hb he
  have dz := hz.comp q ((alpha_diff hb).prodMk differentiableAt_fst)
  have dw := hw.comp q (hb.prodMk differentiableAt_snd)
  exact ((differentiableAt_snd.snd.snd.sub dw).sub
    (differentiableAt_fst.snd.snd.add dz)).congr_of_eventuallyEq he

private theorem solver_of_lip {Ω : Set State} {F : State × State → ℝ} {L : ℝ≥0}
    (hc : Convex ℝ Ω) (h0 : ∀ x ∈ Ω, F (x, x) = 0)
    (hd : ∀ q ∈ Ω ×ˢ Ω, DifferentiableAt ℝ F q)
    (hl : LipschitzOnWith L (fderiv ℝ F) (Ω ×ˢ Ω)) :
    Sampling.Solver Ω F L := by
  refine ⟨L.coe_nonneg, hc, h0, hd, ?_⟩
  intro p hp q hq
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hl.dist_le_mul p hp q hq

/-- A single choice of constants works on every convex subset of the
small ball. The two derivative bounds may come from different neighbourhoods. -/
theorem riemannChart_of_diff (h : a.Solves R) (gas : G.Regular base) (tan : a.Tangents)
    (hk : ∀ᶠ q in 𝓝 (base, base), DifferentiableAt ℝ (Function.uncurry R.k) q)
    {U V : Set (State × State)} {Lβ Lk : ℝ≥0}
    (hU : U ∈ 𝓝 (base, base)) (hV : V ∈ 𝓝 (base, base))
    (lb : LipschitzOnWith Lβ (fderiv ℝ (Function.uncurry R.β)) U)
    (lk : LipschitzOnWith Lk (fderiv ℝ (Function.uncurry R.k)) V) :
    ∃ r > 0, ∃ H ≥ 1, ∀ Ω ⊆ closedBall base r, Convex ℝ Ω →
      Sampling.RiemannChart R Ω (max Lβ Lk : ℝ≥0) (2 * H) := by
  obtain ⟨d, hd, db, dk⟩ := h.diagonals gas tan
  obtain ⟨c, C, hc, hs⟩ := h.speed_bounds gas
  let H := max 1 C
  let L := max Lβ Lk
  -- The smallness condition holds near the constant pair by continuity.
  have hsmall : ∀ᶠ q : State × State in 𝓝 (base, base),
      4 * H * (L : ℝ) * dist q.2 q.1 < 1 := by
    have ht : ContinuousAt (fun q : State × State => 4 * H * (L : ℝ) * dist q.2 q.1)
        (base, base) := by fun_prop
    exact ht.tendsto.eventually_lt_const (by simp)
  obtain ⟨W, hW, hw, hpair⟩ := exists_nhds_square
    (inter_mem (inter_mem hU hV) (((h.beta_diff gas).and hk).and hsmall))
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (closedBall_mem_nhds base hd) (hW.mem_nhds hw))
      (hs.and (h.diagonal gas)))
  refine ⟨r, hr, H, le_max_left _ _, ?_⟩
  intro Ω hΩ hconv
  have sub : Ω ⊆ closedBall base d := fun _ hx => (hu (hΩ hx)).1.1
  have subW : Ω ⊆ W := fun _ hx => (hu (hΩ hx)).1.2
  have pair (q) (hq : q ∈ Ω ×ˢ Ω) := hpair (a := q) ⟨subW hq.1, subW hq.2⟩
  have zero (x) (hx : x ∈ Ω) := (hu (hΩ hx)).2.2
  refine Sampling.RiemannChart.of_small (le_max_left 1 C) ?_ ?_ ?_ ?_
    (fun x hx => db x (sub hx)) (fun x hx => dk x (sub hx))
  · intro x hx
    have hspeed := (hu (hΩ hx)).2.1.2.2.1
    exact ⟨hc.trans_le hspeed.1, hspeed.2.trans (le_max_right _ _)⟩
  · exact fun x hx y hy => (pair (x, y) ⟨hx, hy⟩).2.2.le
  · exact solver_of_lip hconv (fun x hx => (zero x hx).2.1)
      (fun q hq => (pair q hq).2.1.1)
      ((lb.weaken (le_max_left Lβ Lk)).mono fun q hq => (pair q hq).1.1)
  · exact solver_of_lip hconv (fun x hx => (zero x hx).2.2.2.2)
      (fun q hq => (pair q hq).2.1.2)
      ((lk.weaken (le_max_right Lβ Lk)).mono fun q hq => (pair q hq).1.2)

/-- Local sampling chart from the two pressure tangents, differentiability
of the shock factors in compression and explicit solver derivative bounds. -/
theorem riemannChart (h : a.Solves R) (gas : G.Regular base) (tan : a.Tangents)
    (hfz : ∀ᶠ q in 𝓝 ((0 : ℝ), base), q.1 < 0 → DifferentiableAt ℝ a.z.factor q)
    (hfw : ∀ᶠ q in 𝓝 ((0 : ℝ), base), q.1 < 0 → DifferentiableAt ℝ a.w.factor q)
    {U V : Set (State × State)} {Lβ Lk : ℝ≥0}
    (hU : U ∈ 𝓝 (base, base)) (hV : V ∈ 𝓝 (base, base))
    (lb : LipschitzOnWith Lβ (fderiv ℝ (Function.uncurry R.β)) U)
    (lk : LipschitzOnWith Lk (fderiv ℝ (Function.uncurry R.k)) V) :
    ∃ r > 0, ∃ H ≥ 1, Sampling.RiemannChart R (closedBall base r) (max Lβ Lk : ℝ≥0) (2 * H) := by
  obtain ⟨r, hr, H, hH, hchart⟩ :=
    h.riemannChart_of_diff gas tan (h.k_diff gas hfz hfw) hU hV lb lk
  exact ⟨r, hr, H, hH, hchart _ Subset.rfl (convex_closedBall base r)⟩

end Solves
end LocalProfile.Curves

end PeriodicEuler
end
end
