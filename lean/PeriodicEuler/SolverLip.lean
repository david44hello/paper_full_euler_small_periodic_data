-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile
public import PeriodicEuler.Sampling

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal
namespace PeriodicEuler

set_option autoImplicit false

/-! # Lipschitz derivatives of the selected Riemann solver

The pressure matching equation determines the full derivative of β on
the small branch. The entropy jumps then give the contact strength k.
All estimates are local at the constant pair of states. -/

namespace SolverLip

variable {E F H : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedAddCommGroup H]
  {x : E} {f : E → F}

private def LipNear (f : E → F) (x : E) : Prop :=
  ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s

private theorem LipNear.of_pair {L : ℝ}
    (h : ∀ᶠ p : E × E in 𝓝 (x, x), ‖f p.1 - f p.2‖ ≤ L * ‖p.1 - p.2‖) :
    LipNear f x := by
  obtain ⟨s, hs, hx, hsub⟩ := exists_nhds_square h
  refine ⟨L.toNNReal, s, hs.mem_nhds hx, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  rw [dist_eq_norm, dist_eq_norm]
  exact (hsub (a := (y, z)) ⟨hy, hz⟩).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))

private theorem LipNear.congr {g : E → F} (hf : LipNear f x) (he : g =ᶠ[𝓝 x] f) :
    LipNear g x := by
  obtain ⟨K, s, hs, hK⟩ := hf
  refine ⟨K, _, inter_mem hs he, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have ey : g y = f y := hy.2
  have ez : g z = f z := hz.2
  rw [ey, ez]
  exact hK.dist_le_mul _ hy.1 _ hz.1

private theorem LipNear.comp {g : F → H} (hg : LipNear g (f x)) (hf : LipNear f x) :
    LipNear (g ∘ f) x := by
  obtain ⟨K, s, hs, hK⟩ := hf
  obtain ⟨L, t, ht, hL⟩ := hg
  have hc := hK.continuousOn.continuousAt hs
  exact ⟨_, _, inter_mem hs (hc.preimage_mem_nhds ht),
    hL.comp (hK.mono inter_subset_left) fun _ hy => hy.2⟩

private theorem LipNear.prodMk {g : E → H} (hf : LipNear f x) (hg : LipNear g x) :
    LipNear (fun y => (f y, g y)) x := by
  obtain ⟨K, s, hs, hK⟩ := hf
  obtain ⟨L, t, ht, hL⟩ := hg
  exact ⟨_, _, inter_mem hs ht, (hK.mono inter_subset_left).prodMk (hL.mono inter_subset_right)⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ H]

private def C11 (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ 1 f x ∧ LipNear (fderiv ℝ f) x

private theorem C11.of_two (h : ContDiffAt ℝ 2 f x) : C11 f x :=
  ⟨h.of_le (by norm_num), (h.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith⟩

private theorem C11.diff (h : C11 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.1.eventually (by simp)).mono fun _ hy => hy.differentiableAt one_ne_zero

private theorem C11.congr {g : E → F} (hf : C11 f x) (he : g =ᶠ[𝓝 x] f) :
    C11 g x :=
  ⟨hf.1.congr_of_eventuallyEq he, hf.2.congr he.fderiv⟩

private theorem C11.comp {g : F → H} (hg : C11 g (f x)) (hf : C11 f x) :
    C11 (g ∘ f) x := by
  have hfg := (hg.2.comp (f := f) hf.1.exists_lipschitzOnWith).prodMk hf.2
  let op := fun p : (F →L[ℝ] H) × (E →L[ℝ] F) => p.1.comp p.2
  have hop : ContDiff ℝ 1 op := contDiff_fst.clm_comp contDiff_snd
  refine ⟨hg.1.comp x hf.1, (LipNear.comp (g := op)
    hop.contDiffAt.exists_lipschitzOnWith hfg).congr ?_⟩
  filter_upwards [hf.diff, hf.1.continuousAt.tendsto.eventually hg.diff] with y hy hz
  exact (hz.hasFDerivAt.comp y hy.hasFDerivAt).fderiv

private theorem C11.prodMk {g : E → H} (hf : C11 f x) (hg : C11 g x) :
    C11 (fun y => (f y, g y)) x := by
  let op : (E →L[ℝ] F) × (E →L[ℝ] H) ≃ₗᵢ[ℝ] E →L[ℝ] F × H :=
    ContinuousLinearMap.prodₗᵢ ℝ
  have hop : LipNear op (fderiv ℝ f x, fderiv ℝ g x) :=
    ⟨1, univ, univ_mem, op.isometry.lipschitzWith.lipschitzOnWith⟩
  refine ⟨hf.1.prodMk hg.1,
    (hop.comp (f := fun y => (fderiv ℝ f y, fderiv ℝ g y)) (hf.2.prodMk hg.2)).congr ?_⟩
  filter_upwards [hf.diff, hg.diff] with y hy hz
  exact (hy.hasFDerivAt.prodMk hz.hasFDerivAt).fderiv

private theorem C11.add {g : E → F} (hf : C11 f x) (hg : C11 g x) :
    C11 (fun y => f y + g y) x :=
  (C11.of_two (f := fun p : F × F => p.1 + p.2) (by fun_prop)).comp (hf.prodMk hg)

private theorem C11.sub {g : E → F} (hf : C11 f x) (hg : C11 g x) :
    C11 (fun y => f y - g y) x :=
  (C11.of_two (f := fun p : F × F => p.1 - p.2) (by fun_prop)).comp (hf.prodMk hg)

/-- Solve the differentiated scalar constraint by dividing by its vertical
derivative. Near a regular root this operation is smooth in the covector. -/
private def slope (D : E × ℝ →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  (D (0, 1))⁻¹ • -(D.comp (ContinuousLinearMap.inl ℝ E ℝ))

private theorem slope_smooth {D : E × ℝ →L[ℝ] ℝ} (hd : D (0, 1) ≠ 0) :
    ContDiffAt ℝ 1 slope D := by
  have he : ContDiffAt ℝ 1 (fun A : E × ℝ →L[ℝ] ℝ => A (0, 1)) D :=
    contDiffAt_id.clm_apply contDiffAt_const
  exact (he.inv hd).smul (contDiffAt_id.clm_comp contDiffAt_const).neg

private theorem implicit_derivative {A : E × ℝ → ℝ} {b : E → ℝ} {y : E}
    (hA : DifferentiableAt ℝ A (y, b y)) (hb : DifferentiableAt ℝ b y)
    (hzero : ∀ᶠ z in 𝓝 y, A (z, b z) = 0)
    (hd : fderiv ℝ A (y, b y) (0, 1) ≠ 0) :
    fderiv ℝ b y = slope (fderiv ℝ A (y, b y)) := by
  let D := fderiv ℝ A (y, b y)
  let B := fderiv ℝ b y
  have h := hA.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hb.hasFDerivAt)
  have hz : HasFDerivAt (fun _ : E => (0 : ℝ))
      (D.comp ((ContinuousLinearMap.id ℝ E).prod B)) y :=
    h.congr_of_eventuallyEq (hzero.mono fun _ he => he.symm)
  ext v
  have he : D (v, B v) = 0 :=
    DFunLike.congr_fun (hz.unique (hasFDerivAt_const _ _)) v
  rw [show (v, B v) = (v, (0 : ℝ)) + B v • ((0 : E), (1 : ℝ)) by simp,
    map_add, map_smul, smul_eq_mul] at he
  change B v = (D (0, 1))⁻¹ * -D (v, 0)
  rw [eq_inv_mul_iff_mul_eq₀ hd, mul_comm]
  exact eq_neg_of_add_eq_zero_right he

/-- A C¹ selected root inherits the local Lipschitz derivative of its
constraint by restriction to the graph, followed by the smooth quotient. -/
private theorem implicit_c11 {A : E × ℝ → ℝ} {b : E → ℝ}
    (hA : C11 A (x, b x)) (hb : ContDiffAt ℝ 1 b x)
    (hzero : ∀ᶠ y in 𝓝 x, A (y, b y) = 0)
    (hd : fderiv ℝ A (x, b x) (0, 1) ≠ 0) :
    C11 b x := by
  let graph := fun y => (y, b y)
  have hg : ContDiffAt ℝ 1 graph x := contDiffAt_id.prodMk hb
  have hD := hA.2.comp (f := graph) hg.exists_lipschitzOnWith
  have hc : ContinuousAt (fun y => fderiv ℝ A (graph y) (0, 1)) x :=
    ((hA.1.continuousAt_fderiv one_ne_zero).comp (f := graph) hg.continuousAt).clm_apply
      continuousAt_const
  have hn : ∀ᶠ y in 𝓝 x, fderiv ℝ A (graph y) (0, 1) ≠ 0 :=
    hc.tendsto.eventually (isOpen_ne.mem_nhds hd)
  refine ⟨hb, (LipNear.comp (g := slope) (f := fderiv ℝ A ∘ graph)
    (slope_smooth hd).exists_lipschitzOnWith hD).congr ?_⟩
  filter_upwards [hg.continuousAt.tendsto.eventually hA.diff, hb.eventually (by simp),
    hzero.eventually_nhds, hn] with y hy hy' hz hn'
  exact implicit_derivative hy (hy'.differentiableAt one_ne_zero) hz hn'

variable {G : Gas} {base : State} {a : LocalProfile.Curves G base} {R : RiemannSolver}

private theorem residual_c11
    (hp : ∃ L : ℝ, ∀ᶠ p : (ℝ × State) × (ℝ × State) in 𝓝 ((0, base), (0, base)),
      ‖fderiv ℝ a.z.dp p.1 - fderiv ℝ a.z.dp p.2‖ ≤ L * ‖p.1 - p.2‖ ∧
      ‖fderiv ℝ a.w.dp p.1 - fderiv ℝ a.w.dp p.2‖ ≤ L * ‖p.1 - p.2‖) :
    C11 a.residual ((base, base), 0) := by
  obtain ⟨L, hL⟩ := hp
  let Z := fun q : (State × State) × ℝ =>
    (velocity q.1.2 - q.2 - velocity q.1.1, q.1.1)
  let W := fun q : (State × State) × ℝ => (q.2, q.1.2)
  let P := fun q : (State × State) × ℝ => pressure q.1.2 - pressure q.1.1
  have hz : C11 a.z.dp (0, base) :=
    ⟨a.z.smooth, LipNear.of_pair (L := L) (hL.mono fun _ h => h.1)⟩
  have hw : C11 a.w.dp (0, base) :=
    ⟨a.w.smooth, LipNear.of_pair (L := L) (hL.mono fun _ h => h.2)⟩
  have hz' : C11 a.z.dp (Z ((base, base), 0)) := by simpa [Z] using hz
  have hZ : C11 Z ((base, base), 0) := C11.of_two (by unfold Z velocity; fun_prop)
  have hW : C11 W ((base, base), 0) := C11.of_two (by unfold W; fun_prop)
  have hP : C11 P ((base, base), 0) := C11.of_two (by unfold P pressure; fun_prop)
  exact ((hz'.comp hZ).add (hw.comp (f := W) hW)).sub hP

private theorem beta_c11 (h : a.Solves R) (gas : G.Regular base)
    (hp : ∃ L : ℝ, ∀ᶠ p : (ℝ × State) × (ℝ × State) in 𝓝 ((0, base), (0, base)),
      ‖fderiv ℝ a.z.dp p.1 - fderiv ℝ a.z.dp p.2‖ ≤ L * ‖p.1 - p.2‖ ∧
      ‖fderiv ℝ a.w.dp p.1 - fderiv ℝ a.w.dp p.2‖ ≤ L * ‖p.1 - p.2‖) :
    C11 (Function.uncurry R.β) (base, base) := by
  have ha := residual_c11 hp
  have hb := (h.beta_smooth gas).1
  have h0 : Function.uncurry R.β (base, base) = 0 := (h.diagonal gas).self_of_nhds.2.1
  refine implicit_c11 (A := a.residual) (by rw [h0]; exact ha) hb ?_ ?_
  · filter_upwards [h.pressure_jump] with q hq
    simp only [LocalProfile.Curves.residual, Function.uncurry, RiemannSolver.β,
      sub_sub_cancel]
    exact sub_eq_zero.mpr hq.symm
  · rw [h0]
    have hc : HasDerivAt (fun t : ℝ => ((base, base), t)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hd := ha.diff.self_of_nhds.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
    rw [hd.unique a.residual_deriv]
    exact (mul_pos (by norm_num) gas.soundSpeed_pos).ne'

open Interaction

/-- At zero strength the two one-sided derivatives agree for powers at
least two. Applying this twice controls the cubic across the splice. -/
private theorem shock_power (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => shock s ^ (n+2)) (-((n+2 : ℕ) : ℝ) * shock t ^ (n+1)) t := by
  have hl (x : ℝ) (hx : x ≤ 0) :
      HasDerivWithinAt (fun s => shock s ^ (n+2)) (-((n+2 : ℕ) : ℝ) * shock x ^ (n+1))
        (Iic 0) x := by
    have hd : HasDerivAt (fun s : ℝ => (-s) ^ (n+2))
        (-((n+2 : ℕ) : ℝ) * shock x ^ (n+1)) x := by
      simpa only [shock, max_eq_left (neg_nonneg.mpr hx), Pi.neg_apply, mul_neg_one,
        neg_mul, show n + 2 - 1 = n + 1 by omega] using!
        (hasDerivAt_id' x).neg.fun_pow (n+2)
    exact hd.hasDerivWithinAt.congr_of_mem
      (fun s hs => by simp [shock, max_eq_left (neg_nonneg.mpr hs)]) hx
  have hr (x : ℝ) (hx : 0 ≤ x) :
      HasDerivWithinAt (fun s => shock s ^ (n+2)) (-((n+2 : ℕ) : ℝ) * shock x ^ (n+1))
        (Ici 0) x := by
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (-((n+2 : ℕ) : ℝ) * shock x ^ (n+1)) x := by
      simpa [shock, max_eq_right (neg_nonpos.mpr hx)] using hasDerivAt_const x (0 : ℝ)
    exact hd.hasDerivWithinAt.congr_of_mem
      (fun s hs => by simp [shock, max_eq_right (neg_nonpos.mpr hs)]) hx
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hl t ht.le).hasDerivAt (Iic_mem_nhds ht)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
      (hl 0 le_rfl).union (hr 0 le_rfl)
  · exact (hr t ht.le).hasDerivAt (Ici_mem_nhds ht)

private theorem shock_cube : ContDiff ℝ 2 (fun t => shock t ^ 3) := by
  have hs : ContDiff ℝ 1 (fun t => shock t ^ 2) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (shock_power 0 t).differentiableAt, ?_⟩
    rw [show deriv (fun t => shock t ^ 2) = fun t => -2 * shock t ^ 1 by
      funext t; simpa using (shock_power 0 t).deriv]
    unfold shock
    fun_prop
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t => (shock_power 1 t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t => shock t ^ 3) = fun t => -3 * shock t ^ 2 by
    funext t; norm_num; simpa using (shock_power 1 t).deriv]
  exact contDiff_const.mul hs

private theorem ds_c11 {m : ℝ} {c : LocalProfile.Curve base m}
    (hf : ContDiffAt ℝ ∞ c.factor (0, base)) :
    C11 (fun p : ℝ × State => c.ds p.1 p.2) (0, base) :=
  C11.of_two ((shock_cube.contDiffAt.comp ((0 : ℝ), base) contDiffAt_fst).mul
    (hf.of_le (by simp)))

private theorem k_c11 (h : a.Solves R) (gas : G.Regular base)
    (hb : C11 (Function.uncurry R.β) (base, base))
    (hz : ContDiffAt ℝ ∞ a.z.factor (0, base)) (hw : ContDiffAt ℝ ∞ a.w.factor (0, base)) :
    C11 (Function.uncurry R.k) (base, base) := by
  have h0 := (h.diagonal gas).self_of_nhds
  have ha : C11 (Function.uncurry R.α) (base, base) := by
    have hl : C11 (fun p : State × State => velocity p.1) (base, base) :=
      C11.of_two (by unfold velocity; fun_prop)
    have hr : C11 (fun p : State × State => velocity p.2) (base, base) :=
      C11.of_two (by unfold velocity; fun_prop)
    apply ((hr.sub hb).sub hl).congr
    exact Eventually.of_forall fun q => by
      simp [Function.uncurry, RiemannSolver.α, RiemannSolver.β]
  let Z := fun q : State × State => (R.α q.1 q.2, q.1)
  let W := fun q : State × State => (R.β q.1 q.2, q.2)
  have hZ : C11 Z (base, base) := ha.prodMk (C11.of_two contDiffAt_fst)
  have hW : C11 W (base, base) := hb.prodMk (C11.of_two contDiffAt_snd)
  have hdz : C11 (fun p : ℝ × State => a.z.ds p.1 p.2) (Z (base, base)) := by
    simpa [Z, h0.1] using ds_c11 hz
  have hdw : C11 (fun p : ℝ × State => a.w.ds p.1 p.2) (W (base, base)) := by
    simpa [W, h0.2.1] using ds_c11 hw
  have sl : C11 (fun p : State × State => entropy p.1) (base, base) :=
    C11.of_two (by unfold entropy; fun_prop)
  have sr : C11 (fun p : State × State => entropy p.2) (base, base) :=
    C11.of_two (by unfold entropy; fun_prop)
  apply ((sr.sub (hdw.comp hW)).sub (sl.add (hdz.comp hZ))).congr
  filter_upwards [h.z_jump, h.w_jump] with q hq hq'
  simp [Function.uncurry, Function.comp_apply, Z, W, ← hq, ← hq',
    RiemannSolver.k, RiemannSolver.sw, RiemannSolver.sz]

end SolverLip

namespace LocalProfile.Curves.Solves

open SolverLip

variable {G : Gas} {base : State} {a : Curves G base} {R : RiemannSolver}

/-- The pressure chart alone gives a Lipschitz derivative for the selected
right acoustic strength. -/
theorem beta_fderiv_lipschitz (h : a.Solves R) (gas : G.Regular base)
    (hp : ∃ L : ℝ, ∀ᶠ p : (ℝ × State) × (ℝ × State) in 𝓝 ((0, base), (0, base)),
      ‖fderiv ℝ a.z.dp p.1 - fderiv ℝ a.z.dp p.2‖ ≤ L * ‖p.1 - p.2‖ ∧
      ‖fderiv ℝ a.w.dp p.1 - fderiv ℝ a.w.dp p.2‖ ≤ L * ‖p.1 - p.2‖) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 (base, base),
      LipschitzOnWith L (fderiv ℝ (Function.uncurry R.β)) U :=
  (beta_c11 h gas hp).2

/-- Common neighbourhood and derivative constant for both strengths.
The bounds also apply directly to the local sampling chart. -/
theorem solver_fderiv_lipschitz (h : a.Solves R) (gas : G.Regular base)
    (hp : ∃ L : ℝ, ∀ᶠ p : (ℝ × State) × (ℝ × State) in 𝓝 ((0, base), (0, base)),
      ‖fderiv ℝ a.z.dp p.1 - fderiv ℝ a.z.dp p.2‖ ≤ L * ‖p.1 - p.2‖ ∧
      ‖fderiv ℝ a.w.dp p.1 - fderiv ℝ a.w.dp p.2‖ ≤ L * ‖p.1 - p.2‖)
    (hz : ContDiffAt ℝ ∞ a.z.factor (0, base)) (hw : ContDiffAt ℝ ∞ a.w.factor (0, base)) :
    ∃ L : ℝ≥0, 1 ≤ L ∧ ∃ U ∈ 𝓝 (base, base),
      (∀ q ∈ U, ContDiffAt ℝ 1 (Function.uncurry R.β) q ∧
        ContDiffAt ℝ 1 (Function.uncurry R.k) q) ∧
      LipschitzOnWith L (fderiv ℝ (Function.uncurry R.β)) U ∧
      LipschitzOnWith L (fderiv ℝ (Function.uncurry R.k)) U := by
  have hb := beta_c11 h gas hp
  have hk := k_c11 h gas hb hz hw
  obtain ⟨B, V, hV, hB⟩ := hb.2
  obtain ⟨K, W, hW, hK⟩ := hk.2
  have hd := (hb.1.eventually (by simp)).and (hk.1.eventually (by simp))
  refine ⟨max 1 (max B K), le_max_left _ _, _, inter_mem (inter_mem hV hW) hd,
    fun _ hq => hq.2, ?_, ?_⟩
  · exact (hB.weaken ((le_max_left B K).trans (le_max_right _ _))).mono fun _ hq => hq.1.1
  · exact (hK.weaken ((le_max_right B K).trans (le_max_right _ _))).mono fun _ hq => hq.1.2

/-- On one closed state ball the two components of the selected solver
satisfy the hypotheses of the signed sampling estimate with the same L. -/
theorem sampling_solvers (h : a.Solves R) (gas : G.Regular base)
    (hp : ∃ L : ℝ, ∀ᶠ p : (ℝ × State) × (ℝ × State) in 𝓝 ((0, base), (0, base)),
      ‖fderiv ℝ a.z.dp p.1 - fderiv ℝ a.z.dp p.2‖ ≤ L * ‖p.1 - p.2‖ ∧
      ‖fderiv ℝ a.w.dp p.1 - fderiv ℝ a.w.dp p.2‖ ≤ L * ‖p.1 - p.2‖)
    (hz : ContDiffAt ℝ ∞ a.z.factor (0, base)) (hw : ContDiffAt ℝ ∞ a.w.factor (0, base)) :
    ∃ r > 0, ∃ L ≥ 1,
      Sampling.Solver (closedBall base r) (Function.uncurry R.β) L ∧
      Sampling.Solver (closedBall base r) (Function.uncurry R.k) L := by
  obtain ⟨L, hL, U, hU, hd, hb, hk⟩ := h.solver_fderiv_lipschitz gas hp hz hw
  obtain ⟨V, hV, hx, hsub⟩ := exists_nhds_square hU
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hV.mem_nhds hx) (h.diagonal gas))
  have pair : closedBall base r ×ˢ closedBall base r ⊆ U :=
    fun _ hq => hsub ⟨(hu hq.1).1, (hu hq.2).1⟩
  have hc := convex_closedBall base r
  refine ⟨r, hr, L, by exact_mod_cast hL, ?_, ?_⟩
  · refine ⟨L.coe_nonneg, hc, fun _ hy => (hu hy).2.2.1,
      fun q hq => (hd q (pair hq)).1.differentiableAt one_ne_zero, ?_⟩
    intro p hp' q hq
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hb.dist_le_mul p (pair hp') q (pair hq)
  · refine ⟨L.coe_nonneg, hc, fun _ hy => (hu hy).2.2.2.2.2,
      fun q hq => (hd q (pair hq)).2.differentiableAt one_ne_zero, ?_⟩
    intro p hp' q hq
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hk.dist_le_mul p (pair hp') q (pair hq)

end LocalProfile.Curves.Solves

end PeriodicEuler
end
end
