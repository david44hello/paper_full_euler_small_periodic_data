-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PressureCubic
public import PeriodicEuler.PhysicalCurves

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # The pressure primitive at the actual wave endpoints

The lower pressure can move independently of the state. Split the jump
at the final pressure and the initial entropy. The first part is the
frozen integral. The second has both the entropy increment and the
distance in pressure from the lower limit as smooth factors. -/

namespace ActualPhi

open PhysicalTimes Interaction

variable {G : Gas} {base : State} {a : LocalProfile.Curves G base}

/-- The pressure primitive with reference pressure p₀. The sound speed
in the pressure chart is independent of velocity. -/
def primitive (G : Gas) (p₀ p S : ℝ) : ℝ :=
  ∫ u in p₀..p, (G.soundSpeed (0,u,S))⁻¹

/-- The value at an Euler state, using that state's own entropy. -/
def phi (G : Gas) (p₀ : ℝ) (x : State) : ℝ :=
  primitive G p₀ (pressure x) (entropy x)

@[simp] theorem primitive_self (G : Gas) (p₀ S : ℝ) : primitive G p₀ p₀ S = 0 := by
  simp [primitive]

private def average (G : Gas) (z : ℝ × ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (G.soundSpeed (0,z.1 - (z.1 - z.2.1) * t,z.2.2))⁻¹

private theorem primitive_eq (G : Gas) (p₀ p S : ℝ) :
    primitive G p₀ p S = (p - p₀) * average G (p₀,p,S) := by
  have hi := intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1)
    (fun u => (G.soundSpeed (0,u,S))⁻¹) (p₀ - p) p₀
  simp only [smul_eq_mul, mul_one, mul_zero, sub_zero, sub_sub_cancel] at hi
  unfold primitive
  rw [intervalIntegral.integral_symm, ← hi, ← neg_mul, neg_sub]
  rfl

private theorem smooth_average (gas : G.Regular base) :
    ContDiffAt ℝ ∞ (average G) (pressure base,base.2) := by
  let z := (pressure base,base.2)
  let path := fun w : (ℝ × ℝ × ℝ) × ℝ =>
    (velocity base, w.1.1 - (w.1.1 - w.1.2.1) * w.2, w.1.2.2)
  let F := fun (y : ℝ × ℝ × ℝ) (t : ℝ) => (G.soundSpeed (path (y,t)))⁻¹
  have hf (t : ℝ) : ContDiffAt ℝ ∞ F.uncurry (z,t) := by
    have he : path (z,t) = base := by simp [path, z, pressure, velocity]
    have hc : ContDiffAt ℝ ∞ G.soundSpeed (path (z,t)) := he.symm ▸ gas.soundSpeed_smooth
    have hn : G.soundSpeed (path (z,t)) ≠ 0 := he.symm ▸ gas.soundSpeed_pos.ne'
    exact (hc.inv hn).comp (z,t) (f := path) (by unfold path; fun_prop)
  rw [contDiffAt_infty]
  intro m
  have h : ∀ᶠ y in 𝓝 z, ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ∞) F.uncurry (y,t) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t _ =>
      (contDiffAt_infty.mp (hf t) m).eventually (by simp)
  obtain ⟨u, hu, ho, ha⟩ := _root_.mem_nhds_iff.mp h
  have hi : ContDiffOn ℝ (m : ℕ∞) F.uncurry (u ×ˢ uIcc (0 : ℝ) 1) :=
    fun w hw => (hu hw.1 w.2 hw.2).contDiffWithinAt
  exact (hi.parametric_intervalIntegral ho).contDiffAt (ho.mem_nhds ha)

/-- Joint smoothness in the lower limit, pressure and entropy. -/
theorem smooth_primitive (gas : G.Regular base) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => primitive G z.1 z.2.1 z.2.2)
      (pressure base,base.2) := by
  simp only [primitive_eq]
  exact (contDiffAt_snd.fst.sub contDiffAt_fst).mul (smooth_average gas)

/-- Changing entropy at fixed pressure contributes a smooth multiple
of the entropy change times the pressure offset, also on both diagonals.
The arguments are the entropy change, reference pressure, pressure and
initial entropy. -/
theorem entropy_secant (gas : G.Regular base) :
    ∃ k : ℝ × ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ k (0,pressure base,base.2) ∧
      ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0,pressure base,base.2),
        primitive G z.2.1 z.2.2.1 (z.2.2.2 + z.1) - primitive G z.2.1 z.2.2.1 z.2.2.2 =
          z.1 * (z.2.2.1 - z.2.1) * k z := by
  let f := fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1,z.2.2.1,z.2.2.2 + z.1)
  let o := ((0 : ℝ),pressure base,base.2)
  have he : f o = (pressure base,base.2) := by simp [f, o]
  have ha : ContDiffAt ℝ ∞ (average G) (f o) := he.symm ▸ smooth_average gas
  obtain ⟨k,hk,_,h⟩ := ShockBranch.smooth_secant (ha.comp o (f := f) (by unfold f; fun_prop))
  refine ⟨k,hk,?_⟩
  filter_upwards [h] with z hz
  simp only [Function.comp_apply, f, add_zero] at hz
  rw [primitive_eq, primitive_eq, ← mul_sub, hz]
  ring

/-- For nearby pressures one may subtract primitives at the same entropy
and cancel the moving lower limit. -/
theorem primitive_sub (gas : G.Regular base) :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (pressure base,pressure base,base.2),
      primitive G z.1 z.2.1 z.2.2.2 - primitive G z.1 z.2.2.1 z.2.2.2 =
        primitive G z.2.2.1 z.2.1 z.2.2.2 := by
  have ht : Tendsto (fun z : ℝ × ℝ => (velocity base,z)) (𝓝 base.2) (𝓝 base) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ht.eventually gas.eventually_regular)
  filter_upwards [ball_mem_nhds (pressure base,pressure base,base.2) hr] with z hz
  simp only [mem_ball, Prod.dist_eq, max_lt_iff] at hz
  have hc (u : ℝ) (hu : u ∈ ball (pressure base) r) :
      ContinuousAt (fun p => (G.soundSpeed (0,p,z.2.2.2))⁻¹) u := by
    have hg : G.Regular (velocity base,u,z.2.2.2) :=
      h (show (u,z.2.2.2) ∈ ball base.2 r by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hu,hz.2.2.2⟩)
    exact (hg.soundSpeed_smooth.continuousAt.inv₀ hg.soundSpeed_pos.ne').comp
      (f := fun p => (velocity base,p,z.2.2.2)) (by fun_prop)
  have hi := continuousOn_of_forall_continuousAt hc
  have hs := (convex_ball (pressure base) r).ordConnected
  unfold primitive
  rw [sub_eq_iff_eq_add, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono (hs.uIcc_subset hz.1 hz.2.2.1)).intervalIntegrable
    (hi.mono (hs.uIcc_subset hz.2.2.1 hz.2.1)).intervalIntegrable).symm

/-- Here and below the parameters are signed velocity jump, reference
pressure and prescribed state, with the strength first as in `Cubic`. -/
abbrev Param := ℝ × ℝ × State

private def wave (q : Param) := (q.1,q.2.2)

private def finish (c : ℝ × State → ℝ) (q : Param) :=
  pressure q.2.2 - q.1 * c (wave q)

private theorem finish_smooth {c : ℝ × State → ℝ} (hc : ContDiffAt ℝ ∞ c (0,base)) :
    ContDiffAt ℝ ∞ (finish c) (0,pressure base,base) :=
  contDiffAt_snd.snd.snd.fst.sub (contDiffAt_fst.mul
    (hc.comp _ (f := wave) (contDiffAt_fst.prodMk contDiffAt_snd.snd)))

private theorem frozen_sub (gas : G.Regular base) {c : ℝ × State → ℝ}
    (hc : ContDiffAt ℝ ∞ c (0,base)) :
    ∀ᶠ q : Param in 𝓝 (0,pressure base,base),
      primitive G q.2.1 (finish c q) (entropy q.2.2) - phi G q.2.1 q.2.2 =
        primitive G (pressure q.2.2) (finish c q) (entropy q.2.2) := by
  let f := fun q : Param => (q.2.1,finish c q,q.2.2.2)
  have hf : ContinuousAt f (0,pressure base,base) :=
    continuousAt_snd.fst.prodMk ((finish_smooth hc).continuousAt.prodMk continuousAt_snd.snd.snd)
  have he : f (0,pressure base,base) = (pressure base,pressure base,base.2) := by
    simp [f, finish]
  exact (he ▸ hf.tendsto : Tendsto f (𝓝 (0,pressure base,base))
    (𝓝 (pressure base,pressure base,base.2))).eventually (primitive_sub gas)

/-- Correcting the frozen integral on the smooth continuation of the shock
branch. This identity holds on both sides of zero, before splicing. -/
theorem shock_expansion (gas : G.Regular base) {c K : ℝ × State → ℝ}
    (hc : ContDiffAt ℝ ∞ c (0,base)) (hK : ContDiffAt ℝ ∞ K (0,base))
    (hc0 : ∀ᶠ x in 𝓝 base, c (0,x) = G.soundSpeed x)
    (h : ∀ᶠ q : ℝ × State in 𝓝 (0,base), EntropyProduction.RankineHugoniot G q.2
      (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q) (-c q)) :
    ∃ r : Param → ℝ, ContDiffAt ℝ ∞ r (0,pressure base,base) ∧
      ∀ᶠ q : Param in 𝓝 (0,pressure base,base),
        primitive G q.2.1 (pressure q.2.2 - q.1 * c (q.1,q.2.2))
          (entropy q.2.2 + (-q.1) ^ 3 * K (q.1,q.2.2)) - phi G q.2.1 q.2.2 =
            -q.1 + (-q.1) ^ 3 * r q := by
  obtain ⟨B,hB,hb⟩ := PressureCubic.frozen_integral gas hc hK hc0 h
  obtain ⟨k,hk,hs⟩ := entropy_secant gas
  let o : Param := (0,pressure base,base)
  have hw : ContDiffAt ℝ ∞ wave o := contDiffAt_fst.prodMk contDiffAt_snd.snd
  have hK' := hK.comp o hw
  let d := fun q : Param => (-q.1) ^ 3 * K (wave q)
  let z := fun q : Param => (d q,q.2.1,finish c q,entropy q.2.2)
  have hd : ContDiffAt ℝ ∞ d o := (contDiffAt_fst.neg.pow 3).mul hK'
  have hz : ContDiffAt ℝ ∞ z o := hd.prodMk (contDiffAt_snd.fst.prodMk
    ((finish_smooth hc).prodMk contDiffAt_snd.snd.snd.snd))
  have he : z o = (0,pressure base,base.2) := by simp [z, o, d, finish, pressure, entropy]
  have hk' := (show ContDiffAt ℝ ∞ k (z o) from he.symm ▸ hk).comp o hz
  have ht : Tendsto z (𝓝 o) (𝓝 (0,pressure base,base.2)) := by
    rw [← he]
    exact hz.continuousAt
  refine ⟨fun q => K (wave q) * (finish c q - q.2.1) * k (z q) - B (wave q),
    ((hK'.mul ((finish_smooth hc).sub contDiffAt_snd.fst)).mul hk').sub (hB.comp o hw), ?_⟩
  filter_upwards [hw.continuousAt.tendsto.eventually hb, frozen_sub gas hc, ht.eventually hs]
    with q hi hf hsec
  have hi' : primitive G (pressure q.2.2) (finish c q) (entropy q.2.2) =
      -q.1 + q.1 ^ 3 * B (wave q) := hi
  change primitive G q.2.1 (finish c q) (entropy q.2.2 + d q) -
    primitive G q.2.1 (finish c q) (entropy q.2.2) =
      d q * (finish c q - q.2.1) * k (z q) at hsec
  change primitive G q.2.1 (finish c q) (entropy q.2.2 + d q) - phi G q.2.1 q.2.2 = _
  rw [← sub_add_sub_cancel _ (primitive G q.2.1 (finish c q) (entropy q.2.2)), hsec, hf, hi']
  unfold d
  ring

/-- With a common prescribed state the forward z and backward w curves
have identical endpoint pressures and entropies. -/
theorem phi_wStart_eq_zEnd (ha : a.SmoothBranches) (p₀ : ℝ) (q : ℝ × State) :
    phi G p₀ (wStart a q) = phi G p₀ (zEnd a q) := by
  obtain ⟨b,c,_,_,_,_,hz,hw,hk,_⟩ := ha
  simp [phi, wStart, zEnd, pressure, entropy, hz, hw, LocalProfile.Curve.ds, hk, sub_eq_add_neg]

/-- Both actual jumps are oriented from left to right. The prescribed
state is on the left for z and on the right for w. The coefficients
are smooth in signed strength, moving lower pressure and state, even
at strength zero. Only the shock magnitude is cut off. -/
theorem jump_expansions (gas : G.Regular base) (ha : a.SmoothBranches)
    (hK : ContDiffAt ℝ ∞ a.z.factor (0,base)) :
    ∃ rz rw : Param → ℝ,
      ContDiffAt ℝ ∞ rz (0,pressure base,base) ∧ ContDiffAt ℝ ∞ rw (0,pressure base,base) ∧
      ∀ᶠ q : Param in 𝓝 (0,pressure base,base),
        phi G q.2.1 (zEnd a (q.1,q.2.2)) - phi G q.2.1 q.2.2 =
          -q.1 + shock q.1 ^ 3 * rz q ∧
        phi G q.2.1 q.2.2 - phi G q.2.1 (wStart a (q.1,q.2.2)) =
          q.1 + shock q.1 ^ 3 * rw q := by
  have he := phi_wStart_eq_zEnd ha
  obtain ⟨b,c,hb,hc,_,hc0,hz,_,_,hr,h⟩ := ha
  obtain ⟨r,hr',hs⟩ := shock_expansion gas hc hK hc0 (h.mono fun _ hq => hq.2.2.1)
  have hw : Tendsto wave (𝓝 (0,pressure base,base)) (𝓝 (0,base)) :=
    continuousAt_fst.tendsto.prodMk_nhds continuousAt_snd.snd.tendsto
  refine ⟨r,-r,hr',hr'.neg,?_⟩
  filter_upwards [hs, hw.eventually hr, frozen_sub gas hb] with q hshock hrare hf
  have hj : phi G q.2.1 (zEnd a (q.1,q.2.2)) - phi G q.2.1 q.2.2 =
      -q.1 + shock q.1 ^ 3 * r q := by
    change primitive G q.2.1 (pressure q.2.2 + a.z.dp (wave q))
      (entropy q.2.2 + shock q.1 ^ 3 * a.z.factor (wave q)) - phi G q.2.1 q.2.2 = _
    rw [hz, Pi.neg_apply, ← sub_eq_add_neg]
    by_cases ht : q.1 < 0
    · simp only [WaveSplice.drop, wave, ht, ite_true, shock, max_eq_left (neg_nonneg.mpr ht.le)]
      exact hshock
    · have hi : primitive G (pressure q.2.2) (finish b q) (entropy q.2.2) = -q.1 := hrare
      simpa [WaveSplice.drop, finish, wave, ht, shock,
        max_eq_right (neg_nonpos.mpr (le_of_not_gt ht))] using hf.trans hi
  refine ⟨hj,?_⟩
  rw [he, ← neg_sub, hj, Pi.neg_apply]
  ring

section Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Put a coefficient already expressed in shock magnitude into the
interaction estimates. The same bounds work after shrinking the chart
or enlarging the constant, so multiple coefficients can share a scale. -/
theorem cubic_box {f : ℝ × E → ℝ} (hf : ContDiffAt ℝ 1 f (0,x)) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧
      ∀ (δ L : ℝ), δ ≤ d → B ≤ L → ∀ Ω ⊆ closedBall x d, Convex ℝ Ω →
        ∃ g : Cubic Ω δ L, g.factor = f := by
  obtain ⟨B,hB⟩ := exists_gt (max 1 (max |f (0,x)| ‖fderiv ℝ f (0,x)‖))
  obtain ⟨hb,hf₀,hd₀⟩ := (show 1 < B ∧ |f (0,x)| < B ∧ ‖fderiv ℝ f (0,x)‖ < B by
    simpa only [max_lt_iff] using hB)
  have hval := hf.continuousAt.abs.tendsto.eventually_lt_const hf₀
  have hder := (hf.continuousAt_fderiv one_ne_zero).norm.tendsto.eventually_lt_const hd₀
  obtain ⟨d,hd,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (hval.and ((hf.eventually (by simp)).and hder))
  refine ⟨d,hd,B,hb.le,?_⟩
  intro δ L hδ hL Ω hΩ hconv
  have hm (q : ℝ × E) (hq : q ∈ Icc 0 δ ×ˢ Ω) : q ∈ closedBall (0,x) d := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hq.1.1]
    exact max_le (hq.1.2.trans hδ) (hΩ hq.2)
  exact ⟨⟨f, hconv, fun q hq => (h (hm q hq)).1.le.trans hL,
    fun q hq => (h (hm q hq)).2.1.differentiableAt_one,
    fun q hq => (h (hm q hq)).2.2.le.trans hL⟩, rfl⟩

/-- For a signed-strength coefficient, reflect the strength before
evaluating at the nonnegative shock magnitude. The jump identity also
holds for rarefactions, where neither coefficient contributes. -/
theorem signed_cubic_box {f : ℝ × E → ℝ} (hf : ContDiffAt ℝ ∞ f (0,x)) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧
      ∀ (δ L : ℝ), δ ≤ d → B ≤ L → ∀ Ω ⊆ closedBall x d, Convex ℝ Ω →
        ∃ g : Cubic Ω δ L, ∀ σ y, g.jump σ y = shock σ ^ 3 * f (σ,y) := by
  let N := fun q : ℝ × E => (-q.1,q.2)
  have hf' : ContDiffAt ℝ ∞ f (N (0,x)) := by simpa [N] using hf
  have hN : ContDiffAt ℝ 1 N (0,x) := contDiffAt_fst.neg.prodMk contDiffAt_snd
  obtain ⟨d,hd,B,hB,h⟩ := cubic_box ((hf'.of_le (by simp)).comp _ hN)
  refine ⟨d,hd,B,hB,?_⟩
  intro δ L hδ hL Ω hΩ hconv
  obtain ⟨g,hg⟩ := h δ L hδ hL Ω hΩ hconv
  refine ⟨g,?_⟩
  intro σ y
  rcases le_total σ 0 with hs | hs
  · simp [Cubic.jump, hg, N, shock, max_eq_left (neg_nonneg.mpr hs)]
  · simp [Cubic.jump, shock, max_eq_right (neg_nonpos.mpr hs)]

/-- Realize a simultaneous pair of local identities with the same
interaction constants. The predicate can relate both remainders. -/
theorem signed_cubic_pair {fz fw : ℝ × E → ℝ} {P : ℝ × E → ℝ → ℝ → Prop}
    (hz : ContDiffAt ℝ ∞ fz (0,x)) (hw : ContDiffAt ℝ ∞ fw (0,x))
    (h : ∀ᶠ q : ℝ × E in 𝓝 (0,x), P q (shock q.1 ^ 3 * fz q) (shock q.1 ^ 3 * fw q)) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ (δ L : ℝ), δ ≤ d → B ≤ L →
      ∃ rz rw : Cubic (closedBall x d) δ L,
        ∀ σ : ℝ, |σ| ≤ δ → ∀ y ∈ closedBall x d, P (σ,y) (rz.jump σ y) (rw.jump σ y) := by
  obtain ⟨dz,hdz,Bz,hBz,hz'⟩ := signed_cubic_box hz
  obtain ⟨dw,hdw,Bw,_,hw'⟩ := signed_cubic_box hw
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp h
  let d := min r (min dz dw)
  have dr : d ≤ r := min_le_left _ _
  have dz' : d ≤ dz := (min_le_right _ _).trans (min_le_left _ _)
  have dw' : d ≤ dw := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,lt_min hr (lt_min hdz hdw),max Bz Bw,hBz.trans (le_max_left _ _),?_⟩
  intro δ L hδ hL
  obtain ⟨hLz,hLw⟩ := max_le_iff.mp hL
  obtain ⟨rz,ez⟩ := hz' δ L (hδ.trans dz') hLz _ (closedBall_subset_closedBall dz')
    (convex_closedBall _ d)
  obtain ⟨rw,ew⟩ := hw' δ L (hδ.trans dw') hLw _ (closedBall_subset_closedBall dw')
    (convex_closedBall _ d)
  refine ⟨rz,rw,?_⟩
  intro σ hσ y hy
  have hm : (σ,y) ∈ closedBall ((0 : ℝ),x) r := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le (hσ.trans hδ) (mem_closedBall.mp hy)).trans dr
  rw [ez, ew]
  exact he hm

end Box

/-- A common pressure and state box for both interaction remainders.
Both bounds include derivatives in the reference pressure as well. -/
theorem uniform_cubics (gas : G.Regular base) (ha : a.SmoothBranches)
    (hK : ContDiffAt ℝ ∞ a.z.factor (0,base)) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ (δ L : ℝ), δ ≤ d → B ≤ L →
      ∃ rz rw : Cubic (closedBall (pressure base,base) d) δ L,
        ∀ σ : ℝ, |σ| ≤ δ → ∀ y ∈ closedBall (pressure base,base) d,
          phi G y.1 (zEnd a (σ,y.2)) - phi G y.1 y.2 = -σ + rz.jump σ y ∧
          phi G y.1 y.2 - phi G y.1 (wStart a (σ,y.2)) = σ + rw.jump σ y := by
  obtain ⟨fz,fw,hz,hw,h⟩ := jump_expansions gas ha hK
  exact signed_cubic_pair (x := (pressure base,base))
    (P := fun q z w =>
      phi G q.2.1 (zEnd a (q.1,q.2.2)) - phi G q.2.1 q.2.2 = -q.1 + z ∧
      phi G q.2.1 q.2.2 - phi G q.2.1 (wStart a (q.1,q.2.2)) = q.1 + w)
    hz hw h

/-- Fixing the reference pressure preserves the same coefficient and
derivative bounds, on any convex subchart of the state ball. -/
theorem cubic_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p p₀ d δ L : ℝ} {x : E} {Ω : Set E}
    (g : Cubic (closedBall (p,x) d) δ L) (hp : p₀ ∈ closedBall p d)
    (hΩ : Ω ⊆ closedBall x d) (hconv : Convex ℝ Ω) :
    ∃ r : Cubic Ω δ L, ∀ σ y, r.jump σ y = g.jump σ (p₀,y) := by
  let i := fun q : ℝ × E => (q.1,p₀,q.2)
  let D : (ℝ × E) →L[ℝ] (ℝ × ℝ × E) :=
    (ContinuousLinearMap.fst ℝ ℝ E).prod
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ E))
  have hD : ‖D‖ ≤ 1 := by
    refine D.opNorm_le_bound zero_le_one ?_
    intro q
    simp [D, Prod.norm_def]
  have hm (q : ℝ × E) (hq : q ∈ Icc 0 δ ×ˢ Ω) :
      i q ∈ Icc 0 δ ×ˢ closedBall (p,x) d := by
    refine ⟨hq.1, ?_⟩
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le hp (hΩ hq.2)
  have hd (q : ℝ × E) (hq : q ∈ Icc 0 δ ×ˢ Ω) :
      HasFDerivAt (g.factor ∘ i) ((fderiv ℝ g.factor (i q)).comp D) q := by
    have hi : HasFDerivAt i D q :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const p₀ q).prodMk hasFDerivAt_snd)
    exact (g.diff _ (hm q hq)).hasFDerivAt.comp q hi
  refine ⟨⟨g.factor ∘ i, hconv, fun q hq => g.bound _ (hm q hq),
    fun q hq => (hd q hq).differentiableAt, ?_⟩, fun _ _ => rfl⟩
  intro q hq
  rw [(hd q hq).fderiv]
  exact ((fderiv ℝ g.factor (i q)).opNorm_comp_le D).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hD).trans (g.deriv _ (hm q hq)))

/-- For the interaction lemma the reference may be chosen separately
for each interaction, with one radius and one bound for all choices. -/
theorem uniform_state_cubics (gas : G.Regular base) (ha : a.SmoothBranches)
    (hK : ContDiffAt ℝ ∞ a.z.factor (0,base)) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ (δ L : ℝ), δ ≤ d → B ≤ L →
      ∀ p₀ ∈ closedBall (pressure base) d, ∀ Ω ⊆ closedBall base d, Convex ℝ Ω →
        ∃ rz rw : Cubic Ω δ L,
          ∀ σ : ℝ, |σ| ≤ δ → ∀ x ∈ Ω,
            phi G p₀ (zEnd a (σ,x)) - phi G p₀ x = -σ + rz.jump σ x ∧
            phi G p₀ x - phi G p₀ (wStart a (σ,x)) = σ + rw.jump σ x := by
  obtain ⟨d,hd,B,hB,h⟩ := uniform_cubics gas ha hK
  refine ⟨d,hd,B,hB,?_⟩
  intro δ L hδ hL p₀ hp Ω hΩ hconv
  obtain ⟨gz,gw,he⟩ := h δ L hδ hL
  obtain ⟨rz,hz⟩ := cubic_slice gz hp hΩ hconv
  obtain ⟨rw,hw⟩ := cubic_slice gw hp hΩ hconv
  refine ⟨rz,rw,?_⟩
  intro σ hσ x hx
  rw [hz, hw]
  exact he σ hσ (p₀,x) (by rw [mem_closedBall, Prod.dist_eq]; exact max_le hp (hΩ hx))

end ActualPhi

end PeriodicEuler
end
end
