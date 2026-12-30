-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasSolver

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # Strict speed inequalities for physical fronts

Use the volume increment on the energy Hugoniot locus. The entropy change
is cubic, so the pressure lies strictly above the tangent line to the
isentrope at the opposite endpoint. Mass and momentum then place the
actual shock speed strictly between the two characteristic speeds. -/

open EntropyProduction PhysicalTimes

variable {G : Gas} {base : State}

namespace ShockSpeed

private abbrev Point := ℝ × ℝ
private def P (G : Gas) (z : Point) := G.p z.1 z.2
private def dv (f : Point → ℝ) (z : Point) := deriv (fun v => f (v,z.2)) z.1

private theorem smooth_dv {f : Point → ℝ} {z : Point} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dv f) z := by
  let F := fun (y : Point) (v : ℝ) => f (v,y.2)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z,z.1) :=
    hf.comp (z,z.1) (f := fun w : Point × ℝ => (w.2,w.1.2)) (by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun y : Point => fderiv ℝ (F y) y.1) z :=
    ContDiffAt.fderiv (f := F) (g := Prod.fst) hF contDiffAt_fst (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- The isentropic pressure remainder divided by the squared volume
increment extends smoothly, with value pᵥᵥ / 2 at zero. -/
private theorem taylor {f : Point → ℝ} {z : Point} (hf : ContDiffAt ℝ ∞ f z) :
    ∃ A : ℝ × Point → ℝ, ContDiffAt ℝ ∞ A (0,z) ∧ A (0,z) = dv (dv f) z / 2 ∧
      ∀ᶠ q : ℝ × Point in 𝓝 (0,z),
        f (q.2.1 + q.1,q.2.2) - f q.2 - q.1 * dv f q.2 = q.1 ^ 2 * A q := by
  let w := fun q : ℝ × Point => (q.2.1 + q.1,q.2.2)
  have hw : ContDiff ℝ ∞ w := by unfold w; fun_prop
  have hw0 : w (0,z) = z := by simp [w]
  have hd := smooth_dv hf
  have h : ContDiffAt ℝ ∞ (dv f ∘ w) (0,z) :=
    (show ContDiffAt ℝ ∞ (dv f) (w (0,z)) by rwa [hw0]).comp _ hw.contDiffAt
  obtain ⟨B,hB,hB0,hb⟩ := ShockBranch.smooth_secant h
  have hv : DifferentiableAt ℝ (fun v => dv f (v,z.2)) z.1 :=
    (hd.differentiableAt (by simp)).comp _ (f := fun v => (v,z.2)) (by fun_prop)
  have he : B (0,z) = dv (dv f) z := by
    rw [hB0]
    have h' := hv.hasDerivAt.comp_of_eq (0 : ℝ) ((hasDerivAt_id' _).const_add z.1)
      (by simp)
    simpa [w, Function.comp_def, dv] using h'.deriv
  let r := fun q : ℝ × Point => f (w q) - q.1 * dv f q.2
  have h1 : ContDiffAt ℝ 1 f (w (0,z)) := hw0.symm ▸ hf.of_le (by simp)
  have hr : ∀ᶠ q : ℝ × Point in 𝓝 (0,z),
      HasDerivAt (fun t => r (t,q.2)) (q.1 ^ 1 * B q) q.1 := by
    filter_upwards [hb, hw.continuous.continuousAt.tendsto.eventually
      (h1.eventually (by simp))] with q hq hf'
    have hq' : DifferentiableAt ℝ (fun v => f (v,q.2.2)) (q.2.1 + q.1) :=
      hf'.differentiableAt_one.comp _ (f := fun v => (v,q.2.2)) (by fun_prop)
    have h' := (hq'.hasDerivAt.comp q.1 ((hasDerivAt_id' _).const_add q.2.1)).sub
      ((hasDerivAt_id' _).mul_const (dv f q.2))
    simp only [Function.comp_apply, w, add_zero, Prod.mk.eta] at hq
    simpa [r, w, Function.comp_def, pow_one, ← hq, dv] using! h'
  obtain ⟨A,hA,hA0,ha⟩ := ShockBranch.primitive_factor 1 hB hr
  refine ⟨A,hA,by rw [hA0,he]; norm_num,?_⟩
  filter_upwards [ha] with q hq
  simpa [r, w, sub_right_comm] using hq

private theorem eos (h : G.Regular base) :
    G.p (G.volumeAt base) (entropy base) = pressure base := by
  obtain ⟨_,_,_,_,_,_,hi⟩ := h.localLaw
  exact hi.self_of_nhds.2.2

private theorem speed_sq (h : G.Regular base) :
    G.soundSpeed base ^ 2 = -dv (P G) (G.volumeAt base,entropy base) := by
  obtain ⟨_,_,ha,_,_,hs,_⟩ := h.localLaw
  exact Real.sq_sqrt (neg_nonneg.mpr (hs _ ha).2.1.le)

/-- On the energy Hugoniot locus, the entropy secant contributes only
a cubic term. The strict quadratic remainder is uniform in both states. -/
private theorem tangent (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), ∀ s : ℝ,
      RankineHugoniot G q.1 q.2 s → s ≠ 0 → G.volumeAt q.2 ≠ G.volumeAt q.1 →
        pressure q.1 - (G.volumeAt q.2 - G.volumeAt q.1) * G.soundSpeed q.1 ^ 2 <
          pressure q.2 := by
  obtain ⟨_,ho,ha,he,_,hs,_⟩ := gas.localLaw
  let z := (G.volumeAt base,entropy base)
  have hp : ContDiffAt ℝ ∞ (P G) z := (smooth_dv (he.contDiffAt (ho.mem_nhds ha))).neg
  obtain ⟨A,hA,hA0,ht⟩ := taylor hp
  have hApos : 0 < A (0,z) := hA0.symm ▸ half_pos (hs _ ha).2.2
  let F := fun q : ℝ × Point => G.p q.2.1 (q.2.2 + q.1)
  have hF : ContDiffAt ℝ ∞ F (0,z) := by
    have h : ContDiffAt ℝ ∞ (P G) (z.1,z.2 + 0) := by simpa using hp
    exact h.comp ((0 : ℝ),z) (f := fun q : ℝ × Point => (q.2.1,q.2.2 + q.1))
      (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.add contDiffAt_fst))
  obtain ⟨B,hB,_,hb⟩ := ShockBranch.smooth_secant hF
  obtain ⟨K,hK,_,_,_,hk⟩ := ShockBranch.entropy_factor gas
  let d := fun q : State × State => G.volumeAt q.2 - G.volumeAt q.1
  let e := fun q : State × State => entropy q.2 - entropy q.1
  let N := 𝓝 (base,base)
  have hl := (continuousAt_fst (p := (base,base))).tendsto
  have hr := (continuousAt_snd (p := (base,base))).tendsto
  have hv : ContinuousAt G.volumeAt base :=
    gas.chart.comp (f := fun x : State => x.2) continuousAt_snd
  have hS : ContinuousAt entropy base := continuousAt_snd.snd
  have hd : Tendsto d N (𝓝 0) := by
    simpa using (hv.tendsto.comp hr).sub (hv.tendsto.comp hl)
  have hE : Tendsto e N (𝓝 0) := by
    simpa using (hS.tendsto.comp hr).sub (hS.tendsto.comp hl)
  have hvv := hd.prodMk_nhds ((hv.tendsto.comp hl).prodMk_nhds (hS.tendsto.comp hl))
  have hss := hE.prodMk_nhds ((hv.tendsto.comp hr).prodMk_nhds (hS.tendsto.comp hl))
  have hkk := hd.prodMk_nhds hl
  have hpos := (hA.continuousAt.tendsto.comp hvv).add
    ((hd.mul (hK.continuousAt.tendsto.comp hkk)).mul (hB.continuousAt.tendsto.comp hss))
  simp only [zero_mul,add_zero] at hpos
  filter_upwards [hl.eventually gas.eventually_regular, hr.eventually gas.eventually_regular,
    hvv.eventually ht, hss.eventually hb, (hkk.prodMk_nhds hE).eventually hk,
    hpos.eventually (lt_mem_nhds hApos)] with q hx hy h₁ h₂ h₃ h₄
  intro s rh hn hvne
  have hres : ShockBranch.residual G ((d q,q.1),e q) = 0 := by
    simp only [ShockBranch.residual,d,e,add_sub_cancel,eos hy]
    exact rh.hugoniot hn
  have hcube : d q ^ 3 * K (d q,q.1) = e q := h₃.mp hres
  change G.p (G.volumeAt q.1 + d q) (entropy q.1) - G.p (G.volumeAt q.1) (entropy q.1) -
    d q * dv (P G) (G.volumeAt q.1,entropy q.1) =
      d q ^ 2 * A (d q,G.volumeAt q.1,entropy q.1) at h₁
  change G.p (G.volumeAt q.2) (entropy q.1 + e q) - G.p (G.volumeAt q.2) (entropy q.1 + 0) =
    e q * B (e q,G.volumeAt q.2,entropy q.1) at h₂
  rw [show G.volumeAt q.1 + d q = G.volumeAt q.2 from add_sub_cancel _ _, eos hx] at h₁
  rw [show entropy q.1 + e q = entropy q.2 from add_sub_cancel _ _, add_zero, eos hy] at h₂
  nth_rw 1 [← hcube] at h₂
  change 0 < A (d q,G.volumeAt q.1,entropy q.1) +
    d q * K (d q,q.1) * B (e q,G.volumeAt q.2,entropy q.1) at h₄
  have hstrict := mul_pos (sq_pos_of_ne_zero (show d q ≠ 0 from sub_ne_zero.mpr hvne)) h₄
  change pressure q.1 - d q * G.soundSpeed q.1 ^ 2 < pressure q.2
  rw [speed_sq hx]
  linear_combination hstrict - h₁ - h₂

/-- Squared speed comparison with the first endpoint. Its orientation
depends only on the sign of the volume change. -/
private theorem comparison (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), ∀ s : ℝ,
      RankineHugoniot G q.1 q.2 s → s ≠ 0 →
      let d := G.volumeAt q.2 - G.volumeAt q.1
      (d < 0 → G.soundSpeed q.1 < |s|) ∧ (0 < d → |s| < G.soundSpeed q.1) := by
  filter_upwards [tangent gas, continuousAt_fst.tendsto.eventually gas.eventually_regular]
    with q ht hx
  intro s rh hs d
  have hprod (hd : d ≠ 0) : 0 < d * (G.soundSpeed q.1 ^ 2 - |s| ^ 2) := by
    rw [sq_abs]
    have h := ht s rh hs (sub_ne_zero.mp hd)
    unfold d
    linear_combination h - rh.momentum + s * rh.mass
  constructor
  · intro hd
    have h := neg_of_mul_pos_right (hprod hd.ne) hd.le
    exact (sq_lt_sq₀ hx.soundSpeed_pos.le (abs_nonneg s)).mp (sub_neg.mp h)
  · intro hd
    have h := pos_of_mul_pos_right (hprod hd.ne') hd.le
    exact (sq_lt_sq₀ (abs_nonneg s) hx.soundSpeed_pos.le).mp (sub_pos.mp h)

/-- A speed satisfying the physical jump conditions is strictly inside
the appropriate characteristic interval on every compressive jump. -/
theorem shocks (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), ∀ s : ℝ, RankineHugoniot G q.1 q.2 s →
      velocity q.2 < velocity q.1 →
      (s < 0 → -G.soundSpeed q.2 < s ∧ s < -G.soundSpeed q.1) ∧
      (0 < s → G.soundSpeed q.2 < s ∧ s < G.soundSpeed q.1) := by
  have swap : Tendsto Prod.swap (𝓝 (base,base)) (𝓝 (base,base)) :=
    continuousAt_snd.tendsto.prodMk_nhds continuousAt_fst.tendsto
  filter_upwards [comparison gas, swap.eventually (comparison gas)] with q hl hr
  intro s rh hu
  have rev : RankineHugoniot G q.2 q.1 s :=
    ⟨by linear_combination -rh.mass, by linear_combination -rh.momentum,
      by linear_combination -rh.energy⟩
  have hm : 0 < s * (G.volumeAt q.2 - G.volumeAt q.1) := rh.mass.symm ▸ sub_pos.mpr hu
  constructor
  · intro hs
    have hd := neg_of_mul_pos_right hm hs.le
    have h₁ := (hl s rh hs.ne).1 hd
    have h₂ := (hr s rev hs.ne).2 (sub_pos.mpr (sub_neg.mp hd))
    rw [abs_of_neg hs] at h₁ h₂
    exact ⟨neg_lt.mp h₂, lt_neg.mp h₁⟩
  · intro hs
    have hd := pos_of_mul_pos_right hm hs.le
    have h₁ := (hl s rh hs.ne').2 hd
    have h₂ := (hr s rev hs.ne').1 (sub_neg.mpr (sub_pos.mp hd))
    rw [abs_of_pos hs] at h₁ h₂
    exact ⟨h₂,h₁⟩

/-- Strict pressure monotonicity at common entropy. The velocities
need not agree since they do not enter the sound speed. -/
theorem pressure_mono (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), entropy q.2 = entropy q.1 →
      pressure q.1 < pressure q.2 → G.soundSpeed q.1 < G.soundSpeed q.2 := by
  obtain ⟨r,hr,hreg⟩ := nhds_basis_closedBall.mem_iff.mp gas.eventually_regular
  filter_upwards [closedBall_mem_nhds (base,base) hr] with q hq
  intro he hp
  simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at hq
  let f := fun p => G.soundSpeed (velocity q.1,p,entropy q.1)
  have hd (p) (h : p ∈ closedBall (pressure base) r) : 0 < deriv f p := by
    have hx : (velocity q.1,p,entropy q.1) ∈ closedBall base r := by
      simp only [mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨hq.1.1,h,hq.1.2.2⟩
    exact (hreg hx).soundSpeed_pressure_pos
  have hm : StrictMonoOn f (closedBall (pressure base) r) :=
    strictMonoOn_of_deriv_pos (convex_closedBall _ _)
      (fun p h => (differentiableAt_of_deriv_ne_zero (hd p h).ne').continuousAt.continuousWithinAt)
      (fun p h => hd p (interior_subset h))
  have h := hm (a := pressure q.1) (b := pressure q.2) hq.1.2.1 hq.2.2.1 hp
  change G.soundSpeed q.1 < G.soundSpeed (velocity q.1,pressure q.2,entropy q.1) at h
  rw [← he] at h
  exact h

/-- Physical speed on nonzero shocks, obtained from momentum conservation. -/
def actual (l r : State) : ℝ := (pressure r - pressure l) / (velocity r - velocity l)

theorem actual_eq {l r : State} {s : ℝ} (rh : RankineHugoniot G l r s)
    (hu : velocity r ≠ velocity l) : actual l r = s :=
  (div_eq_iff (sub_ne_zero.mpr hu)).mpr rh.momentum.symm

/-- Strict inequalities for the exact shock speed and the mean fan speed.
The pressure tests also apply to individual subfronts of a split fan. -/
structure Strict (G : Gas) (l r : State) : Prop where
  z_shock : ∀ {s : ℝ}, RankineHugoniot G l r s → velocity r < velocity l → s < 0 →
    -G.soundSpeed r < s ∧ s < -G.soundSpeed l
  w_shock : ∀ {s : ℝ}, RankineHugoniot G l r s → velocity r < velocity l → 0 < s →
    G.soundSpeed r < s ∧ s < G.soundSpeed l
  z_rare : entropy r = entropy l → pressure r < pressure l →
    -G.soundSpeed l < (-G.soundSpeed l + -G.soundSpeed r) / 2 ∧
    (-G.soundSpeed l + -G.soundSpeed r) / 2 < -G.soundSpeed r
  w_rare : entropy r = entropy l → pressure l < pressure r →
    G.soundSpeed l < (G.soundSpeed l + G.soundSpeed r) / 2 ∧
    (G.soundSpeed l + G.soundSpeed r) / 2 < G.soundSpeed r

theorem strict (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), Strict G q.1 q.2 := by
  have swap : Tendsto Prod.swap (𝓝 (base,base)) (𝓝 (base,base)) :=
    continuousAt_snd.tendsto.prodMk_nhds continuousAt_fst.tendsto
  filter_upwards [shocks gas, pressure_mono gas, swap.eventually (pressure_mono gas)]
    with q h hw hz
  refine ⟨fun {s} rh hu => (h s rh hu).1, fun {s} rh hu => (h s rh hu).2, ?_, ?_⟩
  · intro he hp
    have hlt : -G.soundSpeed q.1 < -G.soundSpeed q.2 := neg_lt_neg (hz he.symm hp)
    exact ⟨left_lt_add_div_two.mpr hlt, add_div_two_lt_right.mpr hlt⟩
  · intro he hp
    exact ⟨left_lt_add_div_two.mpr (hw he hp), add_div_two_lt_right.mpr (hw he hp)⟩

/-- For a wave on either physical curve, the signed strength alone selects
the speed test. No lower bound on its magnitude is required. -/
structure OnCurves (a : LocalProfile.Curves G base) (l r : State) : Prop
    extends Strict G l r where
  z : ∀ {σ : ℝ}, zEnd a (σ,l) = r → σ < 0 →
    RankineHugoniot G l r (actual l r) ∧ -G.soundSpeed r < actual l r ∧
      actual l r < -G.soundSpeed l
  w : ∀ {σ : ℝ}, wStart a (σ,r) = l → σ < 0 →
    RankineHugoniot G l r (actual l r) ∧ G.soundSpeed r < actual l r ∧
      actual l r < G.soundSpeed l
  z_fan : ∀ {σ : ℝ}, zEnd a (σ,l) = r → 0 < σ →
    -G.soundSpeed l < (-G.soundSpeed l + -G.soundSpeed r) / 2 ∧
    (-G.soundSpeed l + -G.soundSpeed r) / 2 < -G.soundSpeed r
  w_fan : ∀ {σ : ℝ}, wStart a (σ,r) = l → 0 < σ →
    G.soundSpeed l < (G.soundSpeed l + G.soundSpeed r) / 2 ∧
    (G.soundSpeed l + G.soundSpeed r) / 2 < G.soundSpeed r

private theorem ball {P : State → State → Prop} {R : ℝ} (hR : 0 < R)
    (h : ∀ᶠ q : State × State in 𝓝 (base,base), P q.1 q.2) :
    ∃ r ∈ Ioo 0 R, ∀ l ∈ closedBall base r, ∀ u ∈ closedBall base r, P l u := by
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hd)
  refine ⟨r,⟨hr,hr'.trans_le (min_le_left _ _)⟩,fun l hl u hu =>
    hsub (show (l,u) ∈ closedBall (base,base) d from ?_)⟩
  rw [mem_closedBall, Prod.dist_eq]
  exact (max_le (mem_closedBall.mp hl) (mem_closedBall.mp hu)).trans
    (hr'.le.trans (min_le_right _ _))

/-- Recover the signed jump speeds and the rarefaction pressure directions
directly from the two sides of the pressure splice. -/
private theorem branches {a : LocalProfile.Curves G base} (ha : a.SmoothBranches)
    (gas : G.Regular base) :
    ∀ᶠ q : ℝ × State in 𝓝 (0,base),
      (q.1 < 0 → ∃ s > 0, RankineHugoniot G q.2 (zEnd a q) (-s) ∧
        RankineHugoniot G (wStart a q) q.2 s) ∧
      (0 < q.1 → pressure (zEnd a q) < pressure q.2 ∧ pressure (wStart a q) < pressure q.2) := by
  obtain ⟨b,c,hb,_,hb0,_,hz,hw,hfac,_,hrh⟩ := ha
  have hpos : 0 < b (0,base) := hb0.self_of_nhds.symm ▸ gas.soundSpeed_pos
  filter_upwards [hrh,hb.continuousAt.eventually (lt_mem_nhds hpos)] with q hq hp
  constructor
  · intro hn
    refine ⟨c q,hq.1,?_,?_⟩
    · simpa [zEnd,hz,WaveSplice.drop,hn,LocalProfile.Curve.ds,Interaction.shock,
        max_eq_left (neg_nonneg.mpr hn.le),sub_eq_add_neg] using hq.2.2.1
    · simpa [wStart,hw,WaveSplice.drop,hn,LocalProfile.Curve.ds,hfac,Interaction.shock,
        max_eq_left (neg_nonneg.mpr hn.le)] using hq.2.2.2
  · intro ht
    have hlt := sub_lt_self (pressure q.2) (mul_pos ht hp)
    simp only [zEnd,wStart,pressure,hz,hw,Pi.neg_apply,WaveSplice.drop,ite_eq_right ht.not_gt,
      ← sub_eq_add_neg]
    exact ⟨hlt,hlt⟩

end ShockSpeed

/-- One ball for all compressive RH jumps and isentropic fans, including
subfronts selected independently of a Riemann solver. -/
theorem Gas.Regular.strictSpeeds (gas : G.Regular base) :
    ∃ r > 0, ∀ l ∈ closedBall base r, ∀ u ∈ closedBall base r, ShockSpeed.Strict G l u := by
  obtain ⟨r,hr,h⟩ := ShockSpeed.ball zero_lt_one (ShockSpeed.strict gas)
  exact ⟨r,hr.1,h⟩

/-- Both endpoints can vary. Their velocity difference recovers the
parameter of either curve and tends to zero on the diagonal. -/
theorem LocalProfile.Curves.SmoothBranches.strictSpeeds {a : LocalProfile.Curves G base}
    (ha : a.SmoothBranches) (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), ShockSpeed.OnCurves a q.1 q.2 := by
  have hl := (continuousAt_fst (p := (base,base))).tendsto
  have hr := (continuousAt_snd (p := (base,base))).tendsto
  let d := fun q : State × State => velocity q.2 - velocity q.1
  have hd : Tendsto d (𝓝 (base,base)) (𝓝 0) := by
    have hu : ContinuousAt velocity base := continuousAt_fst
    simpa using (hu.tendsto.comp hr).sub (hu.tendsto.comp hl)
  have h := ShockSpeed.branches ha gas
  filter_upwards [ShockSpeed.strict gas, (hd.prodMk_nhds hl).eventually h,
    (hd.prodMk_nhds hr).eventually h] with q hs hz hw
  have dz {σ} (he : zEnd a (σ,q.1) = q.2) : d q = σ := by
    change velocity q.2 - velocity q.1 = σ
    rw [← he]
    exact add_sub_cancel_left _ _
  have dw {σ} (he : wStart a (σ,q.2) = q.1) : d q = σ := by
    change velocity q.2 - velocity q.1 = σ
    rw [← he]
    exact sub_sub_cancel _ _
  refine ⟨hs,?_,?_,?_,?_⟩
  · intro σ he hn
    have hu := sub_neg.mp (show velocity q.2 - velocity q.1 < 0 from (dz he).trans_lt hn)
    obtain ⟨s,hp,rh,_⟩ := hz.1 (lt_of_eq_of_lt (dz he) hn)
    rw [dz he,he] at rh
    rw [ShockSpeed.actual_eq rh hu.ne]
    exact ⟨rh,hs.z_shock rh hu (neg_neg_of_pos hp)⟩
  · intro σ he hn
    have hu := sub_neg.mp (show velocity q.2 - velocity q.1 < 0 from (dw he).trans_lt hn)
    obtain ⟨s,hp,_,rh⟩ := hw.1 (lt_of_eq_of_lt (dw he) hn)
    rw [dw he,he] at rh
    rw [ShockSpeed.actual_eq rh hu.ne]
    exact ⟨rh,hs.w_shock rh hu hp⟩
  · intro σ he hp
    have hlt := (hz.2 (hp.trans_eq (dz he).symm)).1
    rw [dz he,he] at hlt
    apply hs.z_rare _ hlt
    rw [← he]
    simp [zEnd,entropy,a.z.ds_rare hp.le]
  · intro σ he hp
    have hlt := (hw.2 (hp.trans_eq (dw he).symm)).2
    rw [dw he,he] at hlt
    apply hs.w_rare _ hlt
    rw [← he]
    simp [wStart,entropy,a.w.ds_rare hp.le]

/-- Strict speed bounds on a single closed ball inside the solver chart.
The solver supplies regularity at the base and the physical branches. -/
theorem GasSolver.strictSpeeds (m : GasSolver G base) :
    ∃ r ∈ Ioo 0 m.radius, ∀ l ∈ closedBall base r, ∀ u ∈ closedBall base r,
      ShockSpeed.OnCurves m.curves l u :=
  ShockSpeed.ball m.positive (m.smooth.strictSpeeds
    (m.estimates.regular base (mem_closedBall_self m.positive.le)))

end PeriodicEuler
end
end
