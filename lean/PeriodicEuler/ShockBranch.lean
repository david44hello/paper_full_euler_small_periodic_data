-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalTimes

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # Physical shock branches in velocity coordinates

Use the volume increment as parameter for the energy Hugoniot locus. The
isentropic trapezoid error has a smooth cubic factor. Dividing by the
entropy secant preserves this factor on the implicit locus. Both acoustic
families then use the same change of parameter to the velocity jump. -/

namespace ShockBranch

variable {G : Gas} {base : State}

private theorem implicit_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E × ℝ → ℝ} {a : E} {b d : ℝ}
    (hf : ContDiffAt ℝ ∞ f (a,b)) (hz : f (a,b) = 0)
    (hd : HasDerivAt (fun t => f (a,t)) d b) (hn : d ≠ 0) :
    ∃ g : E → ℝ, ContDiffAt ℝ ∞ g a ∧ g a = b ∧
      (∀ᶠ x in 𝓝 a, f (x,g x) = 0) ∧
      ∀ᶠ q in 𝓝 (a,b), f q = 0 ↔ g q.1 = q.2 := by
  let L := fderiv ℝ f (a,b) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have ha : HasDerivAt (fun t : ℝ => (a,t)) (0,1) b :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h1 : L 1 = d :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq b ha rfl).unique hd
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro t ht
    have h : t • L 1 = 0 := by rw [← map_smul]; simpa using ht
    rw [h1] at h
    exact (smul_eq_zero.mp h).resolve_right hn
  have hL : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨_, hf.contDiffAt_implicitFunction hinf hL,
    hf.implicitFunction_apply_self hinf hL, ?_, ?_⟩
  · simpa only [hz] using hf.eventually_apply_implicitFunction hinf hL
  · simpa only [hz] using hf.eventually_apply_eq_iff_implicitFunction hinf hL

private abbrev Point := ℝ × ℝ
private abbrev Param := ℝ × State
private def vs (G : Gas) (x : State) : Point := (G.volumeAt x, entropy x)
private def P (G : Gas) (z : Point) : ℝ := G.p z.1 z.2

section Secants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def dv (f : ℝ × E → ℝ) (z : ℝ × E) := deriv (fun v => f (v,z.2)) z.1

private theorem smooth_dv {f : ℝ × E → ℝ} {z : ℝ × E} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dv f) z := by
  let F := fun (y : ℝ × E) (v : ℝ) => f (v,y.2)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z,z.1) :=
    hf.comp (z,z.1) (f := fun w : (ℝ × E) × ℝ => (w.2,w.1.2)) (by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ × E => fderiv ℝ (F y) y.1) z :=
    ContDiffAt.fderiv (f := F) (g := Prod.fst) hF contDiffAt_fst (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

omit [NormedSpace ℝ E] in
private theorem segment_mem {x : E} {r : ℝ} {q : ℝ × E} (hq : q ∈ ball (0,x) r)
    {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : (t * q.1,q.2) ∈ ball (0,x) r := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hq ⊢
  rw [abs_mul, abs_of_nonneg ht.1]
  exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hq.1, hq.2⟩

/-- Integrating a derivative with a smooth factor of order n gives a
smooth factor of order n+1, with its value on the diagonal. -/
theorem primitive_factor {x : E} {f g : ℝ × E → ℝ} (n : ℕ)
    (hg : ContDiffAt ℝ ∞ g (0,x))
    (hd : ∀ᶠ q in 𝓝 ((0 : ℝ),x),
      HasDerivAt (fun t => f (t,q.2)) (q.1 ^ n * g q) q.1) :
    ∃ k : ℝ × E → ℝ, ContDiffAt ℝ ∞ k (0,x) ∧ k (0,x) = g (0,x) / (n + 1 : ℝ) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),x), f q - f (0,q.2) = q.1 ^ (n+1) * k q := by
  let F := fun (q : ℝ × E) (t : ℝ) => t ^ n * g (t * q.1,q.2)
  refine ⟨fun q => ∫ t in (0 : ℝ)..1, F q t, ?_, ?_, ?_⟩
  · rw [contDiffAt_infty]
    intro m
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
      ((contDiffAt_infty.mp hg m).eventually (by simp))
    have hi : ContDiffOn ℝ (m : ℕ∞) F.uncurry
        (ball ((0 : ℝ),x) r ×ˢ uIcc (0 : ℝ) 1) := by
      intro w hw
      have hs : ContDiffAt ℝ (m : ℕ∞) g (w.2 * w.1.1,w.1.2) := h (segment_mem hw.1 hw.2)
      exact ((contDiffAt_snd.pow n).mul (hs.comp w
        ((contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd))).contDiffWithinAt
    exact (hi.parametric_intervalIntegral isOpen_ball).contDiffAt (ball_mem_nhds _ hr)
  · simp only [F, mul_zero, intervalIntegral.integral_mul_const]
    simp [div_eq_mul_inv, mul_comm]
  · have h1 : ContDiffAt ℝ 1 g (0,x) := hg.of_le (by simp)
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hd.and (h1.eventually (by simp)))
    filter_upwards [ball_mem_nhds ((0 : ℝ),x) hr] with q hq
    have hd' (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s => f (s * q.1,q.2)) (q.1 ^ (n+1) * F q t) t := by
      have hc := (h (segment_mem hq ht)).1.comp t ((hasDerivAt_id' t).mul_const q.1)
      simp only [one_mul, Function.comp_def, mul_pow] at hc
      convert hc using 1
      unfold F
      ring
    have hi : ContinuousOn (fun t => q.1 ^ (n+1) * F q t) (uIcc (0 : ℝ) 1) := by
      intro t ht
      have hc : ContinuousAt g (t * q.1,q.2) := (h (segment_mem hq ht)).2.continuousAt
      exact (continuousAt_const.mul ((continuousAt_id.pow n).mul
        (hc.comp (f := fun s : ℝ => (s * q.1,q.2)) (by fun_prop)))).continuousWithinAt
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi.intervalIntegrable]
    simp

/-- Smooth division by the first coordinate, including its zero set. -/
theorem smooth_secant {x : E} {f : ℝ × E → ℝ} (hf : ContDiffAt ℝ ∞ f (0,x)) :
    ∃ k : ℝ × E → ℝ, ContDiffAt ℝ ∞ k (0,x) ∧
      k (0,x) = deriv (fun t => f (t,x)) 0 ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),x), f q - f (0,q.2) = q.1 * k q := by
  have h1 : ContDiffAt ℝ 1 f (0,x) := hf.of_le (by simp)
  have hd : ∀ᶠ q in 𝓝 ((0 : ℝ),x),
      HasDerivAt (fun t => f (t,q.2)) (q.1 ^ 0 * dv f q) q.1 := by
    filter_upwards [h1.eventually (by simp)] with q hq
    rw [pow_zero, one_mul]
    exact (hq.differentiableAt_one.comp q.1 (f := fun t : ℝ => (t,q.2)) (by fun_prop)).hasDerivAt
  simpa [dv] using primitive_factor 0 (smooth_dv hf) hd

end Secants

private theorem smooth_energy (gas : G.Regular base) : ContDiffAt ℝ ∞ G.energy (vs G base) := by
  obtain ⟨_, ho, ha, he, _⟩ := gas.localLaw
  exact he.contDiffAt (ho.mem_nhds ha)

private theorem smooth_pressure (gas : G.Regular base) : ContDiffAt ℝ ∞ (P G) (vs G base) :=
  (smooth_dv (smooth_energy gas)).neg

private theorem smooth_vs (gas : G.Regular base) : ContDiffAt ℝ ∞ (vs G) base :=
  (gas.vol_smooth.comp base contDiffAt_snd).prodMk contDiffAt_snd.snd

private theorem eos (gas : G.Regular base) :
    ∀ᶠ x in 𝓝 base, G.p (G.volumeAt x) (entropy x) = pressure x := by
  obtain ⟨_, _, _, _, _, _, h⟩ := gas.localLaw
  exact (continuousAt_snd.tendsto.eventually h).mono fun _ hx => hx.2.2

/-- The supplied pressure chart is also a left inverse near the reference volume. -/
theorem volume_pressure (gas : G.Regular base) :
    ∀ᶠ z in 𝓝 (G.volumeAt base, entropy base), G.vol (G.p z.1 z.2,z.2) = z.1 := by
  obtain ⟨_, _, ha, _, _, hsign, hinv⟩ := gas.localLaw
  let a := vs G base
  let f := fun q : Point × ℝ => G.p q.2 q.1.2 - q.1.1
  have hf : ContDiffAt ℝ ∞ f (base.2,a.1) :=
    ((smooth_pressure gas).comp (base.2,a.1) (f := fun q : Point × ℝ => (q.2,q.1.2))
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)).sub contDiffAt_fst.fst
  have hn : dv (P G) a < 0 := (hsign a ha).2.1
  have hd : HasDerivAt (fun v => f (base.2,v)) (dv (P G) a) a.1 :=
    (differentiableAt_of_deriv_ne_zero
      (f := fun v => G.p v a.2) hn.ne).hasDerivAt.sub_const (pressure base)
  have h0 : P G a = pressure base := hinv.self_of_nhds.2.2
  obtain ⟨g, _, _, _, hu⟩ := implicit_scalar hf (sub_eq_zero.mpr h0) hd hn.ne
  have hg : G.vol =ᶠ[𝓝 base.2] g := by
    filter_upwards [hinv, (tendsto_id.prodMk_nhds gas.chart.tendsto).eventually hu] with y hy hv
    exact (hv.mp (sub_eq_zero.mpr hy.2.2)).symm
  have ht : Tendsto (fun z => (P G z,z.2)) (𝓝 a) (𝓝 base.2) := by
    have he : (P G a,a.2) = base.2 := Prod.ext h0 rfl
    rw [← he]
    exact (smooth_pressure gas).continuousAt.tendsto.prodMk_nhds continuousAt_snd.tendsto
  filter_upwards [ht.eventually hg, (ht.prodMk_nhds continuousAt_fst.tendsto).eventually hu]
    with z hz hz' using hz.trans (hz'.mp (sub_self _))

/-- Energy jump after eliminating the speed. The two scalar coordinates
are the volume increment and the entropy increment from the given state. -/
def residual (G : Gas) (q : (ℝ × State) × ℝ) : ℝ :=
  let x := q.1.2
  let y := (G.volumeAt x + q.1.1, entropy x + q.2)
  G.energy y - G.energy (G.volumeAt x, entropy x) +
    (pressure x + G.p y.1 y.2) * q.1.1 / 2

private theorem smooth_residual (gas : G.Regular base) :
    ContDiffAt ℝ ∞ (residual G) (((0 : ℝ),base),0) := by
  let a := (((0 : ℝ),base),(0 : ℝ))
  let y := fun q : Param × ℝ => (G.volumeAt q.1.2 + q.1.1, entropy q.1.2 + q.2)
  have hx : ContDiffAt ℝ ∞ (fun q : Param × ℝ => vs G q.1.2) a :=
    (smooth_vs gas).comp a contDiffAt_fst.snd
  have hy : ContDiffAt ℝ ∞ y a :=
    (hx.fst.add contDiffAt_fst.fst).prodMk (hx.snd.add contDiffAt_snd)
  have he : y a = vs G base := by simp [a, y, vs]
  have hE : ContDiffAt ℝ ∞ G.energy (y a) := he.symm ▸ smooth_energy gas
  have hP : ContDiffAt ℝ ∞ (P G) (y a) := he.symm ▸ smooth_pressure gas
  exact ((hE.comp a hy).sub ((smooth_energy gas).comp a hx)).add
    (((contDiffAt_fst.snd.snd.fst.add (hP.comp a hy)).mul contDiffAt_fst.fst).div_const 2)

private theorem entropy_axis (gas : G.Regular base) :
    HasDerivAt (fun s => residual G ((0,base),s))
      (deriv (fun s => G.energy (G.volumeAt base,s)) (entropy base)) 0 := by
  obtain ⟨_, _, ha, _, _, hsign, _⟩ := gas.localLaw
  have ht := (hsign _ ha).1
  have hd := (differentiableAt_of_deriv_ne_zero ht.ne').hasDerivAt
  have hc := hd.comp_of_eq (0 : ℝ) (show HasDerivAt (fun t => entropy base + t) 1 0 by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (entropy base)) (by simp)
  simpa [residual, vs, Function.comp_def] using hc.sub_const (G.energy (vs G base))

/-- The small entropy jump is smooth in the volume jump and the upstream
state, and is the unique small solution of the energy equation. -/
theorem implicit_entropy (gas : G.Regular base) :
    ∃ S : ℝ × State → ℝ, ContDiffAt ℝ ∞ S (0,base) ∧ S (0,base) = 0 ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ),base), residual G (q,S q) = 0) ∧
      ∀ᶠ q in 𝓝 (((0 : ℝ),base),(0 : ℝ)), residual G q = 0 ↔ S q.1 = q.2 := by
  obtain ⟨_, _, ha, _, _, hsign, _⟩ := gas.localLaw
  exact implicit_scalar (smooth_residual gas) (by simp [residual]) (entropy_axis gas)
    (hsign _ ha).1.ne'

private def path (G : Gas) (q : Param) : Point :=
  (G.volumeAt q.2 + q.1, entropy q.2)

private theorem smooth_path (gas : G.Regular base) {f : Point → ℝ}
    (hf : ContDiffAt ℝ ∞ f (vs G base)) :
    ContDiffAt ℝ ∞ (fun q => f (path G q)) (0,base) := by
  have hx : ContDiffAt ℝ ∞ (fun q : Param => vs G q.2) (0,base) :=
    (smooth_vs gas).comp ((0 : ℝ),base) contDiffAt_snd
  have hp : ContDiffAt ℝ ∞ (path G) (0,base) := (hx.fst.add contDiffAt_fst).prodMk hx.snd
  have he : path G (0,base) = vs G base := by simp [path, vs]
  exact (show ContDiffAt ℝ ∞ f (path G (0,base)) from he.symm ▸ hf).comp _ hp

private theorem deriv_path (gas : G.Regular base) {f : Point → ℝ}
    (hf : ContDiffAt ℝ ∞ f (vs G base)) :
    ∀ᶠ q in 𝓝 ((0 : ℝ),base),
      HasDerivAt (fun t => f (path G (t,q.2))) (dv f (path G q)) q.1 := by
  have hx : ContinuousAt (fun q : Param => vs G q.2) (0,base) :=
    (smooth_vs gas).continuousAt.comp_of_eq (continuousAt_snd (p := ((0 : ℝ),base))) rfl
  have hp : ContinuousAt (path G) (0,base) := (hx.fst.add continuousAt_fst).prodMk hx.snd
  have h1 : ContDiffAt ℝ 1 f (path G (0,base)) := by
    simpa [path, vs] using (show ContDiffAt ℝ 1 f (vs G base) from hf.of_le (by simp))
  filter_upwards [hp.tendsto.eventually (h1.eventually (by simp))] with q hq
  have h : DifferentiableAt ℝ (fun t => f (t,entropy q.2)) (G.volumeAt q.2 + q.1) :=
    hq.differentiableAt_one.comp _ (f := fun t : ℝ => (t,entropy q.2)) (by fun_prop)
  simpa [path, dv, Function.comp_def] using
    h.hasDerivAt.comp q.1 ((hasDerivAt_id' q.1).const_add (G.volumeAt q.2))

/-- The isentropic residual has second derivative d pᵥᵥ / 2 at volume
increment d. Integrating twice keeps the coefficient jointly smooth. -/
theorem trapezoid_factor (gas : G.Regular base) :
    ∃ k : ℝ × State → ℝ, ContDiffAt ℝ ∞ k (0,base) ∧
      k (0,base) = deriv (deriv (fun v => G.p v (entropy base))) (G.volumeAt base) / 12 ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),base), residual G (q,0) = q.1 ^ 3 * k q := by
  let J := fun q : Param =>
    (pressure q.2 - P G (path G q) + q.1 * dv (P G) (path G q)) / 2
  let K := fun q : Param => dv (dv (P G)) (path G q) / 2
  have hp := smooth_pressure gas
  have hd := deriv_path gas hp
  have hK : ContDiffAt ℝ ∞ K (0,base) :=
    (smooth_path gas (smooth_dv (smooth_dv hp))).div_const _
  have hJ : ∀ᶠ q in 𝓝 ((0 : ℝ),base),
      HasDerivAt (fun t => J (t,q.2)) (q.1 ^ 1 * K q) q.1 := by
    filter_upwards [hd, deriv_path gas (smooth_dv hp)] with q hq hq'
    have h := ((hq.const_sub (pressure q.2)).add ((hasDerivAt_id' q.1).mul hq')).div_const 2
    convert h using 1
    unfold K
    ring
  obtain ⟨B,hB,hB0,hB'⟩ := primitive_factor 1 hK hJ
  have hr : ∀ᶠ q in 𝓝 ((0 : ℝ),base),
      HasDerivAt (fun t => residual G ((t,q.2),0)) (q.1 ^ 2 * B q) q.1 := by
    filter_upwards [hd, deriv_path gas (smooth_energy gas), hB',
      continuousAt_snd.tendsto.eventually (eos gas)] with q hq he hb hx
    have hz : J (0,q.2) = 0 := by simp [J, P, path, hx]
    rw [hz, sub_zero] at hb
    rw [← hb]
    have h := (he.sub_const (G.energy (vs G q.2))).add
      (((hq.const_add (pressure q.2)).mul (hasDerivAt_id' q.1)).div_const 2)
    simp only [residual, add_zero]
    convert h using 1
    · rfl
    unfold J P Gas.p dv
    ring
  obtain ⟨k,hk,hk0,hk'⟩ := primitive_factor (f := fun q => residual G (q,0)) 2 hB hr
  refine ⟨k,hk,?_,?_⟩
  · rw [hk0, hB0]
    simp only [K, dv, P, path, add_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  · filter_upwards [hk'] with q hq
    simpa [residual] using hq

/-- The implicit entropy jump is a cube times a smooth coefficient.
The coefficient is negative at the base, so compression increases entropy. -/
theorem entropy_factor (gas : G.Regular base) :
    ∃ k : ℝ × State → ℝ, ContDiffAt ℝ ∞ k (0,base) ∧
      k (0,base) = -deriv (deriv (fun v => G.p v (entropy base))) (G.volumeAt base) /
        (12 * deriv (fun s => G.energy (G.volumeAt base,s)) (entropy base)) ∧
      k (0,base) < 0 ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ),base), residual G (q,q.1 ^ 3 * k q) = 0) ∧
      ∀ᶠ q in 𝓝 (((0 : ℝ),base),(0 : ℝ)),
        residual G q = 0 ↔ q.1.1 ^ 3 * k q.1 = q.2 := by
  obtain ⟨S,hS,hS0,hr,hu⟩ := implicit_entropy gas
  obtain ⟨B,hB,hB0,hb⟩ := trapezoid_factor gas
  let a := ((0 : ℝ),base)
  let f := fun w : ℝ × Param => residual G (w.2,w.1)
  have hf : ContDiffAt ℝ ∞ f (0,a) :=
    (smooth_residual gas).comp ((0 : ℝ),a) (contDiffAt_snd.prodMk contDiffAt_fst)
  obtain ⟨A,hA,hA0,ha⟩ := smooth_secant hf
  let H := fun q => A (S q,q)
  have he : (S a,a) = ((0 : ℝ),a) := Prod.ext hS0 rfl
  have hH : ContDiffAt ℝ ∞ H a :=
    (show ContDiffAt ℝ ∞ A (S a,a) from he.symm ▸ hA).comp a
      (f := fun q => (S q,q)) (hS.prodMk contDiffAt_id)
  have hH0 : H a = deriv (fun s => G.energy (G.volumeAt base,s)) (entropy base) := by
    unfold H
    rw [he, hA0]
    exact (entropy_axis gas).deriv
  obtain ⟨_, _, ha', _, _, hsign, _⟩ := gas.localLaw
  have hpos : 0 < H a := hH0.symm ▸ (hsign _ ha').1
  have hs : Tendsto (fun q => (S q,q)) (𝓝 a) (𝓝 ((0 : ℝ),a)) := by
    rw [← he]
    exact hS.continuousAt.tendsto.prodMk_nhds tendsto_id
  let k := fun q => -B q / H q
  have hk : ∀ᶠ q in 𝓝 a, q.1 ^ 3 * k q = S q := by
    filter_upwards [hs.eventually ha, hr, hb, hH.continuousAt.eventually (lt_mem_nhds hpos)]
      with q hq hq' hq'' hp
    change residual G (q,S q) - residual G (q,0) = S q * H q at hq
    rw [hq', hq'', zero_sub] at hq
    unfold k
    rw [← mul_div_assoc, div_eq_iff hp.ne', mul_neg, hq]
  refine ⟨k,hB.neg.div hH hpos.ne',?_,?_,?_,?_⟩
  · change -B a / H a = _
    rw [hH0, show B a = _ from hB0]
    ring
  · have hbpos : 0 < B a := by
      rw [show B a = _ from hB0]
      exact div_pos (hsign _ ha').2.2 (by norm_num)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hbpos) hpos
  · filter_upwards [hk,hr] with q hq hq' using by rw [hq, hq']
  · filter_upwards [hu, continuousAt_fst.tendsto.eventually hk] with q hq heq
    rw [heq, hq]

/-- In absolute coordinates, the downstream entropy is a smooth function
of the downstream volume and the upstream state. The cubic formula also
holds at zero volume jump and has a strictly negative smooth coefficient. -/
theorem entropy_of_volume (gas : G.Regular base) :
    ∃ S K : ℝ × State → ℝ,
      ContDiffAt ℝ ∞ S (G.volumeAt base,base) ∧
      ContDiffAt ℝ ∞ K (G.volumeAt base,base) ∧
      (∀ᶠ q in 𝓝 (G.volumeAt base,base), K q < 0 ∧
        S q = entropy q.2 + (q.1 - G.volumeAt q.2) ^ 3 * K q ∧
        G.energy (q.1,S q) - G.energy (G.volumeAt q.2,entropy q.2) +
          (pressure q.2 + G.p q.1 (S q)) * (q.1 - G.volumeAt q.2) / 2 = 0) ∧
      ∀ᶠ w in 𝓝 ((G.volumeAt base,base),entropy base),
        G.energy (w.1.1,w.2) - G.energy (G.volumeAt w.1.2,entropy w.1.2) +
          (pressure w.1.2 + G.p w.1.1 w.2) * (w.1.1 - G.volumeAt w.1.2) / 2 = 0 ↔
        S w.1 = w.2 := by
  obtain ⟨k,hk,_,hk0,hr,hu⟩ := entropy_factor gas
  let a := (G.volumeAt base,base)
  let D := fun q : Param => (q.1 - G.volumeAt q.2,q.2)
  have hx := (smooth_vs gas).comp a contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ D a := (contDiffAt_fst.sub hx.fst).prodMk contDiffAt_snd
  have hd0 : D a = (0,base) := by simp [a, D]
  have ht : Tendsto D (𝓝 a) (𝓝 (0,base)) := by rw [← hd0]; exact hd.continuousAt
  have hK := (show ContDiffAt ℝ ∞ k (D a) from hd0.symm ▸ hk).comp a hd
  let S := fun q : Param => entropy q.2 + (D q).1 ^ 3 * k (D q)
  refine ⟨S,k ∘ D,hx.snd.add ((hd.fst.pow 3).mul hK),hK,?_,?_⟩
  · filter_upwards [ht.eventually (hk.continuousAt.eventually (gt_mem_nhds hk0)),
      ht.eventually hr] with q hq hq'
    exact ⟨hq,rfl,by simpa [S, residual, D] using hq'⟩
  · have hs : Tendsto (fun w : Param × ℝ => (D w.1,w.2 - entropy w.1.2))
        (𝓝 (a,entropy base)) (𝓝 (((0 : ℝ),base),(0 : ℝ))) := by
      have h := continuousAt_fst (p := (a,entropy base))
      have h' := continuousAt_snd (p := (a,entropy base))
      simpa [a, entropy] using (ht.comp h.tendsto).prodMk_nhds
        (h'.tendsto.sub h.snd.snd.snd.tendsto)
    filter_upwards [hs.eventually hu] with w hw
    simpa [residual, D, S, eq_sub_iff_add_eq', add_comm] using hw

private def endpoint (G : Gas) (k : Param → ℝ) (q : Param) : Point :=
  (G.volumeAt q.2 + q.1, entropy q.2 + q.1 ^ 3 * k q)

private theorem smooth_endpoint (gas : G.Regular base) {k : Param → ℝ}
    (hk : ContDiffAt ℝ ∞ k (0,base)) :
    ContDiffAt ℝ ∞ (endpoint G k) (0,base) := by
  have hx := (smooth_vs gas).comp ((0 : ℝ),base) contDiffAt_snd
  exact (hx.fst.add contDiffAt_fst).prodMk (hx.snd.add ((contDiffAt_fst.pow 3).mul hk))

private theorem pressure_tangent (gas : G.Regular base) {k : Param → ℝ}
    (hk : ContDiffAt ℝ ∞ k (0,base)) :
    deriv (fun t => P G (endpoint G k (t,base))) 0 = dv (P G) (vs G base) := by
  have hk' : DifferentiableAt ℝ (fun t => k (t,base)) 0 :=
    (hk.differentiableAt (by simp)).comp 0 (f := fun t : ℝ => (t,base)) (by fun_prop)
  have h : HasDerivAt (fun t => endpoint G k (t,base)) (1,0) 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    simpa [endpoint, Pi.mul_def] using
      (ht.const_add (G.volumeAt base)).prodMk
        (((ht.pow 3).mul hk'.hasDerivAt).const_add (entropy base))
  have hp := ((smooth_pressure gas).differentiableAt (by simp)).hasFDerivAt
  have hv : HasDerivAt (fun t => (t,entropy base)) (1,0) (G.volumeAt base) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (hp.comp_hasDerivAt_of_eq 0 h (by simp [endpoint, vs])).deriv.trans
    (hp.comp_hasDerivAt_of_eq _ hv rfl).deriv.symm

/-- The square root of the negative pressure secant extends smoothly
through zero volume change, where it equals the sound speed. -/
private theorem speed_volume (gas : G.Regular base) {k : Param → ℝ}
    (hk : ContDiffAt ℝ ∞ k (0,base)) :
    ∃ c : Param → ℝ, ContDiffAt ℝ ∞ c (0,base) ∧ c (0,base) = G.soundSpeed base ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),base),
        P G (endpoint G k q) = pressure q.2 - q.1 * c q ^ 2 := by
  have hp : ContDiffAt ℝ ∞ (P G) (endpoint G k (0,base)) := by
    simpa [endpoint, vs] using smooth_pressure gas
  obtain ⟨D,hD,hD0,h⟩ := smooth_secant (hp.comp _ (smooth_endpoint gas hk))
  have he : D (0,base) = dv (P G) (vs G base) := hD0.trans (pressure_tangent gas hk)
  obtain ⟨_, _, ha, _, _, hsign, _⟩ := gas.localLaw
  have hd : 0 < -D (0,base) := neg_pos.mpr (he.trans_lt (hsign _ ha).2.1)
  refine ⟨fun q => Real.sqrt (-D q),hD.neg.sqrt hd.ne',?_,?_⟩
  · exact congrArg (fun t : ℝ => Real.sqrt (-t)) he
  · filter_upwards [h, hD.neg.continuousAt.eventually (lt_mem_nhds hd),
      continuousAt_snd.tendsto.eventually (eos gas)] with q hq hn hx
    have hz : P G (endpoint G k (0,q.2)) = pressure q.2 := by simp [P, endpoint, hx]
    simp only [Function.comp_apply, hz] at hq
    rw [Real.sq_sqrt hn.le, mul_neg, sub_neg_eq_add]
    exact (sub_eq_iff_eq_add'.mp hq)

/-- Invert d ↦ d c(d,x) jointly with the upstream state x. -/
private theorem velocity_param (gas : G.Regular base) {c : Param → ℝ}
    (hc : ContDiffAt ℝ ∞ c (0,base)) (hc0 : c (0,base) = G.soundSpeed base) :
    ∃ d : Param → ℝ, ContDiffAt ℝ ∞ d (0,base) ∧ d (0,base) = 0 ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),base), d q * c (d q,q.2) = q.1 := by
  let f := fun w : Param × ℝ => w.2 * c (w.2,w.1.2) - w.1.1
  have hf : ContDiffAt ℝ ∞ f (((0 : ℝ),base),0) :=
    (contDiffAt_snd.mul (hc.comp (((0 : ℝ),base),(0 : ℝ))
      (contDiffAt_snd.prodMk contDiffAt_fst.snd))).sub contDiffAt_fst.fst
  have h : DifferentiableAt ℝ (fun t => c (t,base)) 0 :=
    (hc.differentiableAt (by simp)).comp 0 (f := fun t : ℝ => (t,base)) (by fun_prop)
  have hd : HasDerivAt (fun t => f ((0,base),t)) (G.soundSpeed base) 0 := by
    simpa [f, hc0, Pi.mul_def] using (hasDerivAt_id' (0 : ℝ)).mul h.hasDerivAt
  obtain ⟨d,hD,hD0,hr,_⟩ := implicit_scalar hf (by simp [f]) hd gas.soundSpeed_pos.ne'
  exact ⟨d,hD,hD0,hr.mono fun _ hq => sub_eq_zero.mp hq⟩

open EntropyProduction

private theorem rh_of_energy {x y : State} {s : ℝ}
    (hm : s * (G.volumeAt y - G.volumeAt x) = velocity x - velocity y)
    (hp : s * (velocity y - velocity x) = pressure y - pressure x)
    (he : G.energy (G.volumeAt y,entropy y) - G.energy (G.volumeAt x,entropy x) +
      (pressure x + pressure y) * (G.volumeAt y - G.volumeAt x) / 2 = 0) :
    RankineHugoniot G x y s := by
  refine ⟨hm,hp,?_⟩
  unfold Gas.energyAt
  linear_combination s * he + (velocity y + velocity x) / 2 * hp -
    (pressure x + pressure y) / 2 * hm

private theorem both_rh {x : State} {σ d c S : ℝ} (hd : d * c = σ)
    (hv : G.vol (pressure x - σ * c, entropy x + S) = G.volumeAt x + d)
    (hp : G.p (G.volumeAt x + d) (entropy x + S) = pressure x - σ * c)
    (hr : residual G ((d,x),S) = 0) :
    RankineHugoniot G x (velocity x + σ, pressure x - σ * c, entropy x + S) (-c) ∧
    RankineHugoniot G (velocity x - σ, pressure x - σ * c, entropy x + S) x c := by
  simp only [residual, hp] at hr
  have hy (u : ℝ) : G.volumeAt (u,pressure x - σ * c, entropy x + S) = G.volumeAt x + d := hv
  constructor
  · apply rh_of_energy
    · rw [hy]
      change -c * (G.volumeAt x + d - G.volumeAt x) = velocity x - (velocity x + σ)
      linear_combination -hd
    · change -c * (velocity x + σ - velocity x) = pressure x - σ * c - pressure x
      ring
    · rw [hy, add_sub_cancel_left]
      exact hr
  · apply rh_of_energy
    · rw [hy]
      change c * (G.volumeAt x - (G.volumeAt x + d)) = velocity x - σ - velocity x
      linear_combination -hd
    · change c * (velocity x - (velocity x - σ)) = pressure x - (pressure x - σ * c)
      ring
    · rw [hy]
      change G.energy (G.volumeAt x,entropy x) - G.energy (G.volumeAt x + d,entropy x + S) +
        (pressure x - σ * c + pressure x) * (G.volumeAt x - (G.volumeAt x + d)) / 2 = 0
      linear_combination -hr

/-- Smooth continuations of the forward z and backward w shock branches.
For negative velocity jump the entropy increases from the upstream state
in each family. The speed magnitude and the cubic coefficient are shared. -/
theorem velocity_branches (gas : G.Regular base) :
    ∃ c K : ℝ × State → ℝ,
      ContDiffAt ℝ ∞ c (0,base) ∧ ContDiffAt ℝ ∞ K (0,base) ∧
      c (0,base) = G.soundSpeed base ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),base), 0 < c q ∧ 0 < K q ∧
        RankineHugoniot G q.2
          (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q)
          (-c q) ∧
        RankineHugoniot G
          (velocity q.2 - q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q)
          q.2 (c q) := by
  obtain ⟨k,hk,_,hk0,hr,_⟩ := entropy_factor gas
  obtain ⟨b,hb,hb0,hp⟩ := speed_volume gas hk
  obtain ⟨d,hd,hd0,hm⟩ := velocity_param gas hb hb0
  let a := ((0 : ℝ),base)
  let D := fun q : Param => (d q,q.2)
  let c := fun q => b (D q)
  let K := fun q => -k (D q) / c q ^ 3
  have hD : ContDiffAt ℝ ∞ D a := hd.prodMk contDiffAt_snd
  have hD0 : D a = a := Prod.ext hd0 rfl
  have ht : Tendsto D (𝓝 a) (𝓝 a) := by simpa only [hD0] using hD.continuousAt.tendsto
  have hc : ContDiffAt ℝ ∞ c a :=
    (show ContDiffAt ℝ ∞ b (D a) from hD0.symm ▸ hb).comp a hD
  have hc0 : c a = G.soundSpeed base := (congrArg b hD0).trans hb0
  have hcpos := hc0.symm ▸ gas.soundSpeed_pos
  have hK : ContDiffAt ℝ ∞ K a :=
    ((show ContDiffAt ℝ ∞ k (D a) from hD0.symm ▸ hk).comp a hD).neg.div
      (hc.pow 3) (pow_ne_zero _ hcpos.ne')
  have hKpos : 0 < K a := by
    unfold K
    rw [hD0]
    exact div_pos (neg_pos.mpr hk0) (pow_pos hcpos _)
  have hv : Tendsto (endpoint G k) (𝓝 a) (𝓝 (G.volumeAt base,entropy base)) := by
    simpa [endpoint, a] using (smooth_endpoint gas hk).continuousAt.tendsto
  refine ⟨c,K,hc,hK,hc0,?_⟩
  filter_upwards [hm, ht.eventually hr, ht.eventually hp,
    (hv.comp ht).eventually (volume_pressure gas), hc.continuousAt.eventually (lt_mem_nhds hcpos),
    hK.continuousAt.eventually (lt_mem_nhds hKpos)] with q hq he hp' hv' hcp hkp
  have hdc : d q * c q = q.1 := hq
  have hS : (-q.1) ^ 3 * K q = d q ^ 3 * k (D q) := by
    unfold K
    rw [← hdc]
    field_simp
  have hP : G.p (G.volumeAt q.2 + d q) (entropy q.2 + d q ^ 3 * k (D q)) =
      pressure q.2 - q.1 * c q := by
    change P G (endpoint G k (D q)) = _
    rw [hp']
    change pressure q.2 - d q * c q ^ 2 = _
    rw [← hdc]
    ring
  refine ⟨hcp,hkp,?_⟩
  rw [hS]
  apply both_rh hdc _ hP he
  rw [← hP]
  exact hv'

end ShockBranch

variable {G : Gas} {base : State}

/-- A regular gas supplies both negative RH branches of the local solver.
For positive strengths the pressure functions here are smooth extensions
of the shock pressures. No rarefaction identity is asserted. -/
theorem Gas.Regular.exists_hugoniotCurves (gas : G.Regular base) :
    ∃ a : LocalProfile.Curves G base, PhysicalTimes.HugoniotCurves a := by
  obtain ⟨c,K,hc,hK,hc0,h⟩ := ShockBranch.velocity_branches gas
  have hp : ContDiffAt ℝ 1 (fun q => q.1 * c q) (0,base) :=
    (contDiffAt_fst.mul hc).of_le (by simp)
  have hd : DifferentiableAt ℝ (fun t => c (t,base)) 0 :=
    (hc.differentiableAt (by simp)).comp 0 (f := fun t : ℝ => (t,base)) (by fun_prop)
  have ht : HasDerivAt (fun t => t * c (t,base)) (G.soundSpeed base) 0 := by
    simpa [Pi.mul_def, hc0] using (hasDerivAt_id' (0 : ℝ)).mul hd.hasDerivAt
  let z : LocalProfile.Curve base (-G.soundSpeed base) :=
    ⟨fun q => -(q.1 * c q), hp.neg, Eventually.of_forall (by simp), ht.neg, K, hK.continuousAt⟩
  let w : LocalProfile.Curve base (G.soundSpeed base) :=
    ⟨fun q => q.1 * c q, hp, Eventually.of_forall (by simp), ht, fun q => -K q,
      hK.continuousAt.neg⟩
  refine ⟨⟨z,w⟩,?_,?_⟩
  · filter_upwards [h] with q hq
    intro hs
    refine ⟨-c q,neg_neg_of_pos hq.1,?_⟩
    simpa [PhysicalTimes.zEnd, z, LocalProfile.Curve.ds, Interaction.shock,
      max_eq_left (neg_nonneg.mpr hs.le), sub_eq_add_neg] using hq.2.2.1
  · filter_upwards [h] with q hq
    intro hs
    refine ⟨c q,hq.1,?_⟩
    simpa [PhysicalTimes.wStart, w, LocalProfile.Curve.ds, Interaction.shock,
      max_eq_left (neg_nonneg.mpr hs.le)] using hq.2.2.2

/-- Local solver estimates and jump classification from the gas law alone. -/
theorem Gas.Regular.exists_hugoniotSolver (gas : G.Regular base) :
    ∃ (a : LocalProfile.Curves G base) (R : RiemannSolver),
      PhysicalTimes.HugoniotCurves a ∧ a.Solves R ∧
      ∃ r > 0, ∃ c C B J M d, PhysicalTimes.Local G R (closedBall base r) c C B J M d ∧
        1 ≤ J ∧ 0 < M ∧ 1 ≤ d := by
  obtain ⟨a,ha⟩ := gas.exists_hugoniotCurves
  obtain ⟨R,hR⟩ := a.exists_solver gas
  exact ⟨a,R,ha,hR,ha.localEstimates gas hR⟩

end PeriodicEuler
end
end
