-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShockBranch
public import PeriodicEuler.RarePressure

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # Physical pressure jumps in velocity coordinates

At every nearby state the mass equation fixes the zero-strength shock
speed. Subtracting the rarefaction branch then leaves a pressure correction
with a double zero, which can be restricted to shocks while retaining C¹. -/

namespace WaveSplice

open Interaction

private theorem shock_sq_deriv (t : ℝ) :
    HasDerivAt (fun s => shock s ^ 2) (-2 * shock t) t := by
  have hl (x : ℝ) (hx : x ≤ 0) :
      HasDerivWithinAt (fun s => shock s ^ 2) (-2 * shock x) (Iic 0) x := by
    have h : HasDerivAt (fun s => s ^ 2) (-2 * shock x) x := by
      simpa [Pi.pow_def, shock, max_eq_left (neg_nonneg.mpr hx)] using (hasDerivAt_id' x).pow 2
    exact h.hasDerivWithinAt.congr_of_mem
      (fun s hs => by simp [shock, max_eq_left (neg_nonneg.mpr hs)]) hx
  have hr (x : ℝ) (hx : 0 ≤ x) :
      HasDerivWithinAt (fun s => shock s ^ 2) (-2 * shock x) (Ici 0) x := by
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-2 * shock x) x := by
      simpa [shock, max_eq_right (neg_nonpos.mpr hx)] using hasDerivAt_const x (0 : ℝ)
    exact h.hasDerivWithinAt.congr_of_mem
      (fun s hs => by simp [shock, max_eq_right (neg_nonpos.mpr hs)]) hx
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hl t ht.le).hasDerivAt (Iic_mem_nhds ht)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
      (hl 0 le_rfl).union (hr 0 le_rfl)
  · exact (hr t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem shock_sq_contDiff : ContDiff ℝ 1 (fun s => shock s ^ 2) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (shock_sq_deriv t).differentiableAt, ?_⟩
  rw [show deriv (fun s => shock s ^ 2) = fun t => -2 * shock t from
    funext fun t => (shock_sq_deriv t).deriv]
  unfold shock
  fun_prop

section Splice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {b c : ℝ × E → ℝ}

/-- The pressure drop in the direction away from the prescribed state.
Use the shock factor c for compression and the rarefaction factor b otherwise. -/
def drop (b c : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  q.1 * (if q.1 < 0 then c q else b q)

/-- The factors need agree only along the zero-strength slice near x. -/
theorem drop_regular (hb : ContDiffAt ℝ ∞ b (0,x)) (hc : ContDiffAt ℝ ∞ c (0,x))
    (h0 : ∀ᶠ y in 𝓝 x, c (0,y) = b (0,y)) :
    ContDiffAt ℝ 1 (drop b c) (0,x) ∧
      HasDerivAt (fun t => drop b c (t,x)) (b (0,x)) 0 := by
  obtain ⟨k,hk,_,hsec⟩ := ShockBranch.smooth_secant (hc.sub hb)
  let F := fun q : ℝ × E => q.1 * b q + shock q.1 ^ 2 * k q
  have he : drop b c =ᶠ[𝓝 ((0 : ℝ),x)] F := by
    filter_upwards [hsec, continuousAt_snd.tendsto.eventually h0] with q hq hz
    change c q - b q - (c (0,q.2) - b (0,q.2)) = q.1 * k q at hq
    rw [hz, sub_self, sub_zero] at hq
    by_cases ht : q.1 < 0
    · simp only [drop, ht, ite_true, F, shock, max_eq_left (neg_nonneg.mpr ht.le), neg_sq]
      linear_combination q.1 * hq
    · simp [drop, ht, F, shock, max_eq_right (neg_nonpos.mpr (le_of_not_gt ht))]
  have hs : ContDiffAt ℝ 1 (fun q : ℝ × E => shock q.1 ^ 2) (0,x) :=
    shock_sq_contDiff.contDiffAt.comp ((0 : ℝ),x) contDiffAt_fst
  have hF : ContDiffAt ℝ 1 F (0,x) :=
    ((contDiffAt_fst.mul hb).of_le (by simp)).add (hs.mul (hk.of_le (by simp)))
  refine ⟨hF.congr_of_eventuallyEq he, ?_⟩
  have ht : Tendsto (fun t : ℝ => (t,x)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hd {f : ℝ × E → ℝ} (hf : ContDiffAt ℝ ∞ f (0,x)) :
      DifferentiableAt ℝ (fun t => f (t,x)) 0 :=
    (hf.differentiableAt (by simp)).comp 0 (f := fun t : ℝ => (t,x)) (by fun_prop)
  have h : HasDerivAt (fun t => F (t,x)) (b (0,x)) 0 := by
    simpa [F, Pi.mul_def, Pi.add_def, shock] using
      ((hasDerivAt_id' (0 : ℝ)).mul (hd hb).hasDerivAt).add
        ((shock_sq_deriv 0).mul (hd hk).hasDerivAt)
  exact h.congr_of_eventuallyEq (ht.eventually he)

end Splice

variable {G : Gas} {base x : State}

open EntropyProduction

/-- At fixed entropy the pressure coordinate has volume derivative pᵥ,
so the pressure direction of the volume chart has derivative 1 / pᵥ. -/
private theorem volume_direction (gas : G.Regular x) :
    fderiv ℝ G.vol x.2 (1,0) =
      (deriv (fun v => G.p v (entropy x)) (G.volumeAt x))⁻¹ := by
  obtain ⟨_, _, ha, _, _, hsign, hinv⟩ := gas.localLaw
  let g := fun p => G.vol (p,entropy x)
  let f := fun v => G.p v (entropy x)
  have hp : deriv f (g (pressure x)) < 0 := (hsign _ ha).2.1
  have ht : HasDerivAt (fun p => (p,entropy x)) (1,0) (pressure x) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hi : ∀ᶠ p in 𝓝 (pressure x), f (g p) = p :=
    (ht.continuousAt.tendsto.eventually hinv).mono fun _ h => h.2.2
  have hd : HasDerivAt g (deriv f (g (pressure x)))⁻¹ (pressure x) :=
    HasDerivAt.of_local_left_inverse (gas.chart.comp (f := fun p => (p,entropy x))
      ht.continuousAt) (differentiableAt_of_deriv_ne_zero hp.ne).hasDerivAt hp.ne hi
  exact ((gas.vol_smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    _ ht rfl).unique hd

/-- Differentiate mass conservation at zero strength. The entropy
increment has zero derivative, leaving just the pressure direction. -/
private theorem speed_at_zero (gas : G.Regular x) {c K : ℝ → ℝ}
    (hc : DifferentiableAt ℝ c 0) (hK : DifferentiableAt ℝ K 0) (hp : 0 < c 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), RankineHugoniot G x
      (velocity x + t, pressure x - t * c t, entropy x + (-t) ^ 3 * K t) (-c t)) :
    c 0 = G.soundSpeed x := by
  let y := fun t : ℝ => (pressure x - t * c t, entropy x + (-t) ^ 3 * K t)
  have hy : HasDerivAt y (-c 0,0) 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    simpa [y, Pi.mul_def, Pi.pow_def, Pi.neg_def] using
      ((ht.mul hc.hasDerivAt).const_sub (pressure x)).prodMk
        (((ht.neg.pow 3).mul hK.hasDerivAt).const_add (entropy x))
  have hy0 : y 0 = x.2 := by simp [y, pressure, entropy]
  let d := deriv (fun v => G.p v (entropy x)) (G.volumeAt x)
  have hv : HasDerivAt (fun t => G.vol (y t)) (-c 0 * d⁻¹) 0 := by
    have hd := (gas.vol_smooth.differentiableAt (by simp)).hasFDerivAt
    refine (hd.comp_hasDerivAt_of_eq 0 hy hy0.symm).congr_deriv ?_
    rw [show (-c 0,(0 : ℝ)) = -c 0 • ((1,0) : ℝ × ℝ) by simp, map_smul,
      volume_direction gas, smul_eq_mul]
  have hm : (fun t => c t * (G.vol (y t) - G.volumeAt x)) =ᶠ[𝓝 0] fun t => t := by
    filter_upwards [h] with t ht
    have ha : -c t * (G.vol (y t) - G.volumeAt x) = velocity x - (velocity x + t) := ht.mass
    linear_combination -ha
  have he := (hc.hasDerivAt.mul (hv.sub_const (G.volumeAt x))).unique
    ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hm)
  have hz : G.vol (y 0) = G.volumeAt x := congrArg G.vol hy0
  simp only [hz, sub_self, mul_zero, zero_add] at he
  have hn : d < 0 := by
    obtain ⟨_, _, ha, _, _, hsign, _⟩ := gas.localLaw
    exact (hsign _ ha).2.1
  change c 0 = Real.sqrt (-d)
  apply ((Real.sqrt_eq_iff_eq_sq (neg_nonneg.mpr hn.le) hp.le).mpr ?_).symm
  field_simp [hn.ne] at he
  linear_combination he

/-- Uniform zero-strength identity for a smooth extension of z shocks. -/
theorem shock_speed_zero (gas : G.Regular base) {c K : ℝ × State → ℝ}
    (hc : ContDiffAt ℝ ∞ c (0,base)) (hK : ContDiffAt ℝ ∞ K (0,base))
    (h : ∀ᶠ q in 𝓝 ((0 : ℝ),base), 0 < c q ∧ RankineHugoniot G q.2
      (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q) (-c q)) :
    ∀ᶠ x in 𝓝 base, c (0,x) = G.soundSpeed x := by
  have h1 : ContDiffAt ℝ 1 c (0,base) := hc.of_le (by simp)
  have h2 : ContDiffAt ℝ 1 K (0,base) := hK.of_le (by simp)
  have hz : Tendsto (fun x => ((0 : ℝ),x)) (𝓝 base) (𝓝 (0,base)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [gas.eventually_regular, hz.eventually (h1.eventually (by simp)),
    hz.eventually (h2.eventually (by simp)), hz.eventually h.eventually_nhds] with x hx hcx hKx hr
  have ht : DifferentiableAt ℝ (fun t : ℝ => (t,x)) 0 := by fun_prop
  exact speed_at_zero hx (hcx.differentiableAt_one.comp 0 ht)
    (hKx.differentiableAt_one.comp 0 ht) hr.self_of_nhds.1
    ((ht.continuousAt.tendsto.eventually hr).mono fun _ ht' => ht'.2)

end WaveSplice

variable {G : Gas} {base : State}

/-- The two physical curves in velocity coordinates. Negative strengths
satisfy Rankine–Hugoniot. For nonnegative strengths the entropy jumps
vanish by `LocalProfile.Curve.ds_rare` and the signed pressure integrals
are oriented from left to right, including on the backward w branch. -/
theorem Gas.Regular.exists_physical_curves_of_rare_pressure (gas : G.Regular base)
    (rare : ∃ b : ℝ × State → ℝ, ContDiffAt ℝ ∞ b (0,base) ∧
      (∀ᶠ x in 𝓝 base, b (0,x) = G.soundSpeed x) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base),
        (∫ p in pressure q.2..pressure q.2 - q.1 * b q,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1) :
    ∃ a : LocalProfile.Curves G base, PhysicalTimes.HugoniotCurves a ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 ≤ q.1 →
        (∫ p in pressure q.2..pressure q.2 + a.z.dp q,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 ∧
        (∫ p in pressure q.2 - a.w.dp q..pressure q.2,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = q.1 := by
  obtain ⟨b,hb,hb0,hr⟩ := rare
  obtain ⟨c,K,hc,hK,_,h⟩ := ShockBranch.velocity_branches gas
  have hc0 := WaveSplice.shock_speed_zero gas hc hK (h.mono fun _ hq => ⟨hq.1,hq.2.2.1⟩)
  obtain ⟨hd,ht⟩ := WaveSplice.drop_regular hb hc
    ((hc0.and hb0).mono fun _ hx => hx.1.trans hx.2.symm)
  rw [hb0.self_of_nhds] at ht
  let z : LocalProfile.Curve base (-G.soundSpeed base) :=
    ⟨fun q => -WaveSplice.drop b c q, hd.neg, Eventually.of_forall (by simp [WaveSplice.drop]),
      ht.neg, K, hK.continuousAt⟩
  let w : LocalProfile.Curve base (G.soundSpeed base) :=
    ⟨WaveSplice.drop b c, hd, Eventually.of_forall (by simp [WaveSplice.drop]),
      ht, fun q => -K q, hK.continuousAt.neg⟩
  refine ⟨⟨z,w⟩,⟨?_,?_⟩,?_⟩
  · filter_upwards [h] with q hq
    intro hs
    refine ⟨-c q,neg_neg_of_pos hq.1,?_⟩
    simpa [PhysicalTimes.zEnd, z, WaveSplice.drop, hs, LocalProfile.Curve.ds,
      Interaction.shock, max_eq_left (neg_nonneg.mpr hs.le), sub_eq_add_neg] using hq.2.2.1
  · filter_upwards [h] with q hq
    intro hs
    refine ⟨c q,hq.1,?_⟩
    simpa [PhysicalTimes.wStart, w, WaveSplice.drop, hs, LocalProfile.Curve.ds,
      Interaction.shock, max_eq_left (neg_nonneg.mpr hs.le)] using hq.2.2.2
  · filter_upwards [hr] with q hq
    intro hs
    constructor
    · simpa [z, WaveSplice.drop, not_lt.mpr hs, sub_eq_add_neg] using hq
    · rw [intervalIntegral.integral_symm]
      simp [w, WaveSplice.drop, not_lt.mpr hs, hq]

/-- A regular gas supplies joint C¹ pressure jumps for both acoustic families
with the exact shock and rarefaction laws on their respective branches. -/
theorem Gas.Regular.exists_physical_curves (gas : G.Regular base) :
    ∃ a : LocalProfile.Curves G base, PhysicalTimes.HugoniotCurves a ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 ≤ q.1 →
        (∫ p in pressure q.2..pressure q.2 + a.z.dp q,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 ∧
        (∫ p in pressure q.2 - a.w.dp q..pressure q.2,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = q.1 :=
  gas.exists_physical_curves_of_rare_pressure gas.rare_pressure

end PeriodicEuler
end
end
