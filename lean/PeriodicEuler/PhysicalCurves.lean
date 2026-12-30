-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WaveSplice

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # Pressure derivatives of the physical wave curves

In the derivative of the spliced pressure drop the only nonsmooth term
needed is the shock magnitude. Treating it as an independent variable
gives a smooth expression to which we can apply a local Lipschitz bound. -/

namespace WaveSplice

open Interaction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem shock_sq_fderiv (q : ℝ × E) :
    HasFDerivAt (fun y : ℝ × E => shock y.1 ^ 2)
      ((-2 * shock q.1) • ContinuousLinearMap.fst ℝ ℝ E) q := by
  rcases lt_or_ge q.1 0 with h | h
  · have hd : HasFDerivAt (fun y : ℝ × E => y.1 ^ 2)
        ((-2 * shock q.1) • ContinuousLinearMap.fst ℝ ℝ E) q := by
      simpa [shock, max_eq_left (neg_nonneg.mpr h.le), two_smul, two_mul] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with y hy
    simp [shock, max_eq_left (neg_nonneg.mpr (le_of_lt hy))]
  · have hz : shock q.1 = 0 := max_eq_right (neg_nonpos.mpr h)
    have hm : IsLocalMin (fun y : ℝ × E => shock y.1 ^ 2) q := by
      exact Eventually.of_forall fun y => by simpa [hz] using sq_nonneg (shock y.1)
    have hd : ContDiffAt ℝ 1 (fun y : ℝ × E => shock y.1 ^ 2) q :=
      shock_sq_contDiff.contDiffAt.comp q contDiffAt_fst
    rw [hz, mul_zero, zero_smul, ← hm.fderiv_eq_zero]
    exact hd.differentiableAt_one.hasFDerivAt

/-- The pressure derivative is locally Lipschitz across the splice, and
its strength component along the entire zero slice is the common factor. -/
theorem drop_estimates {x : E} {b c : ℝ × E → ℝ}
    (hb : ContDiffAt ℝ ∞ b (0,x)) (hc : ContDiffAt ℝ ∞ c (0,x))
    (h0 : ∀ᶠ y in 𝓝 x, c (0,y) = b (0,y)) :
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun t => drop b c (t,y)) (b (0,y)) 0) ∧
    ∃ L : ℝ, ∀ᶠ p : (ℝ × E) × (ℝ × E) in 𝓝 ((0,x),(0,x)),
      ‖fderiv ℝ (drop b c) p.1 - fderiv ℝ (drop b c) p.2‖ ≤ L * ‖p.1 - p.2‖ := by
  obtain ⟨k,hk,_,hsec⟩ := ShockBranch.smooth_secant (hc.sub hb)
  have he : drop b c =ᶠ[𝓝 ((0 : ℝ),x)] fun q => q.1 * b q + shock q.1 ^ 2 * k q := by
    filter_upwards [hsec, continuousAt_snd.tendsto.eventually h0] with q hq hz
    change c q - b q - (c (0,q.2) - b (0,q.2)) = q.1 * k q at hq
    rw [hz, sub_self, sub_zero] at hq
    by_cases ht : q.1 < 0
    · simp only [drop, ht, ite_true, shock, max_eq_left (neg_nonneg.mpr ht.le), neg_sq]
      linear_combination q.1 * hq
    · simp [drop, ht, shock, max_eq_right (neg_nonpos.mpr (le_of_not_gt ht))]
  let P := ContinuousLinearMap.fst ℝ ℝ E
  let D := fun r : (ℝ × E) × ℝ =>
    (r.1.1 • fderiv ℝ b r.1 + b r.1 • P) +
      (r.2 ^ 2 • fderiv ℝ k r.1 + k r.1 • ((-2 * r.2) • P))
  let j := fun q : ℝ × E => (q, shock q.1)
  have hb1 : ContDiffAt ℝ 1 b (0,x) := hb.of_le (by simp)
  have hk1 : ContDiffAt ℝ 1 k (0,x) := hk.of_le (by simp)
  have hd : ∀ᶠ q in 𝓝 ((0 : ℝ),x), HasFDerivAt (drop b c) (D (j q)) q := by
    filter_upwards [he.eventually_nhds, hb1.eventually (by simp), hk1.eventually (by simp)]
      with q hq hby hky
    exact ((hasFDerivAt_fst.mul hby.differentiableAt_one.hasFDerivAt).add
      ((shock_sq_fderiv q).mul hky.differentiableAt_one.hasFDerivAt)).congr_of_eventuallyEq hq
  constructor
  · have ht : Tendsto (fun y : E => ((0 : ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hd] with y hy
    have ha : HasDerivAt (fun t => (t,y)) (1,0) (0 : ℝ) :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact (hy.comp_hasDerivAt_of_eq 0 ha rfl).congr_deriv (by simp [D, j, P, shock])
  · have hD : ContDiffAt ℝ 1 D (j (0,x)) := by
      have hdb : ContDiffAt ℝ 1 (fderiv ℝ b) (0,x) := hb.fderiv_right (by simp)
      have hdk : ContDiffAt ℝ 1 (fderiv ℝ k) (0,x) := hk.fderiv_right (by simp)
      unfold D j
      fun_prop
    have hj : LipschitzWith 1 j := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simp only [j, Prod.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact max_le le_rfl ((shock_lip _ _).trans (le_max_left _ _))
    obtain ⟨L,V,hV,hl⟩ := hD.exists_lipschitzOnWith
    have hVj : ∀ᶠ q in 𝓝 ((0 : ℝ),x), j q ∈ V := hj.continuous.continuousAt.preimage_mem_nhds hV
    refine ⟨L, ?_⟩
    filter_upwards [continuousAt_fst.tendsto.eventually (hd.and hVj),
      continuousAt_snd.tendsto.eventually (hd.and hVj)] with p hp hq
    rw [hp.1.fderiv, hq.1.fderiv, ← dist_eq_norm, ← dist_eq_norm]
    apply (hl.dist_le_mul _ hp.2 _ hq.2).trans
    exact mul_le_mul_of_nonneg_left (by simpa using hj.dist_le_mul p.1 p.2) L.coe_nonneg

end WaveSplice

variable {G : Gas} {base : State}

open EntropyProduction

/-- Smooth pressure coefficients on both sides of zero. The extensions
obey their respective laws even for strengths of the opposite sign.
The z entropy factor is the positive coefficient on the shock branch. -/
def LocalProfile.Curves.SmoothBranches (a : LocalProfile.Curves G base) : Prop :=
  ∃ b c : ℝ × State → ℝ,
    ContDiffAt ℝ ∞ b (0,base) ∧ ContDiffAt ℝ ∞ c (0,base) ∧
    (∀ᶠ x in 𝓝 base, b (0,x) = G.soundSpeed x) ∧
    (∀ᶠ x in 𝓝 base, c (0,x) = G.soundSpeed x) ∧
    a.z.dp = -WaveSplice.drop b c ∧ a.w.dp = WaveSplice.drop b c ∧
    a.w.factor = -a.z.factor ∧
    (∀ᶠ q : ℝ × State in 𝓝 (0,base),
      (∫ p in pressure q.2..pressure q.2 - q.1 * b q,
        (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1) ∧
    ∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 < c q ∧ 0 < a.z.factor q ∧
      RankineHugoniot G q.2
        (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * a.z.factor q)
        (-c q) ∧
      RankineHugoniot G
        (velocity q.2 - q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * a.z.factor q)
        q.2 (c q)

/-- Both physical wave curves with nearby sound speed tangents, smooth
entropy factors and a common Lipschitz bound on the pressure derivatives. -/
theorem Gas.Regular.exists_physical_data (gas : G.Regular base) :
    ∃ a : LocalProfile.Curves G base, PhysicalTimes.HugoniotCurves a ∧
      (∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 ≤ q.1 →
        (∫ p in pressure q.2..pressure q.2 + a.z.dp q,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 ∧
        (∫ p in pressure q.2 - a.w.dp q..pressure q.2,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = q.1) ∧
      (∀ᶠ x in 𝓝 base, HasDerivAt (fun t => a.z.dp (t,x)) (-G.soundSpeed x) 0 ∧
        HasDerivAt (fun t => a.w.dp (t,x)) (G.soundSpeed x) 0) ∧
      ContDiffAt ℝ ∞ a.z.factor (0,base) ∧ ContDiffAt ℝ ∞ a.w.factor (0,base) ∧
      (∃ L : ℝ, ∀ᶠ p : (ℝ × State) × (ℝ × State) in 𝓝 ((0,base),(0,base)),
        ‖fderiv ℝ a.z.dp p.1 - fderiv ℝ a.z.dp p.2‖ ≤ L * ‖p.1 - p.2‖ ∧
        ‖fderiv ℝ a.w.dp p.1 - fderiv ℝ a.w.dp p.2‖ ≤ L * ‖p.1 - p.2‖) ∧
      a.SmoothBranches := by
  obtain ⟨b,hb,hb0,hr⟩ := gas.rare_pressure
  obtain ⟨c,K,hc,hK,_,h⟩ := ShockBranch.velocity_branches gas
  have hc0 := WaveSplice.shock_speed_zero gas hc hK (h.mono fun _ hq => ⟨hq.1,hq.2.2.1⟩)
  have h0 := (hc0.and hb0).mono fun _ hx => hx.1.trans hx.2.symm
  obtain ⟨hd,ht⟩ := WaveSplice.drop_regular hb hc h0
  obtain ⟨htan,L,hl⟩ := WaveSplice.drop_estimates hb hc h0
  rw [hb0.self_of_nhds] at ht
  let z : LocalProfile.Curve base (-G.soundSpeed base) :=
    ⟨-WaveSplice.drop b c, hd.neg, Eventually.of_forall (by simp [WaveSplice.drop]),
      ht.neg, K, hK.continuousAt⟩
  let w : LocalProfile.Curve base (G.soundSpeed base) :=
    ⟨WaveSplice.drop b c, hd, Eventually.of_forall (by simp [WaveSplice.drop]),
      ht, -K, hK.continuousAt.neg⟩
  refine ⟨⟨z,w⟩,⟨?_,?_⟩,?_,?_,hK,hK.neg,⟨L,?_⟩,⟨b,c,hb,hc,hb0,hc0,rfl,rfl,rfl,hr,h⟩⟩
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
  · filter_upwards [htan, hb0] with x hx hx0
    rw [hx0] at hx
    exact ⟨hx.neg,hx⟩
  · filter_upwards [hl] with p hp
    refine ⟨?_,hp⟩
    change ‖fderiv ℝ (-WaveSplice.drop b c) p.1 - fderiv ℝ (-WaveSplice.drop b c) p.2‖ ≤ _
    rw [fderiv_neg, fderiv_neg, neg_sub_neg, norm_sub_rev]
    exact hp

end PeriodicEuler
end
end
