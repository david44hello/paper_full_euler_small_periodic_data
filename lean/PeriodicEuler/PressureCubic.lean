-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WaveSplice

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # Frozen-entropy pressure integral on the shock branch

Write u for the reciprocal sound speed and u₀ for its upstream value.
Since the pressure derivative of volume at fixed entropy is -u², the
primitive of (u - u₀)² relates the volume jump to the pressure integral.
The square gives two orders of vanishing before integration. -/

namespace PressureCubic

variable {G : Gas} {base : State}

private abbrev Param := ℝ × State

private def invSpeed (G : Gas) (base x : State) (p : ℝ) : ℝ :=
  (G.soundSpeed (velocity base,p,entropy x))⁻¹

private def integral (G : Gas) (base : State) (q : Param) : ℝ :=
  ∫ p in pressure q.2..pressure q.2 + q.1, invSpeed G base q.2 p

private def endpoint (G : Gas) (base : State) (q : Param) : ℝ :=
  invSpeed G base q.2 (pressure q.2 + q.1)

private def volume (G : Gas) (q : Param) : ℝ :=
  G.vol (pressure q.2 + q.1, entropy q.2)

private theorem volume_deriv {x : State} (gas : G.Regular x) :
    HasDerivAt (fun p => G.vol (p,entropy x)) (-((G.soundSpeed x)⁻¹ ^ 2)) (pressure x) := by
  obtain ⟨_, _, ha, _, _, hsign, hinv⟩ := gas.localLaw
  let f := fun v => G.p v (entropy x)
  let v := fun p => G.vol (p,entropy x)
  have hp : deriv f (v (pressure x)) < 0 := (hsign _ ha).2.1
  have ht : ContinuousAt (fun p => (p,entropy x)) (pressure x) :=
    continuousAt_id.prodMk continuousAt_const
  have hi : ∀ᶠ p in 𝓝 (pressure x), f (v p) = p :=
    (ht.tendsto.eventually hinv).mono fun _ h => h.2.2
  have hd := HasDerivAt.of_local_left_inverse
    (gas.chart.comp (f := fun p => (p,entropy x)) ht)
    (differentiableAt_of_deriv_ne_zero hp.ne).hasDerivAt hp.ne hi
  change HasDerivAt v (-((Real.sqrt (-deriv f (v (pressure x))))⁻¹ ^ 2)) _
  rw [inv_pow, Real.sq_sqrt (neg_nonneg.mpr hp.le), inv_neg, neg_neg]
  exact hd

private theorem pressure_derivs (gas : G.Regular base) :
    ∀ᶠ q : Param in 𝓝 (0,base),
      HasDerivAt (fun d => volume G (d,q.2)) (-(endpoint G base q ^ 2)) q.1 ∧
      HasDerivAt (fun d => integral G base (d,q.2)) (endpoint G base q) q.1 := by
  have ht : Tendsto (fun z : ℝ × ℝ => (velocity base,z)) (𝓝 base.2) (𝓝 base) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ht.eventually gas.eventually_regular)
  have he : Tendsto (fun q : Param => (pressure q.2 + q.1, entropy q.2))
      (𝓝 (0,base)) (𝓝 base.2) := by
    have hp := continuousAt_snd (p := ((0 : ℝ),base))
    simpa [pressure, entropy] using
      (hp.snd.fst.tendsto.add continuousAt_fst.tendsto).prodMk_nhds hp.snd.snd.tendsto
  filter_upwards [he.eventually (ball_mem_nhds _ hr),
    continuousAt_snd.snd.fst.tendsto.eventually (ball_mem_nhds (pressure base) hr)]
    with q hq hstart
  have hx : G.Regular (velocity base,pressure q.2 + q.1,entropy q.2) := h hq
  rw [Prod.dist_eq, max_lt_iff] at hq
  have hc (p : ℝ) (hp : p ∈ ball (pressure base) r) :
      ContinuousAt (invSpeed G base q.2) p := by
    have hg : G.Regular (velocity base,p,entropy q.2) :=
      h (show (p,entropy q.2) ∈ ball base.2 r by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hp,hq.2⟩)
    exact (hg.soundSpeed_smooth.continuousAt.inv₀ hg.soundSpeed_pos.ne').comp
      (f := fun t => (velocity base,t,entropy q.2)) (by fun_prop)
  have hend : pressure q.2 + q.1 ∈ ball (pressure base) r := hq.1
  have hsub := (convex_ball (pressure base) r).ordConnected.uIcc_subset hstart hend
  have hi := intervalIntegral.integral_hasDerivAt_right
    ((continuousOn_of_forall_continuousAt hc).mono hsub).intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_ball hc _ hend) (hc _ hend)
  have hd := (hasDerivAt_id' q.1).const_add (pressure q.2)
  exact ⟨((volume_deriv hx).comp q.1 hd).congr_deriv (mul_one _),
    (hi.comp q.1 hd).congr_deriv (mul_one _)⟩

/-- The volume change and the pressure primitive agree to second order
after accounting for the constant and linear terms of the square. -/
private theorem square_primitive (gas : G.Regular base) :
    ∃ B : Param → ℝ, ContDiffAt ℝ ∞ B (0,base) ∧
      ∀ᶠ q : Param in 𝓝 (0,base),
        -(volume G q - G.volumeAt q.2) -
          2 * (G.soundSpeed q.2)⁻¹ * integral G base q +
          (G.soundSpeed q.2)⁻¹ ^ 2 * q.1 = q.1 ^ 3 * B q := by
  let y := fun q : Param => (velocity base, pressure q.2 + q.1, entropy q.2)
  have hy : y (0,base) = base := by simp [y, velocity, pressure, entropy]
  have hu : ContDiffAt ℝ ∞ (endpoint G base) (0,base) := by
    have hc : ContDiffAt ℝ ∞ G.soundSpeed (y (0,base)) := hy.symm ▸ gas.soundSpeed_smooth
    have hn : G.soundSpeed (y (0,base)) ≠ 0 := hy.symm ▸ gas.soundSpeed_pos.ne'
    exact (hc.inv hn).comp _ (f := y) (by unfold y pressure entropy; fun_prop)
  obtain ⟨k,hk,_,hsec⟩ := ShockBranch.smooth_secant hu
  let u := fun x : State => (G.soundSpeed x)⁻¹
  let F := fun q : Param => -volume G q - 2 * u q.2 * integral G base q + u q.2 ^ 2 * q.1
  have hd : ∀ᶠ q : Param in 𝓝 (0,base),
      HasDerivAt (fun d => F (d,q.2)) (q.1 ^ 2 * k q ^ 2) q.1 := by
    filter_upwards [pressure_derivs gas, hsec] with q hq hs
    have hz : endpoint G base (0,q.2) = u q.2 := by
      simp only [endpoint, invSpeed, add_zero]
      rfl
    rw [hz] at hs
    rw [← mul_pow, ← hs]
    have h := (hq.1.neg.sub (hq.2.const_mul (2 * u q.2))).add
      ((hasDerivAt_id' q.1).const_mul (u q.2 ^ 2))
    exact h.congr_deriv (by ring)
  obtain ⟨B,hB,_,h⟩ := ShockBranch.primitive_factor (f := F) 2 (hk.pow 2) hd
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with q hq
  have hz : F (0,q.2) = -G.volumeAt q.2 := by simp [F, volume, integral, Gas.volumeAt]
  rw [hz] at hq
  change F q - -G.volumeAt q.2 = q.1 ^ 3 * B q at hq
  rw [← hq]
  unfold F u
  ring

open EntropyProduction

/-- Removing the cubic entropy increment from the volume in the mass
equation costs a smooth cubic term. -/
private theorem frozen_mass (gas : G.Regular base) {c K : Param → ℝ}
    (hc : ContDiffAt ℝ ∞ c (0,base)) (hK : ContDiffAt ℝ ∞ K (0,base))
    (h : ∀ᶠ q : Param in 𝓝 (0,base), RankineHugoniot G q.2
      (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q) (-c q)) :
    ∃ C : Param → ℝ, ContDiffAt ℝ ∞ C (0,base) ∧
      ∀ᶠ q : Param in 𝓝 (0,base),
        c q * (volume G (-(q.1 * c q),q.2) - G.volumeAt q.2) = q.1 + q.1 ^ 3 * C q := by
  let a := ((0 : ℝ),base)
  let p := fun q : Param => pressure q.2 - q.1 * c q
  let S := fun q : Param => (-q.1) ^ 3 * K q
  let z := fun w : ℝ × Param => (p w.2, entropy w.2.2 + w.1)
  have hp : ContDiffAt ℝ ∞ p a := contDiffAt_snd.snd.fst.sub (contDiffAt_fst.mul hc)
  have hS : ContDiffAt ℝ ∞ S a := (contDiffAt_fst.neg.pow 3).mul hK
  have hz : ContDiffAt ℝ ∞ z (0,a) :=
    (hp.comp ((0 : ℝ),a) contDiffAt_snd).prodMk (contDiffAt_snd.snd.snd.snd.add contDiffAt_fst)
  have hz0 : z (0,a) = base.2 := by simp [z, p, a, pressure, entropy]
  have hv : ContDiffAt ℝ ∞ G.vol (z (0,a)) := hz0.symm ▸ gas.vol_smooth
  obtain ⟨A,hA,_,hsec⟩ := ShockBranch.smooth_secant (hv.comp _ hz)
  let w := fun q => (S q,q)
  have hw : ContDiffAt ℝ ∞ w a := hS.prodMk contDiffAt_id
  have hw0 : w a = (0,a) := by simp [w, S, a]
  have ht : Tendsto w (𝓝 a) (𝓝 (0,a)) := by rw [← hw0]; exact hw.continuousAt
  have ha := (show ContDiffAt ℝ ∞ A (w a) from hw0.symm ▸ hA).comp a hw
  refine ⟨fun q => c q * K q * A (w q), (hc.mul hK).mul ha, ?_⟩
  filter_upwards [h, ht.eventually hsec] with q hq hs
  have hm : -c q * (G.vol (p q, entropy q.2 + S q) - G.volumeAt q.2) =
      velocity q.2 - (velocity q.2 + q.1) := hq.mass
  change G.vol (p q, entropy q.2 + S q) - G.vol (p q, entropy q.2 + 0) = S q * A (w q) at hs
  rw [add_zero] at hs
  rw [show volume G (-(q.1 * c q),q.2) = G.vol (p q, entropy q.2) by
    simp only [volume, p, sub_eq_add_neg]]
  unfold S at hm hs
  linear_combination -hm - c q * hs

/-- After multiplying the square identity by the shock speed, the
remaining error is σ times the square of c u₀ - 1. -/
private theorem combine {σ c u I v B C L : ℝ}
    (hsq : -v - 2 * u * I + u ^ 2 * (-(σ * c)) = (-(σ * c)) ^ 3 * B)
    (hm : c * v = σ + σ ^ 3 * C) (hs : c * u - 1 = σ * L)
    (hn : 2 * (c * u) ≠ 0) :
    I = -σ + σ ^ 3 * ((c ^ 4 * B - C - L ^ 2) / (2 * (c * u))) := by
  apply sub_eq_iff_eq_add'.mp
  rw [← mul_div_assoc, eq_div_iff hn]
  linear_combination -c * hsq - hm - σ * (c * u - 1 + σ * L) * hs

/-- The smooth continuation of the negative shock branch has a cubic
pressure integral defect at the upstream entropy. The estimate holds
jointly in the velocity jump and the upstream state, including zero. -/
theorem frozen_integral (gas : G.Regular base) {c K : ℝ × State → ℝ}
    (hc : ContDiffAt ℝ ∞ c (0,base)) (hK : ContDiffAt ℝ ∞ K (0,base))
    (hc0 : ∀ᶠ x in 𝓝 base, c (0,x) = G.soundSpeed x)
    (h : ∀ᶠ q : ℝ × State in 𝓝 (0,base), RankineHugoniot G q.2
      (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q) (-c q)) :
    ∃ r : ℝ × State → ℝ, ContDiffAt ℝ ∞ r (0,base) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base),
        (∫ p in pressure q.2..pressure q.2 - q.1 * c q,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 + q.1 ^ 3 * r q := by
  obtain ⟨B,hB,hb⟩ := square_primitive gas
  obtain ⟨C,hC,hm⟩ := frozen_mass gas hc hK h
  let a := ((0 : ℝ),base)
  let D := fun q : Param => (-(q.1 * c q),q.2)
  have hD : ContDiffAt ℝ ∞ D a := (contDiffAt_fst.mul hc).neg.prodMk contDiffAt_snd
  have hD0 : D a = a := by simp [D, a]
  have ht : Tendsto D (𝓝 a) (𝓝 a) := by simpa only [hD0] using hD.continuousAt.tendsto
  have hBD := (show ContDiffAt ℝ ∞ B (D a) from hD0.symm ▸ hB).comp a hD
  let d := fun q : Param => c q * (G.soundSpeed q.2)⁻¹
  have hd : ContDiffAt ℝ ∞ d a :=
    hc.mul ((gas.soundSpeed_smooth.inv gas.soundSpeed_pos.ne').comp a (f := Prod.snd) contDiffAt_snd)
  have hd0 : ∀ᶠ x in 𝓝 base, d (0,x) = 1 := by
    filter_upwards [hc0, gas.eventually_regular] with x hx hreg
    change c (0,x) * (G.soundSpeed x)⁻¹ = 1
    rw [hx, mul_inv_cancel₀ hreg.soundSpeed_pos.ne']
  obtain ⟨L,hL,_,hl⟩ := ShockBranch.smooth_secant hd
  have hn : 2 * d a ≠ 0 := by rw [show d a = 1 from hd0.self_of_nhds]; norm_num
  have hden : ContDiffAt ℝ ∞ (fun q => 2 * d q) a := contDiffAt_const.mul hd
  refine ⟨fun q => (c q ^ 4 * B (D q) - C q - L q ^ 2) / (2 * d q),
    ((((hc.pow 4).mul hBD).sub hC).sub (hL.pow 2)).div hden hn, ?_⟩
  filter_upwards [ht.eventually hb, hm, hl, continuousAt_snd.tendsto.eventually hd0,
    hden.continuousAt.eventually_ne hn] with q hsq hmass hsec hz hne
  rw [hz] at hsec
  rw [sub_eq_add_neg]
  exact combine hsq hmass hsec hne

/-- A regular gas supplies the shock data together with the frozen
pressure integral expansion on the same neighborhood. -/
theorem velocity_branches (gas : G.Regular base) :
    ∃ c K r : ℝ × State → ℝ,
      ContDiffAt ℝ ∞ c (0,base) ∧ ContDiffAt ℝ ∞ K (0,base) ∧ ContDiffAt ℝ ∞ r (0,base) ∧
      (∀ᶠ x in 𝓝 base, c (0,x) = G.soundSpeed x) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 < c q ∧ 0 < K q ∧
        RankineHugoniot G q.2
          (velocity q.2 + q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q)
          (-c q) ∧
        RankineHugoniot G
          (velocity q.2 - q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q)
          q.2 (c q) ∧
        (∫ p in pressure q.2..pressure q.2 - q.1 * c q,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 + q.1 ^ 3 * r q := by
  obtain ⟨c,K,hc,hK,_,h⟩ := ShockBranch.velocity_branches gas
  have hc0 := WaveSplice.shock_speed_zero gas hc hK (h.mono fun _ hq => ⟨hq.1,hq.2.2.1⟩)
  obtain ⟨r,hr,hi⟩ := frozen_integral gas hc hK hc0 (h.mono fun _ hq => hq.2.2.1)
  refine ⟨c,K,r,hc,hK,hr,hc0,?_⟩
  filter_upwards [h,hi] with q hq hqi
  exact ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,hqi⟩

end PressureCubic

end PeriodicEuler
end
end
