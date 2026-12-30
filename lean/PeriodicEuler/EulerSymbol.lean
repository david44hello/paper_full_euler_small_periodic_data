-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile
public import PeriodicEuler.EntropySlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Budget
open scoped ContDiff

def lineFlux (z : State) : State := (-velocity z, pressure z, pressure z * velocity z)

private theorem symbol_chain {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z w : E} {c : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f z) (hc : HasDerivAt c w t) (hz : c t = z) :
    HasDerivAt (fun r => f (c r)) (fderiv ℝ f z w) t := by
  subst z
  exact hf.hasFDerivAt.comp_hasDerivAt t hc

private theorem symbol_volume {G : Gas} {z : State} (gas : G.Regular z) (x : ℝ) :
    -(G.soundSpeed z ^ 2) * fderiv ℝ G.vol z.2 (x, 0) = x := by
  obtain ⟨V, _, hz, _, _, hs, hchart⟩ := gas.localLaw
  let P : ℝ → ℝ := fun v => G.p v (entropy z)
  let v : ℝ → ℝ := fun p => G.vol (p, entropy z)
  have hneg : deriv P (v (pressure z)) < 0 := (hs _ hz).2.1
  have hp : HasDerivAt P (deriv P (v (pressure z))) (v (pressure z)) :=
    (differentiableAt_of_deriv_ne_zero hneg.ne).hasDerivAt
  have hid : HasDerivAt (fun p : ℝ => p) 1 (pressure z) :=
    hasDerivAt_id _
  have hs0 : HasDerivAt (fun _ : ℝ => entropy z) 0 (pressure z) :=
    hasDerivAt_const _ _
  have hpair : HasDerivAt (fun p : ℝ => (p, entropy z))
      ((1 : ℝ), (0 : ℝ)) (pressure z) :=
    hid.prodMk hs0
  have hv : HasDerivAt v (fderiv ℝ G.vol z.2 (1, 0)) (pressure z) :=
    symbol_chain (gas.vol_smooth.differentiableAt (by simp)) hpair rfl
  have hc : Tendsto (fun p : ℝ => (p, entropy z)) (𝓝 (pressure z))
      (𝓝 (pressure z, entropy z)) := hpair.continuousAt
  have heq : (fun p => P (v p)) =ᶠ[𝓝 (pressure z)] (fun p => p) := by
    filter_upwards [hc.eventually hchart] with p h
    exact h.2.2
  have hcomp : HasDerivAt (fun p => P (v p))
      (deriv P (v (pressure z)) * fderiv ℝ G.vol z.2 (1, 0)) (pressure z) :=
    hp.comp (pressure z) hv
  have hinv : deriv P (v (pressure z)) * fderiv ℝ G.vol z.2 (1, 0) = 1 :=
    hcomp.unique (hid.congr_of_eventuallyEq heq)
  have hspeed : -(G.soundSpeed z ^ 2) = deriv P (v (pressure z)) := by
    change -((Real.sqrt (-deriv P (v (pressure z)))) ^ 2) = _
    rw [Real.sq_sqrt (neg_nonneg.mpr hneg.le), neg_neg]
  have hx : (x, (0 : ℝ)) = x • ((1 : ℝ), (0 : ℝ)) := by
    change (x, (0 : ℝ)) = (x * 1, x * 0)
    rw [mul_one, mul_zero]
  rw [hspeed, hx, map_smul, smul_eq_mul, mul_left_comm, hinv, mul_one]

private theorem symbol_smooth {G : Gas} {z : State} (gas : G.Regular z)
    (he : ContDiffAt ℝ ∞ G.energy (G.volumeAt z, entropy z)) :
    ContDiffAt ℝ ∞ (conserved G) z := by
  have hps : ContDiffAt ℝ ∞ (fun y : State => y.2) z := by
    fun_prop
  have hv : ContDiffAt ℝ ∞ G.volumeAt z :=
    gas.vol_smooth.comp z hps
  have hu : ContDiffAt ℝ ∞ velocity z := by
    unfold velocity
    fun_prop
  have hs : ContDiffAt ℝ ∞ entropy z := by
    unfold entropy
    fun_prop
  have hi : ContDiffAt ℝ ∞
      (fun y : State => G.energy (G.volumeAt y, entropy y)) z :=
    he.comp z (hv.prodMk hs)
  have hk : ContDiffAt ℝ ∞ (fun y : State => velocity y ^ 2 / 2) z := by
    unfold velocity
    fun_prop
  exact hv.prodMk (hu.prodMk (hi.add hk))

private def symbolLine (z w : State) (t : ℝ) : State :=
  (z.1 + t * w.1, z.2.1 + t * w.2.1, z.2.2 + t * w.2.2)

private theorem symbolLine_zero (z w : State) : symbolLine z w 0 = z := by
  simp [symbolLine]

private theorem symbol_scalar (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  have h : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id _
  simpa only [one_mul] using (h.mul_const b).const_add a

private theorem symbol_conserved {G : Gas} {z : State} (gas : G.Regular z)
    (hq : DifferentiableAt ℝ (conserved G) z)
    (he : DifferentiableAt ℝ G.energy (G.volumeAt z, entropy z))
    (hp : G.p (G.volumeAt z) (entropy z) = pressure z) (w : State) :
    fderiv ℝ (conserved G) z w =
      (fderiv ℝ G.vol z.2 w.2, w.1,
        EntropySlice.T G (EntropySlice.lift G z) * w.2.2 -
          z.2.1 * fderiv ℝ G.vol z.2 w.2 + z.1 * w.1) := by
  let c := symbolLine z w
  have hc : c 0 = z := symbolLine_zero z w
  have hu : HasDerivAt (fun t => (c t).1) w.1 0 :=
    symbol_scalar z.1 w.1
  have hd : HasDerivAt (fun t => (c t).2.1) w.2.1 0 :=
    symbol_scalar z.2.1 w.2.1
  have hs : HasDerivAt (fun t => (c t).2.2) w.2.2 0 :=
    symbol_scalar z.2.2 w.2.2
  have hps : HasDerivAt (fun t => (c t).2) w.2 0 :=
    hd.prodMk hs
  have hline : HasDerivAt c w 0 := hu.prodMk hps
  have hv : HasDerivAt (fun t => G.volumeAt (c t))
      (fderiv ℝ G.vol z.2 w.2) 0 :=
    symbol_chain (gas.vol_smooth.differentiableAt (by simp)) hps
      (congrArg Prod.snd hc)
  have hi : HasDerivAt (fun t => G.energy (G.volumeAt (c t), entropy (c t)))
      (fderiv ℝ G.energy (G.volumeAt z, entropy z)
        (fderiv ℝ G.vol z.2 w.2, w.2.2)) 0 :=
    symbol_chain he (hv.prodMk hs)
      (congrArg (fun y : State => (G.volumeAt y, entropy y)) hc)
  have htherm :
      fderiv ℝ G.energy (G.volumeAt z, entropy z)
          (fderiv ℝ G.vol z.2 w.2, w.2.2) =
        EntropySlice.T G (EntropySlice.lift G z) * w.2.2 -
          z.2.1 * fderiv ℝ G.vol z.2 w.2 :=
    EntropySlice.internalEnergy (G := G) (q := EntropySlice.lift G z)
      he hp ((fderiv ℝ G.vol z.2 w.2, w.2.2), (0, 0))
  rw [htherm] at hi
  have hk : HasDerivAt (fun t => (c t).1 ^ 2 / 2) (z.1 * w.1) 0 := by
    have h := (hu.mul hu).div_const (2 : ℝ)
    simp only [hc] at h
    simp only [sq]
    convert h using 1
    ring
  have htotal : HasDerivAt (fun t => conserved G (c t))
      (fderiv ℝ (conserved G) z w) 0 :=
    symbol_chain hq hline hc
  exact htotal.unique (hv.prodMk (hu.prodMk (hi.add hk)))

private theorem symbol_flux (z w : State) :
    fderiv ℝ lineFlux z w =
      (-w.1, w.2.1, w.2.1 * z.1 + z.2.1 * w.1) := by
  have hf : DifferentiableAt ℝ lineFlux z := by
    unfold lineFlux velocity pressure
    fun_prop
  let c := symbolLine z w
  have hc : c 0 = z := symbolLine_zero z w
  have hu : HasDerivAt (fun t => (c t).1) w.1 0 :=
    symbol_scalar z.1 w.1
  have hp : HasDerivAt (fun t => (c t).2.1) w.2.1 0 :=
    symbol_scalar z.2.1 w.2.1
  have hs : HasDerivAt (fun t => (c t).2.2) w.2.2 0 :=
    symbol_scalar z.2.2 w.2.2
  have hline : HasDerivAt c w 0 := hu.prodMk (hp.prodMk hs)
  have hm : HasDerivAt (fun t => (c t).2.1 * (c t).1)
      (w.2.1 * z.1 + z.2.1 * w.1) 0 := by
    have h := hp.mul hu
    simp only [hc] at h
    exact h
  have htotal : HasDerivAt (fun t => lineFlux (c t))
      (fderiv ℝ lineFlux z w) 0 :=
    symbol_chain hf hline hc
  exact htotal.unique (hu.neg.prodMk (hp.prodMk hm))

/-- The flux Jacobian in velocity, pressure and entropy variables. -/
theorem Gas.Regular.line_symbol {G : Gas} {z : State} (gas : G.Regular z) :
    ContDiffAt ℝ ∞ (conserved G) z ∧
    Function.Injective (fderiv ℝ (conserved G) z) ∧
    ∀ w : State, fderiv ℝ lineFlux z w =
      fderiv ℝ (conserved G) z (w.2.1, G.soundSpeed z ^ 2 * w.1, 0) := by
  obtain ⟨V, hV, hz, henergy, _, hsign, hchart⟩ := gas.localLaw
  have he : ContDiffAt ℝ ∞ G.energy (G.volumeAt z, entropy z) :=
    henergy.contDiffAt (hV.mem_nhds hz)
  have hp : G.p (G.volumeAt z) (entropy z) = pressure z :=
    hchart.self_of_nhds.2.2
  have ht : 0 < EntropySlice.T G (EntropySlice.lift G z) :=
    (hsign _ hz).1
  have hq := symbol_smooth gas he
  have dQ := symbol_conserved gas (hq.differentiableAt (by simp))
    (he.differentiableAt (by simp)) hp
  refine ⟨hq, ?_, ?_⟩
  · suffices hker : ∀ w : State, fderiv ℝ (conserved G) z w = 0 → w = 0 by
      intro a b hab
      apply sub_eq_zero.mp
      apply hker
      rw [map_sub, hab, sub_self]
    rintro ⟨u, p, s⟩ h
    rw [dQ] at h
    have hv : fderiv ℝ G.vol z.2 (p, s) = 0 :=
      congrArg Prod.fst h
    have hu : u = 0 :=
      congrArg (fun y : State => y.2.1) h
    have heq : EntropySlice.T G (EntropySlice.lift G z) * s -
        z.2.1 * fderiv ℝ G.vol z.2 (p, s) + z.1 * u = 0 :=
      congrArg (fun y : State => y.2.2) h
    simp only [hv, hu, mul_zero, sub_zero, add_zero] at heq
    have hs : s = 0 := (mul_eq_zero.mp heq).resolve_left ht.ne'
    subst s
    have hpress := symbol_volume gas p
    rw [hv, mul_zero] at hpress
    exact Prod.ext hu (Prod.ext hpress.symm rfl)
  · intro w
    rw [symbol_flux, dQ]
    have hv : fderiv ℝ G.vol z.2 (G.soundSpeed z ^ 2 * w.1, 0) = -w.1 := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 gas.soundSpeed_pos.ne'))
      rw [symbol_volume gas]
      ring
    apply Prod.ext
    · exact hv.symm
    apply Prod.ext
    · rfl
    change w.2.1 * z.1 + z.2.1 * w.1 =
      EntropySlice.T G (EntropySlice.lift G z) * 0 -
        z.2.1 * fderiv ℝ G.vol z.2 (G.soundSpeed z ^ 2 * w.1, 0) +
        z.1 * w.2.1
    rw [hv]
    ring

end PeriodicEuler
end
end
