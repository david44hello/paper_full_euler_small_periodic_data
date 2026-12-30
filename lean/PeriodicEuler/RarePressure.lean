-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # Rarefaction pressure in velocity coordinates

For both a forward z wave and a backward w wave, the pressure primitive
decreases by the velocity strength. Averaging the reciprocal sound speed
over the pressure segment removes the zero strength factor before applying
the implicit function theorem. -/

namespace RarePressure

variable {G : Gas} {base : State}

private abbrev Param := (ℝ × State) × ℝ

/-- The last parameter is the candidate pressure drop per unit strength. -/
private def average (G : Gas) (base : State) (w : Param) : ℝ :=
  ∫ t in (0 : ℝ)..1, (G.soundSpeed
    (velocity base, pressure w.1.2 - w.1.1 * w.2 * t, entropy w.1.2))⁻¹

private theorem average_zero (x : State) (b : ℝ) :
    average G base ((0,x),b) = (G.soundSpeed x)⁻¹ := by
  simp [average]
  rfl

private theorem smooth_average (gas : G.Regular base) :
    ContDiffAt ℝ ∞ (average G base) ((0,base),G.soundSpeed base) := by
  let a : Param := ((0,base),G.soundSpeed base)
  let path := fun z : Param × ℝ =>
    (velocity base, pressure z.1.1.2 - z.1.1.1 * z.1.2 * z.2, entropy z.1.1.2)
  let f := fun (w : Param) (t : ℝ) => (G.soundSpeed (path (w,t)))⁻¹
  have hf (t : ℝ) : ContDiffAt ℝ ∞ f.uncurry (a,t) := by
    have he : path (a,t) = base := by simp [path, a, pressure, velocity, entropy]
    have hc : ContDiffAt ℝ ∞ G.soundSpeed (path (a,t)) := he.symm ▸ gas.soundSpeed_smooth
    have hn : G.soundSpeed (path (a,t)) ≠ 0 := he.symm ▸ gas.soundSpeed_pos.ne'
    exact (hc.inv hn).comp (a,t) (f := path) (by unfold path pressure entropy; fun_prop)
  rw [contDiffAt_infty]
  intro m
  have h : ∀ᶠ w in 𝓝 a, ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ∞) f.uncurry (w,t) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t _ =>
      (contDiffAt_infty.mp (hf t) m).eventually (by simp)
  obtain ⟨u, hu, ho, ha⟩ := mem_nhds_iff.mp h
  have hi : ContDiffOn ℝ (m : ℕ∞) f.uncurry (u ×ˢ uIcc (0 : ℝ) 1) :=
    fun z hz => (hu hz.1 z.2 hz.2).contDiffWithinAt
  exact (hi.parametric_intervalIntegral ho).contDiffAt (ho.mem_nhds ha)

/-- At zero strength the equation for the coefficient is linear, with
slope the reciprocal of the local sound speed. -/
private theorem solve (gas : G.Regular base) :
    ∃ b : ℝ × State → ℝ, ContDiffAt ℝ ∞ b (0,base) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),base), b q * average G base (q,b q) = 1 := by
  let a := ((0 : ℝ),base)
  let c := G.soundSpeed base
  let f := fun w : Param => w.2 * average G base w
  have hf : ContDiffAt ℝ ∞ f (a,c) := contDiffAt_snd.mul (smooth_average gas)
  have he : f (a,c) = 1 := by
    simp only [f, a, c, average_zero, mul_inv_cancel₀ gas.soundSpeed_pos.ne']
  have hd : HasDerivAt (fun t => f (a,t)) c⁻¹ c := by
    simpa only [f, a, average_zero, one_mul] using (hasDerivAt_id' c).mul_const c⁻¹
  let L := fderiv ℝ f (a,c) ∘L ContinuousLinearMap.inr ℝ (ℝ × State) ℝ
  have ha : HasDerivAt (fun t : ℝ => (a,t)) (0,1) c :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h1 : L 1 = c⁻¹ :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq c ha rfl).unique hd
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro t ht
    have h : t • L 1 = 0 := by rw [← map_smul]; simpa using ht
    rw [h1] at h
    exact (smul_eq_zero.mp h).resolve_right (inv_ne_zero gas.soundSpeed_pos.ne')
  have hL : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨_, hf.contDiffAt_implicitFunction hn hL, ?_⟩
  simpa only [he] using hf.eventually_apply_implicitFunction hn hL

end RarePressure

open RarePressure

/-- Smooth pressure drop per unit velocity strength, shared by the forward
z and backward w rarefaction branches. The integral identity holds on both
sides of zero and the coefficient at zero is the sound speed at each state. -/
theorem Gas.Regular.rare_pressure {G : Gas} {base : State} (gas : G.Regular base) :
    ∃ b : ℝ × State → ℝ, ContDiffAt ℝ ∞ b (0,base) ∧
      (∀ᶠ x in 𝓝 base, b (0,x) = G.soundSpeed x) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base),
        (∫ p in pressure q.2..pressure q.2 - q.1 * b q,
          (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 := by
  obtain ⟨b,hb,h⟩ := solve gas
  refine ⟨b,hb,?_,?_⟩
  · have ht : Tendsto (fun x : State => ((0 : ℝ),x)) (𝓝 base) (𝓝 (0,base)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually h, gas.eventually_regular] with x hx hreg
    rw [average_zero] at hx
    exact (mul_inv_eq_one₀ hreg.soundSpeed_pos.ne').mp hx
  · filter_upwards [h] with q hq
    have hi := intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1)
      (fun p => (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) (q.1 * b q) (pressure q.2)
    simp only [smul_eq_mul, mul_one, mul_zero, sub_zero] at hi
    rw [intervalIntegral.integral_symm, ← hi, mul_assoc]
    change -(q.1 * (b q * average G base (q,b q))) = -q.1
    rw [hq, mul_one]

end PeriodicEuler
end
end
