-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Interaction
public import PeriodicEuler.Sampling

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Sampling.Solver
open Interaction

set_option autoImplicit false

/-! The reflected strength in Lemma 2.1(i). Interpolate both outer states
from the common middle state and subtract the two one-sided solver values.
The parameter order in `Axes` is always contact, sound. -/

variable {Ω : Set State} {F : State × State → ℝ} {U P R : State} {K B L k x : ℝ}

/-- A signed parameter gives a bounded direction even when its interval collapses. -/
private theorem direction (hc : Convex ℝ Ω) (hP : P ∈ Ω) (hU : U ∈ Ω)
    (hB : 0 ≤ B) (hd : dist U P ≤ B * |k|) :
    ∃ u : State, ‖u‖ ≤ B ∧ P + k • u = U ∧ ∀ t ∈ uIcc 0 k, P + t • u ∈ Ω := by
  by_cases hk : k = 0
  · subst k
    have he : U = P := dist_le_zero.mp (by simpa using hd)
    exact ⟨0, by simpa using hB, by simp [he], by simp [hP]⟩
  let u := k⁻¹ • (U - P)
  have hu : k • u = U - P := smul_inv_smul₀ hk _
  refine ⟨u, ?_, by rw [hu, add_sub_cancel], ?_⟩
  · rw [show u = k⁻¹ • (U - P) from rfl, norm_smul, norm_inv, Real.norm_eq_abs,
      inv_mul_le_iff₀ (abs_pos.mpr hk), ← dist_eq_norm, mul_comm]
    exact hd
  · intro t ht
    rw [← segment_eq_uIcc, segment_eq_image'] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    apply hc.segment_subset hP hU
    rw [segment_eq_image']
    exact ⟨s, hs, by simp only [sub_zero, zero_add, smul_eq_mul, mul_smul, hu]⟩

/-- The chain rule costs one factor of B for each occurrence of the linear part. -/
private theorem regular_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} (hK : 0 ≤ K)
    (hd : ∀ p ∈ S, DifferentiableAt ℝ f p)
    (hl : ∀ p ∈ S, ∀ q ∈ S, ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ K * ‖p - q‖)
    (c : E) (A : ℝ × ℝ →L[ℝ] E) (hA : ‖A‖ ≤ B)
    (hm : ∀ p ∈ uIcc 0 k ×ˢ uIcc 0 x, c + A p ∈ S) :
    Regular (fun p => f (c + A p)) (K * B ^ 2) k x := by
  have deriv (p) (hp : p ∈ uIcc 0 k ×ˢ uIcc 0 x) :
      HasFDerivAt (fun z => f (c + A z)) ((fderiv ℝ f (c + A p)).comp A) p :=
    (hd _ (hm p hp)).hasFDerivAt.comp p (A.hasFDerivAt.const_add c)
  refine ⟨fun p hp => (deriv p hp).differentiableAt, ?_⟩
  intro p hp q hq
  rw [(deriv p hp).fderiv, (deriv q hq).fderiv, ← ContinuousLinearMap.sub_comp]
  have hdist : ‖(c + A p) - (c + A q)‖ ≤ B * ‖p - q‖ := by
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hB := (norm_nonneg _).trans hA
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ K * (B * ‖p - q‖) * B :=
      mul_le_mul ((hl _ (hm p hp) _ (hm q hq)).trans
        (mul_le_mul_of_nonneg_left hdist hK)) hA (norm_nonneg _) (by positivity)
    _ = K * B ^ 2 * ‖p - q‖ := by ring

private theorem regular_sub {f g : ℝ × ℝ → ℝ}
    (hf : Regular f K k x) (hg : Regular g K k x) :
    Regular (f - g) (K + K) k x := by
  refine ⟨fun p hp => (hf.diff p hp).sub (hg.diff p hp), ?_⟩
  intro p hp q hq
  rw [fderiv_sub (hf.diff p hp) (hg.diff p hp), fderiv_sub (hf.diff q hq) (hg.diff q hq),
    sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.lip p hp q hq) (hg.lip p hp q hq))

/-- Contact U to P, then sound P to R. The mixed solver difference agrees
with the reflected component at the far corner by one-wave consistency. -/
theorem axes_contact_sound (h : Solver Ω F K) (hU : U ∈ Ω) (hP : P ∈ Ω) (hR : R ∈ Ω)
    (hUP : F (U,P) = 0) (hPR : F (P,R) = 0)
    (hB : 1 ≤ B) (dUP : dist U P ≤ B * |k|) (dPR : dist P R ≤ B * |x|)
    (hL : 4 * K * B ^ 2 ≤ L) : Axes L k x (F (U,R)) := by
  have hB₀ := zero_le_one.trans hB
  obtain ⟨u, hu, eu, mu⟩ := direction h.convex hP hU hB₀ dUP
  obtain ⟨v, hv, ev, mv⟩ := direction h.convex hP hR hB₀ ((dist_comm R P).le.trans dPR)
  let G (a b : State) (p : ℝ × ℝ) := F (P + p.1 • a, P + p.2 • b)
  have reg (a b : State) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
      (ma : ∀ t ∈ uIcc 0 k, P + t • a ∈ Ω) (mb : ∀ t ∈ uIcc 0 x, P + t • b ∈ Ω) :
      Regular (G a b) (K * B ^ 2) k x := by
    let A := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)
    have hA : ‖A‖ ≤ B := by
      simp only [A, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
        ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_fst,
        ContinuousLinearMap.norm_snd, one_mul]
      exact max_le ha hb
    exact regular_affine h.nonneg h.diff h.lip (P,P) A hA
      (fun p hp => ⟨ma _ hp.1, mb _ hp.2⟩)
  have h0 : ‖(0 : State)‖ ≤ B := by simpa using hB₀
  have m0 (t : ℝ) : P + t • (0 : State) ∈ Ω := by simp [hP]
  have r := regular_sub (regular_sub (reg u v hu hv mu mv) (reg u 0 hu h0 mu (fun t _ => m0 t)))
    (regular_sub (reg 0 v h0 hv (fun t _ => m0 t) mv)
      (reg 0 0 h0 h0 (fun t _ => m0 t) (fun t _ => m0 t)))
  refine ⟨(G u v - G u 0) - (G 0 v - G 0 0), ⟨r.diff, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp q hq
    exact (r.lip p hp q hq).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hL]) (norm_nonneg _))
  · intro t _
    simp [G]
  · intro t _
    simp [G]
  · simp [G, eu, ev, hUP, hPR, h.diagonal P hP]

/-- Sound U to P, then contact P to R. Exchange the rectangle coordinates
so the contact strength remains the first parameter of `Axes`. -/
theorem axes_sound_contact (h : Solver Ω F K) (hU : U ∈ Ω) (hP : P ∈ Ω) (hR : R ∈ Ω)
    (hUP : F (U,P) = 0) (hPR : F (P,R) = 0)
    (hB : 1 ≤ B) (dUP : dist U P ≤ B * |x|) (dPR : dist P R ≤ B * |k|)
    (hL : 4 * K * B ^ 2 ≤ L) : Axes L k x (F (U,R)) := by
  obtain ⟨g, hg, gx, gk, ge⟩ := h.axes_contact_sound hU hP hR hUP hPR hB dUP dPR hL
  let A := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hA : ‖A‖ ≤ 1 := by simp [A, Prod.norm_def]
  have hL₀ := (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h.nonneg) (sq_nonneg B)).trans hL
  refine ⟨fun p => g (p.2,p.1), ?_, gk, gx, ge⟩
  have r := regular_affine (k := k) (x := x) hL₀ hg.diff hg.lip 0 A hA
    (fun p hp => by rw [zero_add]; exact ⟨hp.2, hp.1⟩)
  have swap (p : ℝ × ℝ) : A p = (p.2,p.1) := rfl
  simpa only [zero_add, swap, one_pow, mul_one] using r

end Sampling.Solver
end PeriodicEuler
