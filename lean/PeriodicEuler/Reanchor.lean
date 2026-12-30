-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalCurves

@[expose] public section
noncomputable section
open Filter
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # The initial state of a w-wave

The backward w-curve is parametrized by the right state. For the
interaction estimates we need smooth shock coefficients in the left
state, with the pressure reference free to vary. -/

namespace Reanchor

variable {G : Gas} {base : State} {a : LocalProfile.Curves G base}
  {c K : ℝ × State → ℝ}

/-- Continue the shock formula through zero, including at positive σ. -/
def left (c K : ℝ × State → ℝ) (q : ℝ × State) : State :=
  (velocity q.2 - q.1, pressure q.2 - q.1 * c q, entropy q.2 + (-q.1) ^ 3 * K q)

@[simp] theorem left_zero (c K : ℝ × State → ℝ) (x : State) : left c K (0,x) = x := by
  simp [left, velocity, pressure, entropy]

theorem left_smooth (hc : ContDiffAt ℝ ∞ c (0,base)) (hK : ContDiffAt ℝ ∞ K (0,base)) :
    ContDiffAt ℝ ∞ (left c K) (0,base) :=
  (contDiffAt_snd.fst.sub contDiffAt_fst).prodMk
    ((contDiffAt_snd.snd.fst.sub (contDiffAt_fst.mul hc)).prodMk
      (contDiffAt_snd.snd.snd.add ((contDiffAt_fst.neg.pow 3).mul hK)))

/-- The first component fixes the strength. On the state subspace the
derivative is the identity, by differentiation of the zero-strength slice. -/
private theorem triangular (h : ContDiffAt ℝ ∞ (left c K) (0,base)) :
    ∃ L : (ℝ × State) ≃L[ℝ] (ℝ × State),
      HasFDerivAt (fun q => (q.1,left c K q)) (L : _ →L[ℝ] _) (0,base) := by
  let D := fderiv ℝ (left c K) (0,base)
  have hd : HasFDerivAt (left c K) D (0,base) := (h.differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt id (D ∘L ContinuousLinearMap.inr ℝ ℝ State) base := by
    simpa only [Function.comp_def, left_zero] using! hd.comp base (hasFDerivAt_prodMk_right (0 : ℝ) base)
  have hid := hs.unique (hasFDerivAt_id base)
  let M := (ContinuousLinearMap.fst ℝ ℝ State).prod D
  have hinj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).2
    rintro ⟨t,v⟩ hv
    change (t,D (t,v)) = (0,0) at hv
    obtain ⟨rfl,hv⟩ := Prod.mk.inj hv
    have he : D (0,v) = v := DFunLike.congr_fun hid v
    rw [he] at hv
    exact Prod.ext rfl hv
  exact ⟨(LinearEquiv.ofInjectiveEndo M.toLinearMap hinj).toContinuousLinearEquiv,
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ),base))).prodMk hd⟩

/-- The same inverse works on both sides of zero for the smooth extension.
Both inverse identities are local in the full pair of variables. -/
theorem exists_inverse (hc : ContDiffAt ℝ ∞ c (0,base)) (hK : ContDiffAt ℝ ∞ K (0,base)) :
    ∃ right : ℝ × State → State, ContDiffAt ℝ ∞ right (0,base) ∧
      (∀ᶠ q : ℝ × State in 𝓝 (0,base), right (q.1,left c K q) = q.2) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base), left c K (q.1,right q) = q.2 := by
  let F := fun q : ℝ × State => (q.1,left c K q)
  have hF : ContDiffAt ℝ ∞ F (0,base) := contDiffAt_fst.prodMk (left_smooth hc hK)
  obtain ⟨L,hL⟩ := triangular (left_smooth hc hK)
  let e := hF.toOpenPartialHomeomorph F hL (by simp)
  have hs : ((0 : ℝ),base) ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hL (by simp)
  have ht : F (0,base) ∈ e.target := e.map_source hs
  have hi : ContDiffAt ℝ ∞ e.symm (F (0,base)) := hF.to_localInverse hL (by simp)
  rw [show F (0,base) = (0,base) by simp [F]] at ht hi
  refine ⟨fun q => (e.symm q).2, hi.snd, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hs] with q hq
    exact congrArg Prod.snd (e.left_inv hq)
  · filter_upwards [e.open_target.mem_nhds ht] with q hq
    have he : F (e.symm q) = q := e.right_inv hq
    have hσ := congrArg Prod.fst he
    change (e.symm q).1 = q.1 at hσ
    rw [← hσ]
    exact congrArg Prod.snd he

/-- One choice of shock speed extension and its inverse in state coordinates.
Only the restriction to nonpositive strengths represents the physical w-curve. -/
structure Chart (a : LocalProfile.Curves G base) where
  c : ℝ × State → ℝ
  right : ℝ × State → State
  speed_smooth : ContDiffAt ℝ ∞ c (0,base)
  smooth : ContDiffAt ℝ ∞ right (0,base)
  physical : ∀ q : ℝ × State, q.1 ≤ 0 → left c a.z.factor q = PhysicalTimes.wStart a q
  recover : ∀ᶠ q : ℝ × State in 𝓝 (0,base), right (q.1,left c a.z.factor q) = q.2
  solve : ∀ᶠ q : ℝ × State in 𝓝 (0,base), left c a.z.factor (q.1,right q) = q.2

theorem exists_chart (ha : a.SmoothBranches) (hK : ContDiffAt ℝ ∞ a.z.factor (0,base)) :
    Nonempty (Chart a) := by
  obtain ⟨b,c,_,hc,_,_,_,hw,hfac,_,_⟩ := ha
  obtain ⟨right,hr,hrec,hsol⟩ := exists_inverse hc hK
  refine ⟨⟨c,right,hc,hr,?_,hrec,hsol⟩⟩
  rintro ⟨σ,x⟩ hσ
  change σ ≤ 0 at hσ
  rcases hσ.eq_or_lt with rfl | hn
  · simp [PhysicalTimes.wStart, hw, WaveSplice.drop, LocalProfile.Curve.ds, Interaction.shock,
      velocity, pressure, entropy]
  · simp [left, PhysicalTimes.wStart, hw, WaveSplice.drop, hn, LocalProfile.Curve.ds,
      Interaction.shock, max_eq_left (neg_nonneg.mpr hn.le), hfac]

namespace Chart

variable (e : Chart a)

theorem right_zero : ∀ᶠ x in 𝓝 base, e.right (0,x) = x := by
  have ht : Tendsto (fun x : State => ((0 : ℝ),x)) (𝓝 base) (𝓝 (0,base)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  simpa using ht.eventually e.recover

@[simp] theorem right_base : e.right (0,base) = base := e.right_zero.self_of_nhds

theorem right_wStart : ∀ᶠ q : ℝ × State in 𝓝 (0,base), q.1 ≤ 0 →
    e.right (q.1,PhysicalTimes.wStart a q) = q.2 := by
  filter_upwards [e.recover] with q hq hσ
  rwa [← e.physical q hσ]

theorem wStart_right : ∀ᶠ q : ℝ × State in 𝓝 (0,base), q.1 ≤ 0 →
    PhysicalTimes.wStart a (q.1,e.right q) = q.2 := by
  filter_upwards [e.solve] with q hq hσ
  rwa [← e.physical (q.1,e.right q) hσ]

/-- Reanchor a signed-strength coefficient on the smooth extension. -/
theorem coefficient {f : ℝ × State → ℝ} (hf : ContDiffAt ℝ ∞ f (0,base)) :
    ∃ g : ℝ × State → ℝ, ContDiffAt ℝ ∞ g (0,base) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base), g (q.1,left e.c a.z.factor q) = f q := by
  let T := fun q : ℝ × State => (q.1,e.right q)
  have ht : ContDiffAt ℝ ∞ T (0,base) := contDiffAt_fst.prodMk e.smooth
  have hf' : ContDiffAt ℝ ∞ f (T (0,base)) := by simpa [T] using hf
  refine ⟨f ∘ T, hf'.comp _ ht, ?_⟩
  filter_upwards [e.recover] with q hq
  simp only [Function.comp_apply, T, hq]

/-- The reference pressure is independent of the wave strength and state. -/
theorem coefficient_ref {p : ℝ} {f : ℝ × ℝ × State → ℝ}
    (hf : ContDiffAt ℝ ∞ f (0,p,base)) :
    ∃ g : ℝ × ℝ × State → ℝ, ContDiffAt ℝ ∞ g (0,p,base) ∧
      ∀ᶠ q : ℝ × ℝ × State in 𝓝 (0,p,base),
        g (q.1,q.2.1,left e.c a.z.factor (q.1,q.2.2)) = f q := by
  let T := fun q : ℝ × ℝ × State => (q.1,q.2.1,e.right (q.1,q.2.2))
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × State => (q.1,q.2.2)) (0,p,base) :=
    contDiffAt_fst.prodMk contDiffAt_snd.snd
  have ht : ContDiffAt ℝ ∞ T (0,p,base) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (e.smooth.comp (0,p,base) hw))
  have hf' : ContDiffAt ℝ ∞ f (T (0,p,base)) := by simpa [T] using hf
  refine ⟨f ∘ T, hf'.comp _ ht, ?_⟩
  filter_upwards [hw.continuousAt.tendsto.eventually e.recover] with q hq
  simp only [Function.comp_apply, T, hq]

open Interaction PhysicalTimes

/-- Change from signed strength to shock size. At nonnegative strengths
the cubic prefactor vanishes regardless of the choice of left state. -/
private theorem to_shock_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {U : ℝ × E → E} {b f : ℝ × E → ℝ} (hb : ContDiffAt ℝ ∞ b (0,x))
    (h : ∀ᶠ q : ℝ × E in 𝓝 (0,x), q.1 ≤ 0 → b (q.1,U q) = f q) :
    ∃ g : ℝ × E → ℝ, ContDiffAt ℝ ∞ g (0,x) ∧
      ∀ᶠ q : ℝ × E in 𝓝 (0,x), shock q.1 ^ 3 * f q = shock q.1 ^ 3 * g (shock q.1,U q) := by
  let N := fun q : ℝ × E => (-q.1,q.2)
  have hb' : ContDiffAt ℝ ∞ b (N (0,x)) := by simpa [N] using hb
  refine ⟨b ∘ N, hb'.comp _ (contDiffAt_fst.neg.prodMk contDiffAt_snd), ?_⟩
  filter_upwards [h] with q hq
  rcases le_total q.1 0 with hn | hp
  · simp only [shock, max_eq_left (neg_nonneg.mpr hn), Function.comp_apply, N, neg_neg, hq hn]
  · simp [shock, max_eq_right (neg_nonpos.mpr hp)]

include e

/-- Physical cubic product in the coordinates used by `Interaction.Cubic`. -/
theorem cubic {f : ℝ × State → ℝ} (hf : ContDiffAt ℝ ∞ f (0,base)) :
    ∃ g : ℝ × State → ℝ, ContDiffAt ℝ ∞ g (0,base) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base),
        shock q.1 ^ 3 * f q = shock q.1 ^ 3 * g (shock q.1,wStart a q) := by
  obtain ⟨b,hb,h⟩ := e.coefficient hf
  apply to_shock_size (U := wStart a) hb
  filter_upwards [h] with q hq hn
  rwa [← e.physical q hn]

/-- Reanchor the cubic product with a moving pressure reference. The
argument of the resulting factor is (shock size, reference, left state). -/
theorem cubic_ref {p : ℝ} {f : ℝ × ℝ × State → ℝ}
    (hf : ContDiffAt ℝ ∞ f (0,p,base)) :
    ∃ g : ℝ × ℝ × State → ℝ, ContDiffAt ℝ ∞ g (0,p,base) ∧
      ∀ᶠ q : ℝ × ℝ × State in 𝓝 (0,p,base),
        shock q.1 ^ 3 * f q =
          shock q.1 ^ 3 * g (shock q.1,q.2.1,wStart a (q.1,q.2.2)) := by
  obtain ⟨b,hb,h⟩ := e.coefficient_ref hf
  apply to_shock_size (U := fun q => (q.2.1,wStart a (q.1,q.2.2))) hb
  filter_upwards [h] with q hq hn
  rwa [← e.physical (q.1,q.2.2) hn]

end Chart

/-- The left-to-right entropy jump evaluated at the actual initial state
of the w-wave, including the zero jump on rarefactions. -/
theorem entropy_jump (ha : a.SmoothBranches) (hK : ContDiffAt ℝ ∞ a.z.factor (0,base)) :
    ∃ s : ℝ × State → ℝ, ContDiffAt ℝ ∞ s (0,base) ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base),
        entropy q.2 - entropy (PhysicalTimes.wStart a q) =
          Interaction.shock q.1 ^ 3 * s (Interaction.shock q.1,PhysicalTimes.wStart a q) := by
  obtain ⟨e⟩ := exists_chart ha hK
  obtain ⟨_,_,_,_,_,_,_,_,hfac,_⟩ := ha
  have hw : ContDiffAt ℝ ∞ a.w.factor (0,base) := hfac.symm ▸ hK.neg
  obtain ⟨s,hs,h⟩ := e.cubic hw
  refine ⟨s,hs,?_⟩
  filter_upwards [h] with q hq
  rw [← hq]
  simp [PhysicalTimes.wStart, entropy, LocalProfile.Curve.ds]

end Reanchor

end PeriodicEuler
end
end
