-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace PeriodicEuler

private theorem energyChart_slice_deriv {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun v => f (v, z.2)) z.1 = fderiv ℝ f z (1, 0) := by
  have hi : HasDerivAt (fun v : ℝ => (v, z.2)) ((1, 0) : ℝ × ℝ) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hd : HasFDerivAt f (fderiv ℝ f z) (z.1, z.2) :=
    hf.hasFDerivAt
  exact (hd.comp_hasDerivAt z.1 hi).deriv

private theorem energyChart_smooth_volume_deriv {f : ℝ × ℝ → ℝ}
    {V : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hV : IsOpen V) (hz : z ∈ V)
    (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => deriv (fun v => f (v, y.2)) y.1) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (hf.contDiffAt (hV.mem_nhds hz)).fderiv_right (by simp)
  have heval : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y (1, 0)) z :=
    hd.clm_apply contDiffAt_const
  apply heval.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hz] with y hy
  have h := energyChart_slice_deriv
    ((hf.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp))
  exact h

private theorem energyChart_invertible {p : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (hp : ContDiffAt ℝ ∞ p a)
    (hneg : deriv (fun w => p (w, a.2)) a.1 < 0) :
    ∃ D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt (fun y : ℝ × ℝ => (p y, y.2))
        (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a := by
  let F : ℝ × ℝ → ℝ × ℝ := fun y => (p y, y.2)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (fderiv ℝ p a).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hpd : DifferentiableAt ℝ p a := hp.differentiableAt (by simp)
  have hF : ContDiffAt ℝ ∞ F a :=
    hp.prodMk contDiff_snd.contDiffAt
  have hL : HasFDerivAt F L a :=
    hpd.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hne : fderiv ℝ p a (1, 0) ≠ 0 := by
    rw [← energyChart_slice_deriv hpd]
    exact hneg.ne
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    rintro ⟨v, s⟩ hs
    change (fderiv ℝ p a (v, s), s) = (0, 0) at hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨hv, rfl⟩ := hs
    have hz : v • fderiv ℝ p a (1, 0) = 0 := by
      rw [← map_smul]
      simpa using hv
    have := (smul_eq_zero.mp hz).resolve_right hne
    subst v
    rfl
  let D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  refine ⟨D, ?_⟩
  change HasStrictFDerivAt F L a
  apply hF.hasStrictFDerivAt
  all_goals first | exact hL | simp

private theorem energyChart_inverse {p : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (hp : ContDiffAt ℝ ∞ p a)
    (hneg : deriv (fun w => p (w, a.2)) a.1 < 0) :
    let F : ℝ × ℝ → ℝ × ℝ := fun y => (p y, y.2)
    ∃ g : ℝ × ℝ → ℝ × ℝ, g (F a) = a ∧ ContinuousAt g (F a) ∧
      ∀ᶠ q in 𝓝 (F a), F (g q) = q := by
  intro F
  obtain ⟨D, hD⟩ := energyChart_invertible hp hneg
  have hd : HasStrictFDerivAt F (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a := hD
  let φ := hd.toOpenPartialHomeomorph F
  have hsource : a ∈ φ.source := hd.mem_toOpenPartialHomeomorph_source
  have htarget : F a ∈ φ.target := φ.map_source hsource
  refine ⟨φ.symm, φ.left_inv hsource, φ.symm.continuousAt htarget, ?_⟩
  filter_upwards [φ.open_target.mem_nhds htarget] with q hq
  exact φ.right_inv hq

/-- In pressure coordinates the inverse volume chart exists for every gas law
of the introduction. Its value at the base state is the original specific volume. -/
theorem energy_chart (e : ℝ × ℝ → ℝ) (v u S : ℝ) (hv : 0 < v)
    (V : Set (ℝ × ℝ)) (hV : IsOpen V) (ha : (v,S) ∈ V)
    (he : ContDiffOn ℝ ∞ e V) (hc : StrictConvexOn ℝ V e)
    (hsign : ∀ z ∈ V, 0 < deriv (fun s => e (z.1,s)) z.2 ∧
      deriv (fun w => -deriv (fun x => e (x,z.2)) w) z.1 < 0 ∧
      0 < deriv (deriv (fun w => -deriv (fun x => e (x,z.2)) w)) z.1) :
    let b : State := (u,-deriv (fun w => e (w,S)) v,S)
    ∃ G : Gas, G.energy = e ∧ G.volumeAt b = v ∧ G.Regular b := by
  intro b
  let p : ℝ × ℝ → ℝ := fun y => -deriv (fun w => e (w, y.2)) y.1
  have hp : ContDiffAt ℝ ∞ p (v, S) :=
    (energyChart_smooth_volume_deriv hV ha he).neg
  have hneg : deriv (fun w => p (w, S)) v < 0 :=
    (hsign (v, S) ha).2.1
  obtain ⟨g, hg, hgc, hgr⟩ :=
    energyChart_inverse (a := (v, S)) hp hneg
  let G : Gas := { energy := e, vol := fun q => (g q).1 }
  have hg₀ : g b.2 = (v, S) := hg
  have hgc' : ContinuousAt g b.2 := hgc
  have ht : Tendsto g (𝓝 b.2) (𝓝 (v, S)) := by
    simpa only [hg₀] using hgc'.tendsto
  have hr : ∀ᶠ q in 𝓝 b.2, (p (g q), (g q).2) = q := hgr
  have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 (v, S), 0 < y.1 ∧ y ∈ V := by
    have hopen : IsOpen {y : ℝ × ℝ | 0 < y.1} :=
      isOpen_lt continuous_const continuous_fst
    exact (hopen.inter hV).mem_nhds ⟨hv, ha⟩
  refine ⟨G, rfl, congrArg Prod.fst hg₀, ?_⟩
  have hb : G.volumeAt b = v := congrArg Prod.fst hg₀
  refine ⟨hb.symm ▸ hv,⟨V,hV,?_,he,hc,hsign,?_⟩,hgc'.fst⟩
  · rw [hb]
    exact ha
  filter_upwards [ht.eventually hnear, hr] with q hq h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change p (g q) = q.1 at h₁
  change (g q).2 = q.2 at h₂
  change ((g q).1, q.2) ∈ V ∧ 0 < (g q).1 ∧ p ((g q).1, q.2) = q.1
  rw [← h₂]
  exact ⟨hq.2, hq.1, h₁⟩

end PeriodicEuler
end
end
