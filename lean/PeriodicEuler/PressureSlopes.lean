-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private theorem pressure_secant {base : State} {m ε : ℝ}
    (a : LocalProfile.Curve base m) (hε : 0 < ε) :
    ∀ᶠ u : ℝ × State in 𝓝 (0, base),
      ∃ s : ℝ, |s - m| ≤ ε ∧ a.dp u = s * u.1 := by
  let D := fderiv ℝ a.dp (0, base)
  have hd : HasFDerivAt a.dp D (0, base) :=
    (a.smooth.differentiableAt (by simp)).hasFDerivAt
  have hD : HasStrictFDerivAt a.dp D (0, base) :=
    a.smooth.hasStrictFDerivAt hd (by simp)
  have hline : HasDerivAt (fun t : ℝ => (t, base)) ((1 : ℝ), (0 : State)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) base)
  have hDm : D (1, 0) = m := by
    have hd : HasDerivAt (fun t : ℝ => a.dp (t, base)) (D (1, 0)) 0 :=
      hD.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    exact hd.unique a.tangent
  have hsmall : ∀ᶠ p : (ℝ × State) × (ℝ × State) in
      𝓝 (((0 : ℝ), base), ((0 : ℝ), base)),
      ‖a.dp p.1 - a.dp p.2 - D (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖ := by
    exact hD.isLittleO.bound hε
  have hpair : ContinuousAt
      (fun u : ℝ × State => (u, ((0 : ℝ), u.2))) (0, base) := by
    fun_prop
  have hsnd : ContinuousAt (fun u : ℝ × State => u.2) (0, base) :=
    continuous_snd.continuousAt
  filter_upwards [hpair.tendsto.eventually hsmall, hsnd.tendsto.eventually a.zero]
    with u hu hzero
  change a.dp (0, u.2) = 0 at hzero
  change ‖a.dp u - a.dp (0, u.2) - D (u - ((0 : ℝ), u.2))‖ ≤
    ε * ‖u - ((0 : ℝ), u.2)‖ at hu
  have hdif : u - ((0 : ℝ), u.2) = u.1 • ((1 : ℝ), (0 : State)) := by
    apply Prod.ext
    · change u.1 - 0 = u.1 * 1
      simp
    · change u.2 - u.2 = u.1 • (0 : State)
      simp
  have hone : ‖((1 : ℝ), (0 : State))‖ = 1 := by
    simp [Prod.norm_def]
  simp only [hzero, sub_zero, hdif, map_smul, hDm, smul_eq_mul,
    norm_smul, hone, mul_one, Real.norm_eq_abs] at hu
  by_cases ht : u.1 = 0
  · refine ⟨m, ?_, ?_⟩
    · simpa only [sub_self, abs_zero] using hε.le
    · have heq : u = ((0 : ℝ), u.2) := Prod.ext ht rfl
      rw [ht, mul_zero]
      exact (congrArg a.dp heq).trans hzero
  · refine ⟨a.dp u / u.1, ?_, (div_mul_cancel₀ _ ht).symm⟩
    apply le_of_mul_le_mul_right _ (abs_pos.mpr ht)
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ ht, mul_comm m u.1]
    exact hu

private theorem alpha_tendsto_zero {G : Gas} {base : State}
    {a : LocalProfile.Curves G base} {R : RiemannSolver}
    (h : a.Solves R) :
    Tendsto (fun q : State × State => R.α q.1 q.2)
      (𝓝 (base, base)) (𝓝 0) := by
  have hx : Tendsto (fun q : State × State => q.1)
      (𝓝 (base, base)) (𝓝 base) :=
    continuous_fst.continuousAt
  have hy : Tendsto (fun q : State × State => q.2)
      (𝓝 (base, base)) (𝓝 base) :=
    continuous_snd.continuousAt
  have hv : Continuous velocity := by
    change Continuous (fun x : State => x.1)
    exact continuous_fst
  have hvx : Tendsto (fun q : State × State => velocity q.1)
      (𝓝 (base, base)) (𝓝 (velocity base)) :=
    (hv.tendsto base).comp hx
  have hvy : Tendsto (fun q : State × State => velocity q.2)
      (𝓝 (base, base)) (𝓝 (velocity base)) :=
    (hv.tendsto base).comp hy
  have hb : Tendsto (fun q : State × State => R.β q.1 q.2)
      (𝓝 (base, base)) (𝓝 0) := h.small
  have hlim := (hvy.sub hvx).sub hb
  rw [sub_self, sub_zero] at hlim
  have heq : (fun q : State × State => R.α q.1 q.2) =
      (fun q : State × State => velocity q.2 - velocity q.1 - R.β q.1 q.2) := by
    funext q
    unfold RiemannSolver.α RiemannSolver.β
    ring
  rw [heq]
  exact hlim

private theorem pressure_secants_near {G : Gas} {base : State}
    {a : LocalProfile.Curves G base} {R : RiemannSolver}
    (h : a.Solves R) (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base, base),
      ∃ d e : ℝ, G.soundSpeed base / 2 ≤ d ∧ G.soundSpeed base / 2 ≤ e ∧
        pressure q.2 - pressure q.1 = e * R.β q.1 q.2 - d * R.α q.1 q.2 := by
  have hε : 0 < G.soundSpeed base / 2 := half_pos gas.soundSpeed_pos
  have hx : Tendsto (fun q : State × State => q.1)
      (𝓝 (base, base)) (𝓝 base) :=
    continuous_fst.continuousAt
  have hy : Tendsto (fun q : State × State => q.2)
      (𝓝 (base, base)) (𝓝 base) :=
    continuous_snd.continuousAt
  have ha := alpha_tendsto_zero h
  have hb : Tendsto (fun q : State × State => R.β q.1 q.2)
      (𝓝 (base, base)) (𝓝 0) := h.small
  have hz := (ha.prodMk_nhds hx).eventually (pressure_secant a.z hε)
  have hw := (hb.prodMk_nhds hy).eventually (pressure_secant a.w hε)
  filter_upwards [h.pressure_jump, hz, hw] with q hp hzs hws
  obtain ⟨s, hs, hsz⟩ := hzs
  obtain ⟨t, ht, htw⟩ := hws
  change |s - (-G.soundSpeed base)| ≤ G.soundSpeed base / 2 at hs
  change |t - G.soundSpeed base| ≤ G.soundSpeed base / 2 at ht
  change a.z.dp (R.α q.1 q.2, q.1) = s * R.α q.1 q.2 at hsz
  change a.w.dp (R.β q.1 q.2, q.2) = t * R.β q.1 q.2 at htw
  refine ⟨-s, t, ?_, ?_, ?_⟩
  · linarith only [(abs_le.mp hs).2]
  · linarith only [(abs_le.mp ht).1]
  · rw [hp, hsz, htw]
    ring

theorem LocalProfile.Curves.Solves.separated {G : Gas} {base : State}
    {a : LocalProfile.Curves G base} {R : RiemannSolver}
    (h : a.Solves R) (gas : G.Regular base) :
    ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ x ∈ closedBall base r, ∀ y ∈ closedBall base r,
      ∃ d e : ℝ, 0 ≤ d ∧ 0 ≤ e ∧ 2 ≤ C * (d + e) ∧
        pressure y - pressure x = e * R.β x y - d * R.α x y := by
  have hc : 0 < G.soundSpeed base := gas.soundSpeed_pos
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_closedBall.eventually_iff.mp (pressure_secants_near h gas)
  refine ⟨r, hr, max 1 (2 / G.soundSpeed base), le_max_left _ _, ?_⟩
  intro x hx y hy
  have hxy : (x, y) ∈ closedBall (base, base) r := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_closedBall.mp hx) (mem_closedBall.mp hy)
  obtain ⟨d, e, hd, he, hp⟩ := hball hxy
  have hsum : G.soundSpeed base ≤ d + e := by
    linarith only [hd, he]
  refine ⟨d, e, (half_pos hc).le.trans hd, (half_pos hc).le.trans he, ?_, hp⟩
  calc
    2 = 2 / G.soundSpeed base * G.soundSpeed base :=
      (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ max 1 (2 / G.soundSpeed base) * (d + e) :=
      mul_le_mul (le_max_right _ _) hsum hc.le
        (zero_le_one.trans (le_max_left _ _))

end PeriodicEuler
end
end
