-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasSolver

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology
namespace PeriodicEuler
namespace SingleSolver
open PhysicalTimes

set_option autoImplicit false

variable {G : Gas} {base : State}

/-- Exact strengths and entropy increments for a pair joined by just one
wave. The strength is signed, with no restriction on its sign or size. -/
structure Recovers (m : GasSolver G base) (x y : State) : Prop where
  z : ∀ {σ : ℝ}, zEnd m.curves (σ,x) = y →
    m.F.α x y = σ ∧ m.F.β x y = 0 ∧ m.F.k x y = 0 ∧
    m.F.sz x y = entropy y - entropy x ∧ m.F.sw x y = 0 ∧
    m.F.sz x y = m.curves.z.ds σ x
  w : ∀ {σ : ℝ}, wStart m.curves (σ,y) = x →
    m.F.α x y = 0 ∧ m.F.β x y = σ ∧ m.F.k x y = 0 ∧
    m.F.sz x y = 0 ∧ m.F.sw x y = entropy y - entropy x ∧
    m.F.sw x y = m.curves.w.ds σ y
  contact : velocity x = velocity y → pressure x = pressure y →
    m.F.α x y = 0 ∧ m.F.β x y = 0 ∧ m.F.k x y = entropy y - entropy x ∧
    m.F.sz x y = 0 ∧ m.F.sw x y = 0

/-- Compare any candidate tending to zero with the selected pressure root. -/
private theorem test_root (m : GasSolver G base) (gas : G.Regular base)
    {b : State × State → ℝ} (hb : Tendsto b (𝓝 (base,base)) (𝓝 0)) :
    ∀ᶠ q in 𝓝 (base,base), m.curves.residual (q,b q) = 0 → m.F.β q.1 q.2 = b q := by
  obtain ⟨f, _, _, _, uniq⟩ := m.curves.implicit_beta gas
  filter_upwards [(tendsto_id.prodMk_nhds m.solves.small).eventually uniq,
    m.solves.pressure_jump, (tendsto_id.prodMk_nhds hb).eventually uniq] with q hF hp h
  have he : f q = m.F.β q.1 q.2 := hF.mp (by
    simp only [LocalProfile.Curves.residual, id_eq, Function.uncurry, RiemannSolver.β,
      sub_sub_cancel]
    exact sub_eq_zero.mpr hp.symm)
  exact fun hr => he.symm.trans (h.mp hr)

/-- The only candidates needed for β are zero and the full velocity jump.
Both are small uniformly in the pair, including on rarefaction curves. -/
theorem recovers (m : GasSolver G base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), Recovers m q.1 q.2 := by
  have gas := m.estimates.regular base (mem_closedBall_self m.positive.le)
  have du : Tendsto (fun q : State × State => velocity q.2 - velocity q.1)
      (𝓝 (base,base)) (𝓝 0) := by
    have hu : ContinuousAt velocity base := continuousAt_fst
    simpa using (hu.tendsto.comp (continuousAt_snd (p := (base,base))).tendsto).sub
      (hu.tendsto.comp (continuousAt_fst (p := (base,base))).tendsto)
  filter_upwards [test_root m gas tendsto_const_nhds, test_root m gas du,
    m.solves.contact gas, m.solves.z_jump, m.solves.w_jump,
    continuousAt_fst.tendsto.eventually m.curves.z.zero,
    continuousAt_snd.tendsto.eventually m.curves.w.zero] with q rz rwave hc hz hw ez ew
  have hu : m.F.α q.1 q.2 + m.F.β q.1 q.2 = velocity q.2 - velocity q.1 := by
    unfold RiemannSolver.α RiemannSolver.β
    ring
  have hs : m.F.sz q.1 q.2 + m.F.k q.1 q.2 + m.F.sw q.1 q.2 =
      entropy q.2 - entropy q.1 := by
    unfold RiemannSolver.sz RiemannSolver.k RiemannSolver.sw
    ring
  constructor
  · intro σ h
    have hv : velocity q.2 - velocity q.1 = σ := by rw [← h]; exact add_sub_cancel_left _ _
    have hp : pressure q.2 - pressure q.1 = m.curves.z.dp (σ,q.1) := by
      rw [← h]; exact add_sub_cancel_left _ _
    have he : entropy q.2 - entropy q.1 = m.curves.z.ds σ q.1 := by
      rw [← h]; exact add_sub_cancel_left _ _
    have hβ : m.F.β q.1 q.2 = 0 := rz (by
      rw [LocalProfile.Curves.residual, sub_zero, hv, ew, add_zero, hp, sub_self])
    rw [hβ, add_zero, hv] at hu
    rw [hu] at hz
    have hsw := hw.trans (m.curves.w.ds_rare hβ.ge _)
    exact ⟨hu, hβ, by linarith only [hs, he, hz, hsw], hz.trans he.symm, hsw, hz⟩
  · intro σ h
    have hv : velocity q.2 - velocity q.1 = σ := by rw [← h]; exact sub_sub_cancel _ _
    have hp : pressure q.2 - pressure q.1 = m.curves.w.dp (σ,q.2) := by
      rw [← h]; exact sub_sub_cancel _ _
    have he : entropy q.2 - entropy q.1 = m.curves.w.ds σ q.2 := by
      rw [← h]; exact sub_sub_cancel _ _
    have hβ : m.F.β q.1 q.2 = σ := (rwave (by
      rw [LocalProfile.Curves.residual, sub_sub_cancel, sub_self, ez, zero_add, hv, hp,
        sub_self])).trans hv
    rw [hβ, hv] at hu
    have hα := add_eq_right.mp hu
    rw [hβ] at hw
    have hsz := hz.trans (m.curves.z.ds_rare hα.ge _)
    exact ⟨hα, hβ, by linarith only [hs, he, hw, hsz], hsz, hw.trans he.symm, hw⟩
  · intro hv hp
    obtain ⟨hα,hβ,hsz,hsw,hk⟩ := hc hv hp
    exact ⟨hα,hβ,hk,hsz,hsw⟩

/-- The traces of the middle contact in spatial order. -/
abbrev zTrace (m : GasSolver G base) (x y : State) : State :=
  zEnd m.curves (m.F.α x y,x)

abbrev wTrace (m : GasSolver G base) (x y : State) : State :=
  wStart m.curves (m.F.β x y,y)

/-- The three successive entropy changes are exactly those of the
selected solver, including when any of the three waves vanishes. -/
structure Fan (m : GasSolver G base) (Ω : Set State) (x y : State) : Prop where
  left_mem : x ∈ Ω
  z_mem : zTrace m x y ∈ Ω
  w_mem : wTrace m x y ∈ Ω
  right_mem : y ∈ Ω
  velocity_eq : velocity (zTrace m x y) = velocity (wTrace m x y)
  pressure_eq : pressure (zTrace m x y) = pressure (wTrace m x y)
  sz : m.F.sz x y = entropy (zTrace m x y) - entropy x
  k : m.F.k x y = entropy (wTrace m x y) - entropy (zTrace m x y)
  sw : m.F.sw x y = entropy y - entropy (wTrace m x y)

private theorem ends (a : LocalProfile.Curves G base) :
    Tendsto (zEnd a) (𝓝 (0,base)) (𝓝 base) ∧
    Tendsto (wStart a) (𝓝 (0,base)) (𝓝 base) := by
  have ds {c : ℝ} (b : LocalProfile.Curve base c) :
      Tendsto (fun q : ℝ × State => b.ds q.1 q.2) (𝓝 (0,base)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ × State => Interaction.shock q.1) (0,base) := by
      unfold Interaction.shock
      fun_prop
    simpa [LocalProfile.Curve.ds, Interaction.shock] using
      (hc.tendsto.pow 3).mul b.cont.tendsto
  have h := continuousAt_snd (p := ((0 : ℝ),base))
  have ht := (continuousAt_fst (p := ((0 : ℝ),base))).tendsto
  constructor
  · simpa [a.z.zero.self_of_nhds] using!
      (h.fst.tendsto.add ht).prodMk_nhds
        ((h.snd.fst.tendsto.add a.z.smooth.continuousAt.tendsto).prodMk_nhds
          (h.snd.snd.tendsto.add (ds a.z)))
  · simpa [a.w.zero.self_of_nhds] using!
      (h.fst.tendsto.sub ht).prodMk_nhds
        ((h.snd.fst.tendsto.sub a.w.smooth.continuousAt.tendsto).prodMk_nhds
          (h.snd.snd.tendsto.sub (ds a.w)))

/-- The solver produces a fan inside any prescribed neighbourhood of the base. -/
theorem fan (m : GasSolver G base) {Ω : Set State} (hΩ : Ω ∈ 𝓝 base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), Fan m Ω q.1 q.2 := by
  have hl := (continuousAt_fst (p := (base,base))).tendsto
  have hr := (continuousAt_snd (p := (base,base))).tendsto
  have ha : Tendsto (Function.uncurry m.F.α) (𝓝 (base,base)) (𝓝 0) := by
    have hu : ContinuousAt velocity base := continuousAt_fst
    simpa [Function.uncurry, RiemannSolver.α, RiemannSolver.β] using!
      ((hu.tendsto.comp hr).sub m.solves.small).sub (hu.tendsto.comp hl)
  obtain ⟨hz,hw⟩ := ends m.curves
  have h := eventually_mem_set.mpr hΩ
  filter_upwards [hl.eventually h, hr.eventually h,
    (hz.comp (ha.prodMk_nhds hl)).eventually h,
    (hw.comp (m.solves.small.prodMk_nhds hr)).eventually h,
    m.solves.pressure_jump, m.solves.z_jump, m.solves.w_jump] with q hx hy z w hp hs ht
  have hsz : m.F.sz q.1 q.2 = entropy (zTrace m q.1 q.2) - entropy q.1 :=
    hs.trans (add_sub_cancel_left _ _).symm
  have hsw : m.F.sw q.1 q.2 = entropy q.2 - entropy (wTrace m q.1 q.2) :=
    ht.trans (sub_sub_cancel _ _).symm
  refine ⟨hx,z,w,hy,?_,?_,hsz,?_,hsw⟩
  · change velocity q.1 + m.F.α q.1 q.2 = velocity q.2 - m.F.β q.1 q.2
    rw [RiemannSolver.α, RiemannSolver.β, add_sub_cancel, sub_sub_cancel]
  · change pressure q.1 + m.curves.z.dp (m.F.α q.1 q.2,q.1) =
      pressure q.2 - m.curves.w.dp (m.F.β q.1 q.2,q.2)
    linarith only [hp]
  · unfold RiemannSolver.sz at hsz
    unfold RiemannSolver.sw at hsw
    exact congrArg₂ (· - ·) (sub_right_inj.mp hsw) (sub_left_inj.mp hsz)

private theorem on_square {P : State → State → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ q : State × State in 𝓝 (base,base), P q.1 q.2) :
    ∃ d ∈ Ioo 0 r, ∀ x ∈ closedBall base d, ∀ y ∈ closedBall base d, P x y := by
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hr hs)
  refine ⟨d,⟨hd,hd'.trans_le (min_le_left _ _)⟩,fun x hx y hy =>
    sub (show (x,y) ∈ closedBall (base,base) s from ?_)⟩
  rw [mem_closedBall, Prod.dist_eq]
  exact (max_le hx hy).trans (hd'.le.trans (min_le_right _ _))

/-- With the output ball fixed, one smaller input radius works for all pairs. -/
theorem fan_radius (m : GasSolver G base) {r : ℝ} (hr : 0 < r) :
    ∃ d ∈ Ioo 0 r, ∀ x ∈ closedBall base d, ∀ y ∈ closedBall base d,
      Fan m (closedBall base r) x y :=
  on_square hr (fan m (closedBall_mem_nhds base hr))

/-- The larger ball recovers every individual wave. For inputs in the
smaller ball this applies to all three consecutive pairs of the fan. -/
theorem exists_radii (m : GasSolver G base) :
    ∃ r ∈ Ioo 0 m.radius,
      (∀ x ∈ closedBall base r, ∀ y ∈ closedBall base r, Recovers m x y) ∧
      ∃ d ∈ Ioo 0 r, ∀ x ∈ closedBall base d, ∀ y ∈ closedBall base d,
        Fan m (closedBall base r) x y := by
  obtain ⟨r,hr,h⟩ := on_square m.positive (recovers m)
  exact ⟨r,hr,h,fan_radius m hr.1⟩

end SingleSolver
end PeriodicEuler
end
end
