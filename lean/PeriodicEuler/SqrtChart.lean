-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ActualPhi
public import PeriodicEuler.FlightWidth

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # The square root of sound speed in pressure primitive coordinates

The coordinate change keeps entropy fixed. Its horizontal derivative is
the reciprocal sound speed, so the derivative of the inverse is the sound
speed. The positive pressure slope therefore gives a positive horizontal
slope of the square root, uniformly on a smaller chart. -/

namespace Width

open ActualPhi

variable {G : Gas} {base : State}

/-- The fundamental theorem at the base pressure, with entropy fixed. -/
theorem primitive_deriv_base (gas : G.Regular base) :
    HasDerivAt (fun p => primitive G (pressure base) p (entropy base))
      (G.soundSpeed base)⁻¹ (pressure base) := by
  let f := fun p => (G.soundSpeed (velocity base,p,entropy base))⁻¹
  have ht : Tendsto (fun p => (velocity base,p,entropy base)) (𝓝 (pressure base)) (𝓝 base) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hc : ∀ᶠ p in 𝓝 (pressure base), ContinuousAt f p := by
    filter_upwards [ht.eventually gas.eventually_regular] with p hp
    exact (hp.soundSpeed_smooth.continuousAt.inv₀ hp.soundSpeed_pos.ne').comp
      (f := fun t => (velocity base,t,entropy base)) (by fun_prop)
  obtain ⟨V,hV,ho,ha⟩ := _root_.mem_nhds_iff.mp hc
  exact intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
    (ContinuousAt.stronglyMeasurableAtFilter ho (fun p hp => hV hp) _ ha) hc.self_of_nhds

private def coordinates (G : Gas) (base : State) (z : ℝ × ℝ) :=
  (primitive G (pressure base) z.1 z.2,z.2)

private theorem smooth_coordinates (gas : G.Regular base) :
    ContDiffAt ℝ ∞ (coordinates G base) base.2 :=
  ((smooth_primitive gas).comp base.2
    (f := fun z => (pressure base,z)) (contDiffAt_const.prodMk contDiffAt_id)).prodMk
    contDiffAt_snd

/-- The two local inverse identities, on the primitive side and the pressure side. -/
theorem pressure_inverse (gas : G.Regular base) :
    ∃ P : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ P (0,entropy base) ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ),entropy base), primitive G (pressure base) (P q) q.2 = q.1) ∧
      ∀ᶠ z in 𝓝 base.2, P (primitive G (pressure base) z.1 z.2,z.2) = z.1 := by
  let F := coordinates G base
  have hf := smooth_coordinates gas
  have h0 : F base.2 = (0,entropy base) := Prod.ext (primitive_self ..) rfl
  let D := fderiv ℝ (fun z => (F z).1) base.2
  have hd : HasFDerivAt (fun z => (F z).1) D base.2 :=
    (hf.fst.differentiableAt (by simp)).hasFDerivAt
  have ha : HasDerivAt (fun p => (p,entropy base)) (1,0) (pressure base) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have haxis : D (1,0) = (G.soundSpeed base)⁻¹ :=
    (hd.comp_hasDerivAt_of_eq _ ha rfl).unique (primitive_deriv_base gas)
  let L := D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    rintro ⟨p,s⟩ hs
    change (D (p,s),s) = (0,0) at hs
    obtain ⟨hp,rfl⟩ := Prod.mk.inj hs
    have hz : p • D (1,0) = 0 := by rw [← map_smul]; simpa using hp
    rw [haxis] at hz
    have := (smul_eq_zero.mp hz).resolve_right (inv_ne_zero gas.soundSpeed_pos.ne')
    subst p
    rfl
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  have hL : HasFDerivAt F (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) base.2 :=
    hd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := base.2))
  let e := hf.toOpenPartialHomeomorph F hL (by simp)
  have hs : base.2 ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hL (by simp)
  have ht : (0,entropy base) ∈ e.target := h0 ▸ (show F base.2 ∈ e.target from e.map_source hs)
  have he : ContDiffAt ℝ ∞ e.symm (F base.2) := hf.to_localInverse hL (by simp)
  rw [h0] at he
  refine ⟨fun q => (e.symm q).1,he.fst,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds ht] with q hq
    have h : F (e.symm q) = q := e.right_inv hq
    have hS := congrArg Prod.snd h
    change (e.symm q).2 = q.2 at hS
    rw [← hS]
    exact congrArg Prod.fst h
  · filter_upwards [e.open_source.mem_nhds hs] with z hz
    exact congrArg Prod.fst (e.left_inv hz)

/-- Evaluate √c at the pressure recovered from (φ,S). -/
def sqrtSound (G : Gas) (P : ℝ × ℝ → ℝ) (s x : ℝ) :=
  Real.sqrt (G.soundSpeed (0,P (x,s),s))

private theorem sqrtSound_smooth_pos (gas : G.Regular base) {P : ℝ × ℝ → ℝ}
    (hp : ContDiffAt ℝ ∞ P (0,entropy base)) (h0 : P (0,entropy base) = pressure base)
    (hi : ∀ᶠ q in 𝓝 ((0 : ℝ),entropy base), primitive G (pressure base) (P q) q.2 = q.1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sqrtSound G P q.2 q.1) (0,entropy base) ∧
      0 < deriv (sqrtSound G P (entropy base)) 0 := by
  let y := fun q : ℝ × ℝ => (velocity base,P q,q.2)
  have hy : y (0,entropy base) = base := by
    unfold y
    rw [h0]
    rfl
  have hc : ContDiffAt ℝ ∞ G.soundSpeed (y (0,entropy base)) :=
    hy.symm ▸ gas.soundSpeed_smooth
  have hpos : 0 < G.soundSpeed (y (0,entropy base)) := hy.symm ▸ gas.soundSpeed_pos
  refine ⟨(hc.comp _ (f := y) (contDiffAt_const.prodMk (hp.prodMk contDiffAt_snd))).sqrt
    hpos.ne',?_⟩
  have ht : ContinuousAt (fun x => (x,entropy base)) (0 : ℝ) :=
    continuousAt_id.prodMk continuousAt_const
  have hf : HasDerivAt (fun p => primitive G (pressure base) p (entropy base))
      (G.soundSpeed base)⁻¹ (P (0,entropy base)) := by
    rw [h0]
    exact primitive_deriv_base gas
  have hd : HasDerivAt (fun x => P (x,entropy base)) (G.soundSpeed base) 0 := by
    have hct : ContinuousAt (fun x => P (x,entropy base)) (0 : ℝ) :=
      hp.continuousAt.comp (f := fun x => (x,entropy base)) ht
    exact (HasDerivAt.of_local_left_inverse hct hf
      (inv_ne_zero gas.soundSpeed_pos.ne') (ht.tendsto.eventually hi)).congr_deriv (inv_inv _)
  let c := fun p => G.soundSpeed (velocity base,p,entropy base)
  have hcp : 0 < deriv c (pressure base) := gas.soundSpeed_pressure_pos
  have hdc : HasDerivAt c (deriv c (pressure base)) (P (0,entropy base)) := by
    rw [h0]
    exact (differentiableAt_of_deriv_ne_zero hcp.ne').hasDerivAt
  have hdg := hdc.comp (h := fun x => P (x,entropy base)) 0 hd
  have hg := (hdg.sqrt hpos.ne').deriv
  rw [show deriv (sqrtSound G P (entropy base)) 0 = _ from hg]
  exact div_pos (mul_pos hcp gas.soundSpeed_pos) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos))

/-- On a common ball, the value and the horizontal derivative have one
Lipschitz constant. The ball may be required to lie in any given neighborhood. -/
theorem SqrtChart.of_smooth {g : ℝ → ℝ → ℝ} {a : ℝ × ℝ} {V : Set (ℝ × ℝ)}
    (hg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => g q.2 q.1) a)
    (hp : 0 < deriv (g a.2) a.1) (hV : V ∈ 𝓝 a) :
    ∃ r > 0, closedBall a r ⊆ V ∧ ∃ M lo hi : ℝ, 0 < lo ∧
      SqrtChart (closedBall a r) g M ∧
      ∀ x s, (x,s) ∈ closedBall a r → deriv (g s) x ∈ Icc lo hi := by
  let F := fun q : ℝ × ℝ => g q.2
  let D := fun q : ℝ × ℝ => deriv (g q.2) q.1
  have hF : ContDiffAt ℝ ∞ F.uncurry (a,a.1) :=
    hg.comp (a,a.1) (f := fun w : (ℝ × ℝ) × ℝ => (w.2,w.1.2)) (by fun_prop)
  have hd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ (F q) q.1) a :=
    ContDiffAt.fderiv (f := F) (g := Prod.fst) hF contDiffAt_fst (by simp)
  have hD : ContDiffAt ℝ 1 D a := hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hg1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => g q.2 q.1) a := hg.of_le (by simp)
  obtain ⟨M,W,hW,hl⟩ := (hg1.prodMk hD).exists_lipschitzOnWith
  have hs : ∀ᶠ q in 𝓝 a, D q ∈ Icc (D a / 2) (D a + 1) :=
    hD.continuousAt.eventually (Icc_mem_nhds (half_lt_self hp) (lt_add_one _))
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (inter_mem hW ((hg1.eventually (by simp)).and hs)))
  have bound {x y s t : ℝ} (hx : (x,s) ∈ closedBall a r) (hy : (y,t) ∈ closedBall a r) :
      |g s x - g t y| ≤ M * (|x - y| + |s - t|) ∧
      |deriv (g s) x - deriv (g t) y| ≤ M * (|x - y| + |s - t|) := by
    have hb := hl.dist_le_mul _ (h hx).2.1 _ (h hy).2.1
    simp only [Prod.dist_eq, Real.dist_eq] at hb
    exact max_le_iff.mp (hb.trans (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
      M.coe_nonneg))
  refine ⟨r,hr,fun _ hx => (h hx).1,M,D a / 2,D a + 1,half_pos hp,
    ⟨M.coe_nonneg,fun hx hy => (bound hx hy).1,?_,fun hx hy => (bound hx hy).2⟩,
    fun _ _ hx => (h hx).2.2.2⟩
  intro x s hx
  exact (h hx).2.2.1.differentiableAt_one.comp x (f := fun t => (t,s)) (by fun_prop)

/-- The same radius works for the state and the horizontal displacement.
Use continuity of the joint map at (base,0), so the conclusion includes
both endpoints of every displaced segment. -/
private theorem state_margin (gas : G.Regular base) {P : ℝ × ℝ → ℝ}
    (hi : ∀ᶠ z in 𝓝 base.2, P (primitive G (pressure base) z.1 z.2,z.2) = z.1)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ∈ 𝓝 ((0 : ℝ),entropy base)) :
    ∃ δ > 0, (∀ z ∈ closedBall base δ, P (phi G (pressure base) z,entropy z) = pressure z) ∧
      ∀ z ∈ closedBall base δ, ∀ u : ℝ, |u| ≤ δ →
        (phi G (pressure base) z + u,entropy z) ∈ Ω := by
  let w := fun q : State × ℝ => (phi G (pressure base) q.1 + q.2,entropy q.1)
  have hs : Tendsto (fun q : State × ℝ => q.1.2) (𝓝 (base,0)) (𝓝 base.2) :=
    continuousAt_fst.snd
  have hc : ContinuousAt (fun q : State × ℝ => coordinates G base q.1.2) (base,0) :=
    (smooth_coordinates gas).continuousAt.tendsto.comp hs
  have hw : ContinuousAt w (base,0) := (hc.fst.add continuousAt_snd).prodMk hc.snd
  have he : w (base,0) = (0,entropy base) := by simp [w, phi]
  have ht : Tendsto w (𝓝 (base,0)) (𝓝 (0,entropy base)) := he ▸ hw.tendsto
  obtain ⟨δ,hδ,h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hs.eventually hi).and (ht.eventually hΩ))
  have hm {z : State} {u : ℝ} (hz : z ∈ closedBall base δ) (hu : |u| ≤ δ) :
      (z,u) ∈ closedBall (base,0) δ := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le hz hu
  exact ⟨δ,hδ,fun _ hz => (h (hm hz (u := 0) (by simpa using hδ.le))).1,
    fun _ hz _ hu => (h (hm hz hu)).2⟩

/-- The pressure inverse and the analytic inputs for a width estimate.
The outer ball is in (φ,S). The inner state ball has radius δ, also
reserved for horizontal translations in the outer ball. -/
structure PhysicalChart (G : Gas) (base : State) where
  P : ℝ × ℝ → ℝ
  smooth : ContDiffAt ℝ ∞ P (0,entropy base)
  r : ℝ
  radius_pos : 0 < r
  solves : ∀ q ∈ closedBall ((0 : ℝ),entropy base) r,
    primitive G (pressure base) (P q) q.2 = q.1
  regular : ∀ q ∈ closedBall ((0 : ℝ),entropy base) r,
    G.Regular (velocity base,P q,q.2)
  cMin : ℝ
  cMax : ℝ
  min_pos : 0 < cMin
  speed : ∀ q ∈ closedBall ((0 : ℝ),entropy base) r,
    G.soundSpeed (velocity base,P q,q.2) ∈ Icc cMin cMax
  M : ℝ
  chart : SqrtChart (closedBall ((0 : ℝ),entropy base) r) (sqrtSound G P) M
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  slope : ∀ x s, (x,s) ∈ closedBall ((0 : ℝ),entropy base) r →
    deriv (sqrtSound G P s) x ∈ Icc lo hi
  δ : ℝ
  small_pos : 0 < δ
  recover : ∀ z ∈ closedBall base δ, P (phi G (pressure base) z,entropy z) = pressure z
  margin : ∀ z ∈ closedBall base δ, ∀ u : ℝ, |u| ≤ δ →
    (phi G (pressure base) z + u,entropy z) ∈ closedBall ((0 : ℝ),entropy base) r

end Width

open Width ActualPhi

variable {G : Gas} {base : State}

/-- A single chart for the width lemma, with constants depending only on
the regular gas at the reference state. -/
theorem Gas.Regular.exists_sqrtChart (gas : G.Regular base) :
    Nonempty (Width.PhysicalChart G base) := by
  obtain ⟨P,hp,hi,hr⟩ := pressure_inverse gas
  have h0 : P (0,entropy base) = pressure base := by
    rw [← primitive_self G (pressure base) (entropy base)]
    exact hr.self_of_nhds
  obtain ⟨hg,hd⟩ := sqrtSound_smooth_pos gas hp h0 hi
  let a := ((0 : ℝ),entropy base)
  let y := fun q : ℝ × ℝ => (velocity base,P q,q.2)
  have he : y a = base := by
    unfold y a
    rw [h0]
    rfl
  have hy : ContinuousAt y a := continuousAt_const.prodMk (hp.continuousAt.prodMk continuousAt_snd)
  have ht : Tendsto y (𝓝 a) (𝓝 base) := he ▸ hy.tendsto
  have hs := (gas.soundSpeed_smooth.continuousAt.tendsto.comp ht).eventually
    (Icc_mem_nhds (half_lt_self gas.soundSpeed_pos) (lt_add_one _))
  obtain ⟨r,hpos,hsub,M,lo,hi',hlo,hc,hsl⟩ :=
    SqrtChart.of_smooth (g := sqrtSound G P) hg hd
      (hi.and ((ht.eventually gas.eventually_regular).and hs))
  obtain ⟨δ,hδ,hrec,hm⟩ := state_margin gas hr (closedBall_mem_nhds _ hpos)
  exact ⟨{
    P := P
    smooth := hp
    r := r
    radius_pos := hpos
    solves := fun _ hq => (hsub hq).1
    regular := fun _ hq => (hsub hq).2.1
    cMin := G.soundSpeed base / 2
    cMax := G.soundSpeed base + 1
    min_pos := half_pos gas.soundSpeed_pos
    speed := fun _ hq => (hsub hq).2.2
    M := M
    chart := hc
    lo := lo
    hi := hi'
    lo_pos := hlo
    slope := hsl
    δ := δ
    small_pos := hδ
    recover := hrec
    margin := hm
  }⟩

namespace Width.PhysicalChart

variable (a : PhysicalChart G base)

abbrev Ω := closedBall ((0 : ℝ),entropy base) a.r
abbrev g := sqrtSound G a.P

theorem pressure_base : a.P (0,entropy base) = pressure base := by
  simpa only [phi, primitive_self] using a.recover base (mem_closedBall_self a.small_pos.le)

theorem lo_le_hi : a.lo ≤ a.hi :=
  let h := a.slope 0 (entropy base) (mem_closedBall_self a.radius_pos.le)
  h.1.trans h.2

theorem hi_pos : 0 < a.hi := a.lo_pos.trans_le a.lo_le_hi

theorem deriv_pos {x s : ℝ} (hx : (x,s) ∈ a.Ω) : 0 < deriv (a.g s) x :=
  a.lo_pos.trans_le (a.slope x s hx).1

theorem actual {z : State} (hz : z ∈ closedBall base a.δ) :
    (phi G (pressure base) z,entropy z) ∈ a.Ω := by
  simpa using a.margin z hz 0 (by simpa using a.small_pos.le)

theorem value {z : State} (hz : z ∈ closedBall base a.δ) :
    a.g (entropy z) (phi G (pressure base) z) = Real.sqrt (G.soundSpeed z) := by
  unfold g sqrtSound
  rw [a.recover z hz]
  rfl

theorem speed_mem {z : State} (hz : z ∈ closedBall base a.δ) :
    G.soundSpeed z ∈ Icc a.cMin a.cMax := by
  have hs := a.speed _ (a.actual hz)
  rw [a.recover z hz] at hs
  exact hs

theorem max_pos : 0 < a.cMax :=
  let h := a.speed_mem (mem_closedBall_self a.small_pos.le)
  a.min_pos.trans_le (h.1.trans h.2)

/-- No restriction on the number or kinds of waves is needed for the chart. -/
theorem inChart {p : WaveRow} (states : ∀ i ≤ p.size, p.state i ∈ closedBall base a.δ)
    (small : p.Vw ≤ a.δ) :
    p.InChart (phi G (pressure base)) G.soundSpeed a.Ω a.g :=
  ⟨fun i hi u hu => a.margin _ (states i hi) u (hu.trans small),
    fun i hi => a.value (states i hi)⟩

/-- The normalization used in the width functional works for any sound cap. -/
theorem scaled_slope (cMax x s : ℝ) (hx : (x,s) ∈ a.Ω) :
    2 * Real.sqrt cMax * deriv (a.g s) x ∈
      Icc (2 * Real.sqrt cMax * a.lo) (2 * Real.sqrt cMax * a.hi) := by
  have h : 0 ≤ 2 * Real.sqrt cMax := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (a.slope x s hx).1 h,
    mul_le_mul_of_nonneg_left (a.slope x s hx).2 h⟩

/-- Choose the error constants once B and the variation multiplier H are fixed.
Neither constant depends on the mesh, the sound amplitude or the row. -/
def flightBounds (B : ℝ) {A ε H : ℝ} (hA : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hH : 0 ≤ H) :
    FlightBounds :=
  let L := max H (max (Subflight.speedConstant a.cMax B H) (2 * Real.sqrt a.cMax * (a.M * B)))
  let C := max (2 * Real.sqrt a.cMax * a.hi) (2 * L * (1 + L))
  {
    speed := G.soundSpeed
    φ := phi G (pressure base)
    Ω := a.Ω
    g := a.g
    cMax := a.cMax
    A := A
    ε := ε
    B := B
    H := H
    M := a.M
    L := L
    c := 2 * Real.sqrt a.cMax * a.lo
    C := C
    max_nonneg := a.max_pos.le
    sound := hA
    mesh := hε
    chart := a.chart
    slope := fun x s hx =>
      let h := a.scaled_slope a.cMax x s hx
      ⟨h.1,h.2.trans (le_max_left _ _)⟩
    H_nonneg := hH
    H_le := le_max_left _ _
    speed_le := (le_max_left _ _).trans (le_max_right _ _)
    sum_le := (le_max_right _ _).trans (le_max_right _ _)
    c_pos := mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr a.max_pos)) a.lo_pos
    c_le := (mul_le_mul_of_nonneg_left a.lo_le_hi (by positivity)).trans (le_max_left _ _)
    error_le := le_max_right _ _
  }

variable {p : Subflight} {A ε H b B : ℝ}

/-- The usual variation bound implies the margin as soon as H A is small. -/
theorem laws (hA : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (states : ∀ i ≤ p.n, p.state i ∈ closedBall base a.δ)
    (small : H * A ≤ a.δ) (variation : p.V true + p.V false ≤ H * A)
    (motion : p.Local G.soundSpeed B A ε)
    (waves : p.toRow.Increments (phi G (pressure base)) A B ε) :
    p.Laws (a.flightBounds B hA hε hH) := by
  refine ⟨motion,waves,a.inChart (p := p.toRow) states ?_,variation⟩
  rw [Subflight.toRow_Vw]
  exact (le_add_of_nonneg_right (p.V_nonneg false)).trans (variation.trans small)

private theorem wave_bounds {φ : State → ℝ} {i : ℕ} (hA : A ∈ Icc (0 : ℝ) 1)
    (hb : 1 ≤ b) (h : p.toRow.WaveLaw φ A b i) :
    p.sound i ≤ A ∧ |p.toRow.jump φ i| + |p.toRow.jump entropy i| ≤
      (1 + b) * (p.sound i + p.contact i + p.extra i) := by
  have hw {v d e : ℝ} (hv : |v| ≤ A ∧ |d - v| + e ≤ b * |v| ^ 3) :
      |v| ≤ A ∧ |d| + e ≤ (1 + b) * |v| := by
    have hd := abs_sub_le d v 0
    simp only [sub_zero] at hd
    have hc := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (abs_nonneg v) (hv.1.trans hA.2) (by decide : 3 ≠ 0))
      (zero_le_one.trans hb)
    exact ⟨hv.1,by linarith only [hd,hv.2,hc]⟩
  have hz {v d e : ℝ} (hv : |v| ≤ A ∧ |d + v| + e ≤ b * |v| ^ 3) :
      |v| ≤ A ∧ |d| + e ≤ (1 + b) * |v| := by
    simpa using hw (v := -v) (d := d) (e := e) (by simpa using hv)
  have hn {x y : ℝ} (hn : 0 ≤ y) (hxy : x ≤ b * y) : 0 ≤ A ∧ x ≤ (1 + b) * y :=
    ⟨hA.1,hxy.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hn)⟩
  cases hk : p.kind i <;> cases hf : p.family i <;>
    simp [WaveRow.WaveLaw, WaveRow.jump, Subflight.toRow, Subflight.sound,
      Subflight.velocityJump, Subflight.contact, Subflight.extra, hk, hf] at h ⊢
  all_goals first | exact hw h | exact hz h | exact hn (abs_nonneg _) h | exact hn dist_nonneg h

private theorem enlarge {φ : State → ℝ} (h : p.toRow.Increments φ A b ε) (hB : b ≤ B) :
    p.toRow.Increments φ A B ε := by
  refine ⟨h.one.trans hB,?_,h.mesh⟩
  intro i hi
  have hw := h.waves i hi
  cases hk : p.toRow.kind i <;> simp only [WaveRow.WaveLaw,hk] at hw ⊢
  · exact ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_right hB (by positivity))⟩
  · exact ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_right hB (by positivity))⟩
  · exact hw.trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _))
  · exact hw.trans (mul_le_mul_of_nonneg_right hB dist_nonneg)

/-- Given the constant b in the wave laws, this one constant covers
those laws, the reciprocal root, and all root jumps. -/
def localConstant (b : ℝ) :=
  max b (max (Real.sqrt a.cMin)⁻¹ (a.M * (1 + b)))

/-- Reduce the subflight hypotheses to small states, the variation and
increment estimates, and the actual front and boundary speed laws.
In particular, no separate bound on jumps of √c is required. -/
theorem laws_of_increments (hA : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (states : ∀ i ≤ p.n, p.state i ∈ closedBall base a.δ)
    (small : H * A ≤ a.δ) (variation : p.V true + p.V false ≤ H * A)
    (waves : p.toRow.Increments (phi G (pressure base)) A b ε)
    (hB : a.localConstant b ≤ B)
    (motion : ∀ i < p.n, p.Motion G.soundSpeed B ε i)
    (left : p.Boundary G.soundSpeed B ε 0 0)
    (right : p.Boundary G.soundSpeed B ε (p.n+1) p.n) :
    p.Laws (a.flightBounds B hA hε hH) := by
  obtain ⟨hb,hi,hj⟩ := (show b ≤ B ∧ (Real.sqrt a.cMin)⁻¹ ≤ B ∧ a.M * (1 + b) ≤ B by
    simpa only [localConstant, max_le_iff] using hB)
  have pos (i) (h : i ≤ p.n) : 0 < G.soundSpeed (p.state i) :=
    a.min_pos.trans_le (a.speed_mem (states i h)).1
  have front (i) (h : i < p.n) := wave_bounds hA waves.one (waves.waves i h)
  refine a.laws hA hε hH states small variation
    ⟨pos,?_,?_,fun i h => (front i h).1,motion,left,right⟩ (enlarge waves hb)
  · intro i h
    have hroot := Real.sqrt_pos.mpr (pos i h)
    unfold Subflight.root
    rw [abs_of_pos (inv_pos.mpr hroot)]
    exact ((inv_le_inv₀ hroot (Real.sqrt_pos.mpr a.min_pos)).mpr
      (Real.sqrt_le_sqrt (a.speed_mem (states i h)).1)).trans hi
  · intro i h
    have hl := a.chart.lip (a.actual (states (i+1) h)) (a.actual (states i h.le))
    unfold Subflight.root
    rw [← a.value (states (i+1) h), ← a.value (states i h.le)]
    have hn : 0 ≤ p.sound i + p.contact i + p.extra i := by
      cases hk : p.kind i <;> simp [Subflight.sound, Subflight.contact, Subflight.extra, hk]
    exact hl.trans ((mul_le_mul_of_nonneg_left (front i h).2 a.chart.nonneg).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hj hn))

end Width.PhysicalChart

end PeriodicEuler
end
end
