-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import PeriodicEuler.Charts

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff NNReal
namespace PeriodicEuler
open Budget Metric

/-! Local thermodynamics for Lemma 2.8. The same entropy function and
quadratic constant work for every mean in a conserved-variable ball. -/

variable {G : Gas} {base : State}

/-- Input coordinates are velocity, specific volume and entropy. -/
private def totalMap (G : Gas) (y : State) : State :=
  (y.2.1, y.1, G.energy y.2 + y.1 ^ 2 / 2)

/-- The first two outputs fix volume and velocity. On the remaining axis
the energy derivative is the temperature. -/
private theorem totalMap_regular {a : State} (he : ContDiffAt ℝ ∞ G.energy a.2)
    (ht : 0 < deriv (fun S => G.energy (a.2.1, S)) a.2.2) :
    ContDiffAt ℝ ∞ (totalMap G) a ∧
      ∃ D : State ≃L[ℝ] State, HasFDerivAt (totalMap G) (D : State →L[ℝ] State) a := by
  let E := fun y : State => G.energy y.2 + y.1 ^ 2 / 2
  have hE : ContDiffAt ℝ ∞ E a :=
    (he.comp a contDiffAt_snd).add ((contDiffAt_fst.pow 2).div_const 2)
  refine ⟨contDiffAt_snd.fst.prodMk (contDiffAt_fst.prodMk hE), ?_⟩
  let D := fderiv ℝ E a
  have hd : HasFDerivAt E D a := (hE.differentiableAt (by simp)).hasFDerivAt
  have haxis : D (0, 0, 1) ≠ 0 := by
    have hc : HasDerivAt (fun S => (a.1, a.2.1, S)) (0, 0, 1) a.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have h : deriv (fun S => G.energy (a.2.1, S) + a.1 ^ 2 / 2) a.2.2 = D (0, 0, 1) :=
      (hd.comp_hasDerivAt_of_eq a.2.2 hc rfl).deriv
    rw [← h, deriv_add_const]
    exact ht.ne'
  have hu := hasFDerivAt_fst (𝕜 := ℝ) (p := a)
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (p := a)).fst
  suffices ∃ L : State →L[ℝ] State, HasFDerivAt (totalMap G) L a ∧ Function.Injective L by
    obtain ⟨L, hL, hi⟩ := this
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, hL⟩
  refine ⟨_, hv.prodMk (hu.prodMk hd), (injective_iff_map_eq_zero _).2 ?_⟩
  rintro ⟨u, v, s⟩ h
  change (v, u, D (u, v, s)) = (0, 0, 0) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hs⟩ := h
  have hz : s • D (0, 0, 1) = 0 := by
    rw [← map_smul]
    simpa using hs
  have hzero := (smul_eq_zero.mp hz).resolve_right haxis
  subst s
  rfl

/-- Invert the total energy locally. Smoothness holds at every point of
a neighbourhood since the temperature stays positive there. -/
private theorem local_entropy {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (ha : (G.volumeAt base, entropy base) ∈ V) (he : ContDiffOn ℝ ∞ G.energy V)
    (ht : ∀ z ∈ V, 0 < deriv (fun S => G.energy (z.1, S)) z.2)
    (hv : ContinuousAt G.vol (pressure base, entropy base)) :
    ∃ S : State → ℝ, (∀ᶠ z in 𝓝 base, S (conserved G z) = entropy z) ∧
      ContinuousAt (conserved G) base ∧
      ∀ᶠ q in 𝓝 (conserved G base), ContDiffAt ℝ ∞ S q ∧ (q.1, S q) ∈ V ∧
        G.energy (q.1, S q) + q.2.1 ^ 2 / 2 = q.2.2 := by
  let lift : State → State := fun z => (z.1, G.vol z.2, z.2.2)
  change ContinuousAt G.vol base.2 at hv
  have hl : ContinuousAt lift base :=
    continuousAt_fst.prodMk ((hv.comp continuousAt_snd).prodMk continuousAt_snd.snd)
  have reg (y : State) (hy : y.2 ∈ V) :=
    totalMap_regular (G := G) (a := y) (he.contDiffAt (hV.mem_nhds hy)) (ht _ hy)
  obtain ⟨hf, D, hd⟩ := reg (lift base) ha
  let e := hf.toOpenPartialHomeomorph (totalMap G) hd (by simp)
  have ha' : lift base ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hb : conserved G base ∈ e.target := e.map_source ha'
  refine ⟨fun q => (e.symm q).2.2, ?_, hf.continuousAt.comp hl, ?_⟩
  · filter_upwards [hl.preimage_mem_nhds (e.open_source.mem_nhds ha')] with z hz
    have h := congrArg (fun y : State => y.2.2) (e.left_inv hz)
    exact h
  · have hi : Tendsto e.symm (𝓝 (conserved G base)) (𝓝 (lift base)) :=
      e.tendsto_symm ha'
    have hy' : ∀ᶠ q in 𝓝 (conserved G base), (e.symm q).2 ∈ V :=
      hi (continuousAt_snd.preimage_mem_nhds (hV.mem_nhds ha))
    filter_upwards [e.open_target.mem_nhds hb, hy'] with q hq hy
    obtain ⟨hfg, L, hL⟩ := reg (e.symm q) hy
    have hs : ContDiffAt ℝ ∞ e.symm q := e.contDiffAt_symm hq hL hfg
    have hq' : totalMap G (e.symm q) = q := e.right_inv hq
    have hvol : (e.symm q).2.1 = q.1 := congrArg Prod.fst hq'
    have hu : (e.symm q).1 = q.2.1 := congrArg (fun y : State => y.2.1) hq'
    refine ⟨hs.snd.snd, ?_, ?_⟩
    · rw [← hvol]
      exact hy
    · rw [← hvol, ← hu]
      exact congrArg (fun y : State => y.2.2) hq'

/-- At fixed volume the temperature orders the entropies by their energies. -/
private theorem energy_strictMono {V : Set (ℝ × ℝ)} (hc : Convex ℝ V)
    (ht : ∀ z ∈ V, 0 < deriv (fun S => G.energy (z.1, S)) z.2) (v : ℝ) :
    StrictMonoOn (fun s => G.energy (v, s)) {s | (v, s) ∈ V} := by
  have hv : Convex ℝ {s | (v, s) ∈ V} := by
    intro x hx y hy a b ha hb hab
    have h := hc (x := (v, x)) (y := (v, y)) hx hy ha hb hab
    change (a * v + b * v, a * x + b * y) ∈ V at h
    rwa [← add_mul, hab, one_mul] at h
  refine strictMonoOn_of_deriv_pos hv ?_ ?_
  · intro s hs
    exact (differentiableAt_of_deriv_ne_zero
      (ht (v, s) hs).ne').continuousAt.continuousWithinAt
  · intro s hs
    have h := interior_subset hs
    exact ht (v, s) h

/-- Interpolate two lifted states. Internal and kinetic energies together
are strictly convex, so restoring the interpolated total energy raises entropy. -/
private theorem entropy_strictConcave {V : Set (ℝ × ℝ)} {B : Set State} {S : State → ℝ}
    (hc : StrictConvexOn ℝ V G.energy)
    (ht : ∀ z ∈ V, 0 < deriv (fun s => G.energy (z.1, s)) z.2)
    (hB : Convex ℝ B) (hm : ∀ q ∈ B, (q.1, S q) ∈ V)
    (he : ∀ q ∈ B, G.energy (q.1, S q) + q.2.1 ^ 2 / 2 = q.2.2) :
    StrictConcaveOn ℝ B S := by
  refine ⟨hB, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let w := a • x + b • y
  have hw : w ∈ B := hB hx hy ha.le hb.le hab
  have hs := energy_strictMono hc.1 ht w.1
  have hmem : (w.1, a • S x + b • S y) ∈ V := hc.1 (hm x hx) (hm y hy) ha.le hb.le hab
  apply (hs.lt_iff_lt hmem (hm w hw)).mp
  have hwE := he w hw
  change G.energy (w.1, S w) + (a * x.2.1 + b * y.2.1) ^ 2 / 2 =
    a * x.2.2 + b * y.2.2 at hwE
  rw [← he x hx, ← he y hy] at hwE
  have hk := Even.strictConvexOn_pow (show Even 2 by decide) (by decide)
  have h1 := hm x hx
  have h2 := hm y hy
  have hu : x.2.1 ∈ (univ : Set ℝ) := mem_univ _
  have hv : y.2.1 ∈ (univ : Set ℝ) := mem_univ _
  change G.energy (w.1, a * S x + b * S y) < G.energy (w.1, S w)
  by_cases hp : (x.1, S x) = (y.1, S y)
  · have hu' : x.2.1 ≠ y.2.1 := by
      intro heq
      apply hxy
      refine Prod.ext (Prod.mk.inj hp).1 (Prod.ext heq ?_)
      rw [← he x hx, ← he y hy, hp, heq]
    have he' := hc.convexOn.2 h1 h2 ha.le hb.le hab
    have hk' := hk.2 hu hv hu' ha hb hab
    change G.energy (w.1, a * S x + b * S y) ≤
      a * G.energy (x.1, S x) + b * G.energy (y.1, S y) at he'
    change (a * x.2.1 + b * y.2.1) ^ 2 < a * x.2.1 ^ 2 + b * y.2.1 ^ 2 at hk'
    linarith only [hwE, he', hk']
  · have he' := hc.2 h1 h2 hp ha hb hab
    have hk' := hk.convexOn.2 hu hv ha.le hb.le hab
    change G.energy (w.1, a * S x + b * S y) <
      a * G.energy (x.1, S x) + b * G.energy (y.1, S y) at he'
    change (a * x.2.1 + b * y.2.1) ^ 2 ≤ a * x.2.1 ^ 2 + b * y.2.1 ^ 2 at hk'
    linarith only [hwE, he', hk']

/-- Restrict to the line through the two conserved states. -/
private theorem entropy_upper {S : State → ℝ} {B : Set State} {x y : State}
    (hc : ConcaveOn ℝ B S) (hx : x ∈ B) (hy : y ∈ B) (hd : DifferentiableAt ℝ S x) :
    S y ≤ tangent S x (fderiv ℝ S x) y := by
  let g : ℝ →ᵃ[ℝ] State := AffineMap.lineMap x y
  have h0 : (0 : ℝ) ∈ g ⁻¹' B := by simpa [g] using hx
  have h1 : (1 : ℝ) ∈ g ⁻¹' B := by simpa [g] using hy
  have hf : HasDerivAt (S ∘ g) (fderiv ℝ S x (y - x)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 AffineMap.hasDerivAt_lineMap (by simp [g])
  have h := (hc.comp_affineMap g).slope_le_of_hasDerivAt h0 h1 zero_lt_one hf
  simpa [slope_def_field, g, tangent, sub_le_iff_le_add', add_comm] using h

/-- The upper bound with the points exchanged gives the lower bound
up to the variation of the derivative applied to the displacement. -/
private theorem entropy_lower {S : State → ℝ} {B : Set State} {x y : State} {K : ℝ≥0}
    (hc : ConcaveOn ℝ B S) (hx : x ∈ B) (hy : y ∈ B) (hd : DifferentiableAt ℝ S y)
    (hl : LipschitzOnWith K (fderiv ℝ S) B) :
    tangent S x (fderiv ℝ S x) y - (K : ℝ) * dist y x ^ 2 ≤ S y := by
  have hu := entropy_upper hc hy hx hd
  unfold tangent at hu ⊢
  rw [← neg_sub y x, map_neg] at hu
  have hD : ‖fderiv ℝ S x - fderiv ℝ S y‖ ≤ (K : ℝ) * dist y x := by
    rw [← dist_eq_norm, dist_comm y x]
    exact hl.dist_le_mul x hx y hy
  have hdif : (fderiv ℝ S x - fderiv ℝ S y) (y - x) ≤ (K : ℝ) * dist y x ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ S x - fderiv ℝ S y).le_opNorm _).trans ?_
    rw [← dist_eq_norm y x, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD dist_nonneg
  change fderiv ℝ S x (y - x) - fderiv ℝ S y (y - x) ≤ (K : ℝ) * dist y x ^ 2 at hdif
  linarith only [hu, hdif]

/-- Differentiate the local energy identity to identify the entropy tangent. -/
private theorem entropy_gibbs {S : State → ℝ} {q : State}
    (he : DifferentiableAt ℝ G.energy (q.1, S q)) (hs : DifferentiableAt ℝ S q)
    (h : ∀ᶠ y in 𝓝 q, G.energy (y.1, S y) + y.2.1 ^ 2 / 2 = y.2.2) (w : State) :
    deriv (fun s => G.energy (q.1, s)) (S q) * fderiv ℝ S q w =
      w.2.2 + G.p q.1 (S q) * w.1 - q.2.1 * w.2.1 := by
  let D := fderiv ℝ G.energy (q.1, S q)
  have hd : HasFDerivAt G.energy D (q.1, S q) := he.hasFDerivAt
  have hv := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst
  have hE := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd
  have hf := (hd.comp q (hv.prodMk hs.hasFDerivAt)).add ((hu.mul hu).mul_const (2 : ℝ)⁻¹)
  have heq : (fun y : State => G.energy (y.1, S y) + y.2.1 * y.2.1 * (2 : ℝ)⁻¹)
      =ᶠ[𝓝 q] fun y => y.2.2 := by
    simpa only [Filter.EventuallyEq, sq, div_eq_mul_inv] using h
  have hlin := DFunLike.congr_fun (hf.unique (hE.congr_of_eventuallyEq heq)) w
  change D (w.1, fderiv ℝ S q w) + 2⁻¹ * (q.2.1 * w.2.1 + q.2.1 * w.2.1) = w.2.2 at hlin
  have hp : G.p q.1 (S q) = -D (1, 0) := by
    have hc : HasDerivAt (fun v => (v, S q)) (1, 0) q.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact congrArg Neg.neg (hd.comp_hasDerivAt_of_eq q.1 hc rfl).deriv
  have ht : deriv (fun s => G.energy (q.1, s)) (S q) = D (0, 1) := by
    have hc : HasDerivAt (fun s => (q.1, s)) (0, 1) (S q) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (hd.comp_hasDerivAt_of_eq (S q) hc rfl).deriv
  have split : (w.1, fderiv ℝ S q w) =
      w.1 • ((1, 0) : ℝ × ℝ) + fderiv ℝ S q w • ((0, 1) : ℝ × ℝ) := by simp
  rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlin
  rw [hp, ht]
  linarith only [hlin]

/-- Local entropy in conserved variables. The primitive neighbourhood is
chosen so that its image and all its integrable means lie in the same ball. -/
structure EntropyChart (G : Gas) (base : State) where
  domain : Set State
  near : domain ∈ 𝓝 base
  L : ℝ
  bounds : ChartBounds G domain L
  r : ℝ
  radius_pos : 0 < r
  image : MapsTo (conserved G) domain (closedBall (conserved G base) r)
  S : State → ℝ
  represents : ∀ z ∈ domain, S (conserved G z) = entropy z
  energy : ∀ q ∈ closedBall (conserved G base) r, G.energy (q.1, S q) + q.2.1 ^ 2 / 2 = q.2.2
  smooth : ∀ q ∈ closedBall (conserved G base) r, ContDiffAt ℝ ∞ S q
  temperature_pos : ∀ q ∈ closedBall (conserved G base) r,
    0 < deriv (fun s => G.energy (q.1, s)) (S q)
  gibbs : ∀ q ∈ closedBall (conserved G base) r, ∀ w : State,
    deriv (fun s => G.energy (q.1, s)) (S q) * fderiv ℝ S q w =
      w.2.2 + G.p q.1 (S q) * w.1 - q.2.1 * w.2.1
  concave : StrictConcaveOn ℝ (closedBall (conserved G base) r) S
  C : ℝ
  positive : 0 < C
  upper : ∀ x ∈ closedBall (conserved G base) r, ∀ y ∈ closedBall (conserved G base) r,
    S y ≤ tangent S x (fderiv ℝ S x) y
  lower : ∀ x ∈ closedBall (conserved G base) r, ∀ y ∈ closedBall (conserved G base) r,
    tangent S x (fderiv ℝ S x) y - C * dist y x ^ 2 ≤ S y

/-- The local gas hypotheses give one chart and one Taylor constant,
independent of the conserved mean and of the profile. -/
theorem Gas.Regular.exists_entropyChart (h : G.Regular base) :
    Nonempty (EntropyChart G base) := by
  obtain ⟨V, hV, ha, he, hc, hsign, _⟩ := h.localLaw
  have ht (z) (hz : z ∈ V) := (hsign z hz).1
  obtain ⟨S, hrep, hcont, hS⟩ := local_entropy (G := G) (base := base) hV ha he ht h.chart
  let q := conserved G base
  have hd : ContDiffAt ℝ 1 (fderiv ℝ S) q :=
    hS.self_of_nhds.1.fderiv_right (by simp)
  obtain ⟨K, hK⟩ := exists_gt ‖fderiv ℝ (fderiv ℝ S) q‖₊
  obtain ⟨T, hT, hl⟩ := hd.exists_lipschitzOnWith_of_nnNorm_lt K hK
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hT hS.eventually_nhds)
  let B := closedBall q r
  have hreg (x) (hx : x ∈ B) := (hr' hx).2.self_of_nhds
  have hsm (x) (hx : x ∈ B) : ContDiffAt ℝ ∞ S x := (hreg x hx).1
  have hdiff (x) (hx : x ∈ B) := (hsm x hx).differentiableAt (by simp)
  have hconc : StrictConcaveOn ℝ B S := entropy_strictConcave hc ht (convex_closedBall _ _)
    (fun x hx => (hreg x hx).2.1) (fun x hx => (hreg x hx).2.2)
  have hl' : LipschitzOnWith K (fderiv ℝ S) B := hl.mono fun _ hx => (hr' hx).1
  obtain ⟨W, hW, L, hL⟩ := h.exists_chartBounds
  let A := W ∩ {z | S (conserved G z) = entropy z} ∩ conserved G ⁻¹' B
  have hA : A ∈ 𝓝 base :=
    inter_mem (inter_mem hW hrep) (hcont.preimage_mem_nhds (closedBall_mem_nhds _ hr))
  have hb : ChartBounds G A L := ⟨hL.positive,
    fun _ hx _ hy => hL.forward _ hx.1.1 _ hy.1.1,
    fun _ hx _ hy => hL.backward _ hx.1.1 _ hy.1.1⟩
  exact ⟨{
    domain := A
    near := hA
    L := L
    bounds := hb
    r := r
    radius_pos := hr
    image := fun _ hz => hz.2
    S := S
    represents := fun _ hz => hz.1.2
    energy := fun x hx => (hreg x hx).2.2
    smooth := hsm
    temperature_pos := fun x hx => ht _ (hreg x hx).2.1
    gibbs := fun x hx => entropy_gibbs
      ((he.contDiffAt (hV.mem_nhds (hreg x hx).2.1)).differentiableAt (by simp))
      (hdiff x hx) ((hr' hx).2.mono fun _ hy => hy.2.2)
    concave := hconc
    C := K
    positive := NNReal.coe_pos.mpr (lt_of_le_of_lt bot_le hK)
    upper := fun x hx _ hy => entropy_upper hconc.concaveOn hx hy (hdiff x hx)
    lower := fun _ hx y hy => entropy_lower hconc.concaveOn hx hy (hdiff y hy) hl'
  }⟩

namespace EntropyChart

variable (c : EntropyChart G base)

/-- The budget law uses the actual Fréchet derivative at the specified mean. -/
def law (qbar : State) (hq : qbar ∈ closedBall (conserved G base) c.r) :
    EntropyLaw G qbar c.C where
  domain := c.domain
  S := c.S
  L := fderiv ℝ c.S qbar
  nonneg := c.positive.le
  represents := c.represents
  upper := fun _ hz => c.upper _ hq _ (c.image hz)
  lower := fun _ hz => c.lower _ hq _ (c.image hz)

/-- The ball is closed and convex, hence contains the mean over the unit period. -/
theorem mean_mem {u : Profile} (hu : MapsTo u (Icc 0 1) c.domain)
    (hi : IntervalIntegrable (conserved G ∘ u) volume 0 1) :
    conservedMean G u ∈ closedBall (conserved G base) c.r := by
  have hd : ‖∫ x in (0 : ℝ)..1, (conserved G ∘ u) x - conserved G base‖ ≤
      c.r * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le zero_le_one]
    intro x hx
    rw [← dist_eq_norm]
    exact c.image (hu (Ioc_subset_Icc_self hx))
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const] at hd
  simpa [mem_closedBall, dist_eq_norm, conservedMean, Function.comp_def] using hd

/-- A BV profile in the primitive neighbourhood needs no extra hypothesis on
its conserved mean. The chart bounds imply integrability of its conserved fields. -/
def lawOfBV {u : Profile} (hu : MapsTo u (Icc 0 1) c.domain)
    (hb : BoundedVariationOn u (Icc 0 1)) : EntropyLaw G (conservedMean G u) c.C :=
  c.law _ (c.mean_mem hu (by
    have hl : LipschitzOnWith ⟨c.L, c.bounds.positive.le⟩ (conserved G) c.domain :=
      LipschitzOnWith.of_dist_le_mul c.bounds.forward
    exact (hl.comp_boundedVariationOn hu hb).intervalIntegrable (by rw [uIcc_of_le zero_le_one])))

/-- The quadratic part of the period budget, measured in primitive variables.
Only the two endpoint slices need to lie in the chart. -/
theorem increment_of_variation {u : Profile} {U : Flow} {s t d : ℝ}
    (hU : BalancesThrough G u U t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hsD : MapsTo (U s) (Icc 0 1) c.domain) (htD : MapsTo (U t) (Icc 0 1) c.domain)
    (hv : VarLe (U s) d) :
    periodEntropy U t - periodEntropy U s ≤ c.C * (c.L * d) ^ 2 := by
  obtain ⟨hf, hb⟩ := hU.2 s ⟨hs, hst⟩
  have hm := c.mean_mem hsD (components hf (right_mem_Icc.mpr hs)).1
  rw [conserved_mean hs hf hb, hU.1] at hm
  let law := c.law _ hm
  apply law.increment hU hs hst hsD htD
  intro x hx
  apply (law.slice hU ⟨hs, hst⟩ hsD).dist_mean_le (x := x)
  intro y hy
  apply (c.bounds.forward _ (hsD hx) _ (hsD hy)).trans
  apply mul_le_mul_of_nonneg_left _ c.bounds.positive.le
  rw [← ENNReal.ofReal_le_ofReal_iff hv.1, ← edist_dist]
  exact (eVariationOn.edist_le _ hx hy).trans hv.2

end EntropyChart

/-- A common primitive domain and Taylor constant for all nearby means. -/
theorem Gas.Regular.exists_entropyLaw (h : G.Regular base) :
    ∃ V ∈ 𝓝 base, ∃ W ∈ 𝓝 (conserved G base), ∃ C : ℝ, 0 < C ∧
      ∀ qbar ∈ W, ∃ law : EntropyLaw G qbar C, law.domain = V := by
  obtain ⟨c⟩ := h.exists_entropyChart
  exact ⟨c.domain, c.near, _, closedBall_mem_nhds _ c.radius_pos, c.C, c.positive,
    fun qbar hq => ⟨c.law qbar hq, rfl⟩⟩

/-- Choose the primitive ball and both constants before choosing any initial data. -/
theorem Gas.Regular.exists_entropyLaw_of_small (h : G.Regular base) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L C : ℝ, ChartBounds G (closedBall base δ) L ∧ 0 < C ∧
      ∀ u, Small base u δ → ∃ law : EntropyLaw G (conservedMean G u) C,
        closedBall base δ ⊆ law.domain := by
  obtain ⟨c⟩ := h.exists_entropyChart
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp c.near
  refine ⟨δ, hδ, c.L, c.C, ⟨c.bounds.positive, ?_, ?_⟩, c.positive, ?_⟩
  · exact fun _ hx _ hy => c.bounds.forward _ (hsub hx) _ (hsub hy)
  · exact fun _ hx _ hy => c.bounds.backward _ (hsub hx) _ (hsub hy)
  · intro u hu
    have hm : MapsTo u (Icc 0 1) c.domain := fun x _ => hsub (hu.2.1 x)
    exact ⟨c.lawOfBV hm hu.1.2.2, hsub⟩

end PeriodicEuler
end
end
