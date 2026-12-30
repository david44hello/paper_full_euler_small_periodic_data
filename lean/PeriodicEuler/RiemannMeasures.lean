-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slices
public import PeriodicEuler.AcousticVariation

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

/-! # The three wave measures from Riemann traces

The contact has a common velocity and two entropy traces. Only the pointwise
solver estimates on the profile enter the construction. The waves and the
contact mass are outputs, including at a compound jump at the period seam. -/

/-- The solver is evaluated on the left and right states in that order.
The entropy traces are taken immediately before and after the contact. -/
structure RiemannSolver where
  speed : State → ℝ
  vStar : State → State → ℝ
  sLeft : State → State → ℝ
  sRight : State → State → ℝ

namespace RiemannSolver

variable (R : RiemannSolver)

def α (l r : State) : ℝ := R.vStar l r - velocity l
def β (l r : State) : ℝ := velocity r - R.vStar l r
def k (l r : State) : ℝ := R.sRight l r - R.sLeft l r
def sz (l r : State) : ℝ := R.sLeft l r - entropy l
def sw (l r : State) : ℝ := entropy r - R.sRight l r

/-- An isentropic rarefaction or a shock with the cubic entropy estimate. -/
structure Increment (D σ s : ℝ) : Prop where
  shock : σ < 0 → |s| ≤ D * |σ|^3
  rare : 0 ≤ σ → s = 0

/-- The one linear velocity bound suffices since α + β is the velocity jump.
The lower speed bound is required only along the profile. -/
structure OnProfile (u : Profile) (B D : ℝ) : Prop where
  bv : PeriodBV u
  continuous : ContinuousOn R.speed (range u)
  positive : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, c₀ ≤ R.speed (u x)
  hB : 0 ≤ B
  bound : ∀ x ∈ Ioc (0 : ℝ) 1,
    |R.β (Function.leftLim u x) (u x)| ≤ B * dist (u x) (Function.leftLim u x)
  hD : 0 ≤ D
  z : ∀ x ∈ Ioc (0 : ℝ) 1, Increment D (R.α (Function.leftLim u x) (u x))
    (R.sz (Function.leftLim u x) (u x))
  w : ∀ x ∈ Ioc (0 : ℝ) 1, Increment D (R.β (Function.leftLim u x) (u x))
    (R.sw (Function.leftLim u x) (u x))

/-- Use the same representatives in (0,1] as the circle derivative. -/
def jump (u : Profile) (g : State → State → ℝ) (q : Circle) : ℝ :=
  g (Function.leftLim u (periodLift q)) (u (periodLift q))

@[simp] theorem jump_coe {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (u : Profile)
    (g : State → State → ℝ) : jump u g x = g (Function.leftLim u x) (u x) := by
  have he : periodLift (x : Circle) = x :=
    AddCircle.equivIoc_coe_of_mem (a := 0) (by simpa using hx)
  rw [jump, he]

/-- Total entropy change due to the two sound waves alone. -/
def defect (u : Profile) (q : Circle) : ℝ :=
  jump u R.sz q + jump u R.sw q

namespace OnProfile

variable {R : RiemannSolver} {u : Profile} {B D : ℝ} (h : R.OnProfile u B D)

def acoustic : Acoustic.Slice u :=
  Acoustic.Slice.ofRiemann h.bv R.speed R.vStar h.continuous
    h.positive.choose_spec.1 h.positive.choose_spec.2 h.hB h.bound

def waves : Waves := h.acoustic.waves

theorem μz_singleton (q : Circle) : h.acoustic.μz {q} = jump u R.α q :=
  h.acoustic.μz_singleton q

theorem μw_singleton (q : Circle) : h.acoustic.μw {q} = jump u R.β q :=
  h.acoustic.μw_singleton q

include h in
theorem entropy_split (q : Circle) :
    periodJump (entropy ∘ u) q = jump u R.sz q + jump u R.k q + jump u R.sw q := by
  have hs : Continuous entropy := continuous_snd.comp continuous_snd
  rw [periodJump, leftLim_eq_of_tendsto ((hs.tendsto _).comp
    (Acoustic.tendsto_left h.bv (periodLift q)))]
  simp only [Function.comp_apply, jump, sz, k, sw]
  ring

theorem compound (q : Circle) : CompoundContact (periodJump (entropy ∘ u) q)
    (jump u R.k q) (h.acoustic.α q) (h.acoustic.β q) D := by
  have hz := h.z _ (periodLift_mem q)
  have hw := h.w _ (periodLift_mem q)
  exact CompoundContact.of_shocks h.hD (h.entropy_split q) hz.shock hz.rare hw.shock hw.rare

theorem sound_sum (s : Finset Circle) :
    ∑ q ∈ s, (|h.acoustic.α q| + |h.acoustic.β q|) ≤ h.waves.total := by
  rw [Finset.sum_add_distrib, add_comm, ← Finset.sum_add_distrib]
  exact (sum_le_hasSum s (fun _ _ => by positivity) h.acoustic.sound_jump_sum).trans
    (sub_le_self _ (add_nonneg measureReal_nonneg measureReal_nonneg))

theorem defect_le (q : Circle) :
    |R.defect u q| ≤ D * (|h.acoustic.α q|^3 + |h.acoustic.β q|^3) := by
  obtain ⟨sz', sw', he, hz, hw⟩ := (h.compound q).split
  have hd : R.defect u q = sz' + sw' := by
    unfold defect
    linarith only [he, h.entropy_split q]
  rw [hd, mul_add]
  exact (abs_add_le _ _).trans (add_le_add hz hw)

include h in
theorem summable_defect : Summable (R.defect u) := by
  apply Summable.of_norm_bounded ((sound_jump_cubes h.sound_sum).1.mul_left D)
  intro q
  rw [Real.norm_eq_abs]
  exact h.defect_le q

/-- Subtract the signed defects even when their sum cancels the contact. -/
def μc : SignedMeasure Circle :=
  h.bv.entropy_profile.circleDerivative - Acoustic.atoms (R.defect u)

def K : ℝ := h.μc.totalVariation.real univ

theorem μc_singleton (q : Circle) : h.μc {q} = jump u R.k q := by
  rw [μc, sub_apply, PeriodBV.circleDerivative_singleton, Acoustic.atoms_singleton h.summable_defect,
    h.entropy_split, defect]
  ring

/-- All three signed strengths at the same site, including zero atoms. -/
theorem atoms (q : Circle) :
    h.acoustic.μz {q} = jump u R.α q ∧ h.μc {q} = jump u R.k q ∧
      h.acoustic.μw {q} = jump u R.β q :=
  ⟨h.μz_singleton q, h.μc_singleton q, h.μw_singleton q⟩

/-- The full signed diffuse parts agree, including singular continuous mass. -/
theorem diffuse : Acoustic.diffuse h.μc =
    Acoustic.diffuse h.bv.entropy_profile.circleDerivative := by
  have ha : Acoustic.atoms (R.defect u) + Acoustic.atoms (fun q => h.μc {q}) =
      Acoustic.atoms (fun q => h.bv.entropy_profile.circleDerivative {q}) := by
    rw [Acoustic.atoms_add h.summable_defect (Acoustic.summable_atoms h.μc)]
    apply congrArg Acoustic.atoms
    funext q
    rw [Pi.add_apply, h.μc_singleton, PeriodBV.circleDerivative_singleton, h.entropy_split, defect]
    ring
  rw [Acoustic.diffuse, Acoustic.diffuse, ← ha, ← sub_sub]
  rfl

theorem diffuseMass_eq : diffuseMass h.bv.entropy_profile.circleDerivative = diffuseMass h.μc := by
  rw [← Acoustic.diffuse_mass, ← Acoustic.diffuse_mass, h.diffuse]

theorem K_nonneg : 0 ≤ h.K := measureReal_nonneg

end OnProfile
end RiemannSolver

variable {R : RiemannSolver} {u : Profile} {B D : ℝ}

/-- Produce the slice with its own wave measures and contact mass. -/
def MeasuredSlice.ofRiemann (h : R.OnProfile u B D) : MeasuredSlice u h.waves h.K D where
  acoustic := h.acoustic
  waves := rfl
  μ := h.μc
  mass := rfl
  diffuse := h.diffuseMass_eq
  jumps q _ := by
    rw [h.μc_singleton, Acoustic.Slice.μz_singleton, Acoustic.Slice.μw_singleton]
    exact h.compound q

/-- The variation of the state pays for every finite collection of jumps
in the product metric. Counting at 1 includes the seam exactly once. -/
theorem PeriodBV.state_jump_sum (hu : PeriodBV u) {δ : ℝ} (hv : VarLe u δ)
    (s : Finset Circle) :
    ∑ q ∈ s, dist (u (periodLift q)) (Function.leftLim u (periodLift q)) ≤ δ := by
  let μ := (Acoustic.clipped_bv hu).vectorMeasure.variation
  have hc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Acoustic.clip x = x := by
    rw [Acoustic.clip, max_eq_left hx.1, min_eq_left hx.2]
  have hr (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      Function.rightLim (u ∘ Acoustic.clip) x = u x := by
    have hm : Monotone Acoustic.clip :=
      fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
    have ht : Continuous Acoustic.clip := by unfold Acoustic.clip; fun_prop
    have ha : ContinuousWithinAt (u ∘ Acoustic.clip) (Ici x) x :=
      (hu.2.1 _).comp ht.continuousWithinAt (fun _ hy => hm hy)
    exact ha.rightLim_eq.trans (congrArg u (hc (Ioc_subset_Icc_self hx)))
  have hl {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
      Function.leftLim (u ∘ Acoustic.clip) x = Function.leftLim u x := by
    symm
    apply leftLim_eq_of_tendsto
    refine ((Acoustic.clipped_bv hu).tendsto_leftLim x).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hyx
    exact congrArg u (hc ⟨hy.le, (show y < x from hyx).le.trans hx.2⟩)
  have hd : PairwiseDisjoint (↑s : Set Circle) (fun q => {periodLift q} : Circle → Set ℝ) := by
    intro p _ q _ hpq
    exact disjoint_singleton.mpr fun e => hpq ((AddCircle.equivIoc (1 : ℝ) 0).injective
      (Subtype.ext e))
  calc
    _ = ∑ q ∈ s, μ.real {periodLift q} := by
      apply Finset.sum_congr rfl
      intro q _
      rw [measureReal_def, show μ = (Acoustic.clipped_bv hu).vectorMeasure.variation from rfl,
        BoundedVariationOn.variation_vectorMeasure_singleton, hr _ (periodLift_mem q),
        hl (periodLift_mem q), toReal_eNorm, dist_eq_norm]
    _ = μ.real (⋃ q ∈ s, {periodLift q}) :=
      (measureReal_biUnion_finset hd (fun _ _ => measurableSet_singleton _)).symm
    _ ≤ μ.real (Ioc 0 1) := measureReal_mono (iUnion₂_subset fun q _ =>
      singleton_subset_iff.mpr (periodLift_mem q))
    _ ≤ δ := by
      rw [measureReal_def, show μ = (Acoustic.clipped_bv hu).vectorMeasure.variation from rfl,
        BoundedVariationOn.variation_vectorMeasure_Ioc, eVariationOn.congr hr]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((eVariationOn.mono u Ioc_subset_Icc_self).trans hv.2)).trans_eq (ENNReal.toReal_ofReal hv.1)

namespace RiemannSolver.OnProfile

variable (h : R.OnProfile u B D)

/-- Retain the sum of the individual cubes before bounding it by total sound. -/
theorem cubic_error :
    |variation (entropy ∘ u) - h.K| ≤
      D * (∑' q, (|h.acoustic.α q|^3 + |h.acoustic.β q|^3)) ∧
    D * (∑' q, (|h.acoustic.α q|^3 + |h.acoustic.β q|^3)) ≤ D * h.waves.total^3 := by
  have hs := signed_atomic_sum h.bv.entropy_profile.circleDerivative
  have hk := signed_atomic_sum h.μc
  simp only [PeriodBV.circleDerivative_singleton, PeriodBV.circleDerivative_mass,
    h.diffuseMass_eq] at hs
  simp only [h.μc_singleton] at hk
  exact cubicContact h.hD hs hk h.compound h.sound_sum

theorem error : |variation (entropy ∘ u) - h.K| ≤ D * h.waves.total^3 :=
  h.cubic_error.1.trans h.cubic_error.2

/-- The exact-contact field of the good-time limit estimate. -/
theorem exactContact (q : ℝ) (hs : VarLe (entropy ∘ u) q) :
    h.K ≤ q + D * h.waves.total^3 := by
  linarith only [hs.real, (abs_le.mp h.error).1]

/-- The bound on β and the velocity balance control the sum of both
families at jumps, independently of the diffuse pressure term. -/
theorem sound_jumps_le {δ : ℝ} (hv : VarLe u δ) (s : Finset Circle) :
    ∑ q ∈ s, (|h.acoustic.α q| + |h.acoustic.β q|) ≤ (1 + 2 * B) * δ := by
  have hB := h.hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.bv.state_jump_sum hv s) (by positivity :
    0 ≤ 1 + 2 * B))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  let l := Function.leftLim u (periodLift q)
  let r := u (periodLift q)
  change |R.α l r| + |R.β l r| ≤ (1 + 2 * B) * dist r l
  have hβ : |R.β l r| ≤ B * dist r l := h.bound _ (periodLift_mem q)
  have hv' : |velocity r - velocity l| ≤ dist r l := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hα : R.α l r = velocity r - velocity l - R.β l r := by unfold α β; ring
  rw [hα]
  linarith only [abs_sub (velocity r - velocity l) (R.β l r), hβ, hv']

/-- A direct comparison from the state variation, without a bound on
the sound mass or a bound on the inverse speed. -/
theorem error_of_varLe {δ : ℝ} (hv : VarLe u δ) :
    |variation (entropy ∘ u) - h.K| ≤ D * ((1 + 2 * B) * δ)^3 :=
  h.cubic_error.1.trans (mul_le_mul_of_nonneg_left
    (sound_jump_cubes (h.sound_jumps_le hv)).2 h.hD)

private theorem component_varLe {g : State → ℝ} (hg : LipschitzWith 1 g) {δ : ℝ}
    (hv : VarLe u δ) : VarLe (g ∘ u) δ := by
  refine ⟨hv.1, le_trans ?_ hv.2⟩
  simpa using hg.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ u (Icc 0 1))

/-- Uniform linear bound on the variation ball of radius r. -/
theorem K_linear {δ r : ℝ} (hv : VarLe u δ) (hr : δ ≤ r) :
    h.K ≤ (1 + D * (1 + 2 * B)^3 * r^2) * δ := by
  have hs : VarLe (entropy ∘ u) δ :=
    component_varLe (by simpa only [one_mul] using!
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ))) hv
  have hB := h.hB
  have hD := h.hD
  have hd := hv.1
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hd hr 2) (by positivity : 0 ≤ D * (1 + 2 * B)^3)) hd
  linarith only [hs.real, (abs_le.mp (h.error_of_varLe hv)).1, hb]

/-- A prescribed uniform speed floor gives a uniform constant across profiles.
The diffuse and jump contributions are estimated separately. -/
theorem waves_linear {δ c₀ : ℝ} (hv : VarLe u δ) (hc₀ : 0 < c₀)
    (hl : ∀ x, c₀ ≤ R.speed (u x)) :
    h.waves.total ≤ (2 + 2 * B + c₀⁻¹) * δ := by
  have hd {f : ℝ → ℝ} (hf : PeriodBV f) (hvf : VarLe f δ) :
      (Acoustic.diffuse (Acoustic.derivative hf)).totalVariation.real univ ≤ δ := by
    rw [Acoustic.diffuse_mass, diffuseMass]
    exact (measureReal_mono (subset_univ _)).trans
      ((Acoustic.derivative_mass hf).le.trans hvf.real)
  have hvel := hd (Acoustic.velocity_bv h.bv) (component_varLe LipschitzWith.prod_fst hv)
  have hp := hd (Acoustic.pressure_bv h.bv) (component_varLe (by
    simpa only [one_mul] using!
      (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ))) hv)
  have hi : ∀ q, |h.acoustic.invSpeed q| ≤ c₀⁻¹ := by
    intro q
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ioc q
    change |(R.speed (Acoustic.trace u x))⁻¹| ≤ _
    rw [Acoustic.trace_coe h.bv, abs_of_pos (inv_pos.mpr (hc₀.trans_le (hl x)))]
    exact (inv_le_inv₀ (hc₀.trans_le (hl x)) hc₀).mpr (hl x)
  have hc := h.acoustic.diffuse_sound_le.trans (add_le_add hvel
    ((h.acoustic.pressureTerm_le (Filter.Eventually.of_forall hi)).trans
      (mul_le_mul_of_nonneg_left hp (inv_pos.mpr hc₀).le)))
  have ha := h.acoustic.sound_jump_sum
  have hj := ha.summable.tsum_le_of_sum_le (a₂ := (1 + 2 * B) * δ) (by
    intro s
    rw [Finset.sum_add_distrib, add_comm, ← Finset.sum_add_distrib]
    exact h.sound_jumps_le hv s)
  rw [ha.tsum_eq] at hj
  unfold waves
  linarith only [hc, hj]

/-- Initial sound and contact bounds with a common coefficient, in the
order used by `WaveBounds`. Only scalar constants need to fit in L. -/
theorem initial_bounds {δ r c₀ L : ℝ} (hv : VarLe u δ) (hr : δ ≤ r) (hc₀ : 0 < c₀)
    (hl : ∀ x, c₀ ≤ R.speed (u x)) (ha : 2 + 2 * B + c₀⁻¹ ≤ L)
    (hk : 1 + D * (1 + 2 * B)^3 * r^2 ≤ L) :
    h.waves.total ≤ L * δ ∧ h.K ≤ L * δ :=
  ⟨(h.waves_linear hv hc₀ hl).trans (mul_le_mul_of_nonneg_right ha hv.1),
    (h.K_linear hv hr).trans (mul_le_mul_of_nonneg_right hk hv.1)⟩

end RiemannSolver.OnProfile
end PeriodicEuler
end
end
