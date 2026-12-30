-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WaveMeasure
public import PeriodicEuler.CubicContact

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace Acoustic

/-! # Sound mass and the variation of velocity and pressure

On the diffuse part, the sum and difference of the signed waves recover
the velocity derivative and the weighted pressure derivative. At a jump
the two strengths are those of the decomposed Riemann problem. We sum
their comparisons separately, including the jump at the period seam. -/

/-- Both constructions project the Stieltjes derivative on (0,1]. -/
theorem derivative_mass {f : ℝ → ℝ} (hf : PeriodBV f) :
    (derivative hf).totalVariation.real univ = variation f :=
  hf.circleDerivative_mass

/-- The signed measure with all atoms subtracted has exactly the residual mass. -/
theorem diffuse_mass (μ : SignedMeasure Circle) :
    (diffuse μ).totalVariation.real univ = diffuseMass μ := by
  have hr : (diffuse μ).restrict (atomSites μ)ᶜ = μ.restrict (atomSites μ)ᶜ := by
    apply VectorMeasure.ext
    intro s hs
    have hm := (atomSites_countable μ).measurableSet.compl
    rw [VectorMeasure.restrict_apply _ hm hs, VectorMeasure.restrict_apply _ hm hs,
      diffuse, sub_apply, atoms_apply (summable_atoms μ) (hs.inter hm)]
    apply sub_eq_self.mpr
    refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    intro q
    exact abs_eq_zero.mp (not_not.mp q.property.1.2)
  have hd := signed_atomic_sum (diffuse μ)
  simp only [diffuse_singleton, abs_zero] at hd
  have he : (diffuse μ).totalVariation.real univ = diffuseMass (diffuse μ) :=
    sub_eq_zero.mp (hd.unique hasSum_zero)
  rw [he, diffuseMass_eq_of_subset (diffuse μ) (atomSites_countable μ) (by
    intro q hq
    simp [atomSites] at hq)]
  exact diffuse_mass_eq (atomSites_countable μ).measurableSet hr

theorem jump_sum (μ : SignedMeasure Circle) :
    HasSum (fun q => |μ {q}|)
      (μ.totalVariation.real univ - (diffuse μ).totalVariation.real univ) := by
  rw [diffuse_mass]
  exact signed_atomic_sum μ

private theorem triangle {ρ μ ν : SignedMeasure Circle}
    (h : ρ.variation ≤ μ.variation + ν.variation) :
    ρ.totalVariation.real univ ≤ μ.totalVariation.real univ + ν.totalVariation.real univ := by
  simp only [← SignedMeasure.totalVariation_eq_variation] at h
  rw [← measureReal_add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h univ)

private theorem half_mass (μ : SignedMeasure Circle) :
    ((1 / 2 : ℝ) • μ).totalVariation.real univ = μ.totalVariation.real univ / 2 := by
  rw [SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
    measureReal_nnreal_smul_apply, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

private theorem varLe_of_mass {f : ℝ → ℝ} (hf : PeriodBV f) {b : ℝ}
    (h : (derivative hf).totalVariation.real univ ≤ b) : VarLe f b := by
  have hb := measureReal_nonneg.trans h
  rw [derivative_mass] at h
  exact ⟨hb, (ENNReal.le_ofReal_iff_toReal_le hf.2.2 hb).mpr h⟩

/-- The contact preserves the intermediate pressure. The two individual
pressure bounds therefore control the net jump. -/
theorem pressure_jump_le {pL pStar pR β α J : ℝ}
    (hw : |pR - pStar| ≤ J * |β|) (hz : |pStar - pL| ≤ J * |α|) :
    |pR - pL| ≤ J * (|β| + |α|) := by
  rw [← sub_add_sub_cancel pR pStar pL, mul_add]
  exact (abs_add_le _ _).trans (add_le_add hw hz)

/-- Invert the jump equations using the two pressure slopes b and -a.
A lower bound on their separation suffices, uniformly in the contact. -/
theorem sound_jump_le {δu δp β α a b J : ℝ} (hJ : 1 ≤ J)
    (hv : β + α = δu) (hp : δp = b * β - a * α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsep : 2 ≤ J * (a + b)) :
    |β| + |α| ≤ J * (|δu| + |δp|) := by
  have hpos : 0 < a + b := by
    by_contra! h
    linarith only [hsep, mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hJ) h]
  have hw : (a + b) * |β| ≤ a * |δu| + |δp| := by
    rw [← abs_of_pos hpos, ← abs_mul,
      show (a + b) * β = a * δu + δp by rw [← hv, hp]; ring]
    simpa only [abs_mul, abs_of_nonneg ha] using abs_add_le (a * δu) δp
  have hz : (a + b) * |α| ≤ b * |δu| + |δp| := by
    rw [← abs_of_pos hpos, ← abs_mul,
      show (a + b) * α = b * δu - δp by rw [← hv, hp]; ring]
    simpa only [abs_mul, abs_of_nonneg hb] using abs_sub (b * δu) δp
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hw, hz, mul_le_mul_of_nonneg_right hsep (abs_nonneg δp),
    mul_le_mul_of_nonneg_right hJ (mul_nonneg hpos.le (abs_nonneg δu))]

namespace Slice
variable {u : Profile} (S : Slice u) {J : ℝ}

/-- The diffuse difference is precisely the reweighted pressure, with
no atomic contribution from either Riemann family. -/
theorem diffuse_sub : diffuse S.μw - diffuse S.μz = S.pressureTerm := by
  rw [S.diffuse_w, S.diffuse_z]
  apply VectorMeasure.ext
  intro s _
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Reweighting multiplies the variation measure by the absolute density. -/
theorem pressureTerm_variation :
    S.pressureTerm.totalVariation =
      (diffuse (dp S.bv)).totalVariation.withDensity (fun q => ‖S.invSpeed q‖ₑ) := by
  have hm : ∀ x y : ℝ, ‖ContinuousLinearMap.mul ℝ ℝ x y‖₊ = ‖x‖₊ * ‖y‖₊ := by
    intro x y
    exact nnNorm_mul x y
  rw [pressureTerm, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_withDensity S.integrable hm,
    VectorMeasure.variation_transpose_eq _ _ hm, SignedMeasure.totalVariation_eq_variation]

theorem pressureTerm_mass :
    S.pressureTerm.totalVariation.real univ =
      ∫ q, |S.invSpeed q| ∂(diffuse (dp S.bv)).totalVariation := by
  rw [measureReal_def, S.pressureTerm_variation, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, SignedMeasure.totalVariation_eq_variation,
    ← integral_norm_eq_lintegral_eNorm S.integrable.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

/-- Summing the signed waves controls velocity with constant one. -/
theorem velocity_varLe : VarLe (velocity ∘ u) S.waves.total := by
  apply varLe_of_mass (velocity_bv S.bv)
  change (du S.bv).totalVariation.real univ ≤ _
  rw [← S.sum_eq_du]
  exact triangle (μ := S.μw) (ν := S.μz) VectorMeasure.variation_add_le

private theorem integrable_abs :
    Integrable (fun q => |S.invSpeed q|) (diffuse (dp S.bv)).totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation]
  exact S.integrable.abs

/-- A lower bound on the absolute inverse speed suffices almost everywhere
with respect to the diffuse pressure variation. -/
theorem diffuse_pressure_le
    (hl : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation, 1 ≤ J * |S.invSpeed q|) :
    (diffuse (dp S.bv)).totalVariation.real univ ≤ J * S.pressureTerm.totalVariation.real univ := by
  have h := integral_mono_ae (integrable_const (1 : ℝ)) (S.integrable_abs.const_mul J) hl
  rw [S.pressureTerm_mass, ← integral_const_mul]
  simpa only [integral_const, smul_eq_mul, mul_one] using h

theorem pressureTerm_le
    (hu : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation, |S.invSpeed q| ≤ J) :
    S.pressureTerm.totalVariation.real univ ≤ J * (diffuse (dp S.bv)).totalVariation.real univ := by
  rw [S.pressureTerm_mass, mul_comm]
  simpa only [integral_const, smul_eq_mul] using
    integral_mono_ae S.integrable_abs (integrable_const J) hu

/-- Total strength of the two families at the atoms. -/
theorem sound_jump_sum :
    HasSum (fun q => |S.β q| + |S.α q|)
      (S.waves.total - ((diffuse S.μw).totalVariation.real univ +
        (diffuse S.μz).totalVariation.real univ)) := by
  have h := (jump_sum S.μw).add (jump_sum S.μz)
  rw [sub_add_sub_comm] at h
  simpa only [S.μw_singleton, S.μz_singleton] using! h

/-- Pressure across the whole Riemann problem is the atom of dp. -/
theorem dp_jump (x : ℝ) :
    dp S.bv {(x : Circle)} = pressure (u x) - pressure (Function.leftLim u x) :=
  component_jump S.bv (continuous_fst.comp continuous_snd) (pressure_bv S.bv) x

/-- The only atomic input for pressure is a bound on the full pressure
jump by the sum of the two absolute strengths. -/
theorem pressure_varLe (hJ : 0 ≤ J)
    (hl : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation, 1 ≤ J * |S.invSpeed q|)
    (hj : ∀ x ∈ Ioc (0 : ℝ) 1, |pressure (u x) - pressure (Function.leftLim u x)| ≤
      J * (|S.β x| + |S.α x|)) :
    VarLe (pressure ∘ u) (J * S.waves.total) := by
  have hc := S.diffuse_pressure_le hl
  rw [← S.diffuse_sub] at hc
  have hd := hc.trans (mul_le_mul_of_nonneg_left
    (triangle (μ := diffuse S.μw) (ν := diffuse S.μz) VectorMeasure.variation_sub_le) hJ)
  have ha := hasSum_le (fun q => ?_) (jump_sum (dp S.bv)) (S.sound_jump_sum.mul_left J)
  · apply varLe_of_mass (pressure_bv S.bv)
    change (dp S.bv).totalVariation.real univ ≤ _
    linarith only [hd, ha]
  · obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ioc q
    rw [S.dp_jump]
    exact hj x hx

/-- The forward comparison on an actual slice, with one constant for both components. -/
theorem acoustic_varLe (hJ : 1 ≤ J)
    (hl : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation, 1 ≤ J * |S.invSpeed q|)
    (hj : ∀ x ∈ Ioc (0 : ℝ) 1, |pressure (u x) - pressure (Function.leftLim u x)| ≤
      J * (|S.β x| + |S.α x|)) :
    VarLe (velocity ∘ u) (J * S.waves.total) ∧
    VarLe (pressure ∘ u) (J * S.waves.total) :=
  ⟨S.velocity_varLe.weaken (le_mul_of_one_le_left S.velocity_varLe.1 hJ),
    S.pressure_varLe (zero_le_one.trans hJ) hl hj⟩

/-- Adding the two half-sized triangle inequalities loses no factor of two. -/
theorem diffuse_sound_le :
    (diffuse S.μw).totalVariation.real univ + (diffuse S.μz).totalVariation.real univ ≤
      (diffuse (du S.bv)).totalVariation.real univ + S.pressureTerm.totalVariation.real univ := by
  rw [S.diffuse_w, S.diffuse_z, half_mass, half_mass]
  have hw := triangle (μ := diffuse (du S.bv)) (ν := S.pressureTerm) VectorMeasure.variation_add_le
  have hz := triangle (μ := diffuse (du S.bv)) (ν := S.pressureTerm) VectorMeasure.variation_sub_le
  linarith only [hw, hz]

/-- The converse uses the upper inverse-speed bound and the local inverse
comparison at the decomposed jumps. Neither estimate involves entropy. -/
theorem total_le_variation (hJ : 1 ≤ J)
    (hu : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation, |S.invSpeed q| ≤ J)
    (hj : ∀ x ∈ Ioc (0 : ℝ) 1, |S.β x| + |S.α x| ≤ J *
      (|velocity (u x) - velocity (Function.leftLim u x)| +
       |pressure (u x) - pressure (Function.leftLim u x)|)) :
    S.waves.total ≤ J * (variation (velocity ∘ u) + variation (pressure ∘ u)) := by
  have hd := S.diffuse_sound_le.trans (add_le_add
    (le_mul_of_one_le_left measureReal_nonneg hJ) (S.pressureTerm_le hu))
  have ha := hasSum_le (fun q => ?_) S.sound_jump_sum
    (((jump_sum (du S.bv)).add (jump_sum (dp S.bv))).mul_left J)
  · rw [← derivative_mass (velocity_bv S.bv), ← derivative_mass (pressure_bv S.bv)]
    change S.waves.total ≤ J * ((du S.bv).totalVariation.real univ +
      (dp S.bv).totalVariation.real univ)
    linarith only [hd, ha]
  · obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ioc q
    rw [← S.balance_point, S.balance x hx, S.dp_jump]
    exact hj x hx

/-- Form of the converse used when both component variations have the same bound. -/
theorem exactSound (hJ : 1 ≤ J)
    (hu : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation, |S.invSpeed q| ≤ J)
    (hj : ∀ x ∈ Ioc (0 : ℝ) 1, |S.β x| + |S.α x| ≤ J *
      (|velocity (u x) - velocity (Function.leftLim u x)| +
       |pressure (u x) - pressure (Function.leftLim u x)|))
    (q : ℝ) (hv : VarLe (velocity ∘ u) q) (hp : VarLe (pressure ∘ u) q) :
    S.waves.total ≤ 2 * J * q := by
  refine (S.total_le_variation hJ hu hj).trans ?_
  rw [show 2 * J * q = J * (q + q) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add hv.real hp.real) (zero_le_one.trans hJ)

/-- Forward comparison from the two individual pressure changes, with a
pointwise lower bound for the inverse speed. -/
theorem acoustic_varLe_of_parts (hJ : 1 ≤ J)
    (hl : ∀ q, J⁻¹ ≤ S.invSpeed q)
    (hj : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ pStar : ℝ,
      |pressure (u x) - pStar| ≤ J * |S.β x| ∧
      |pStar - pressure (Function.leftLim u x)| ≤ J * |S.α x|) :
    VarLe (velocity ∘ u) (J * S.waves.total) ∧
    VarLe (pressure ∘ u) (J * S.waves.total) := by
  apply S.acoustic_varLe hJ
  · refine Filter.Eventually.of_forall fun q => ?_
    have hpos := zero_lt_one.trans_le hJ
    calc
      1 = J * J⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hl q).trans (le_abs_self _)) hpos.le
  · intro x hx
    obtain ⟨_, hw, hz⟩ := hj x hx
    exact pressure_jump_le hw hz

/-- Converse from the signed pressure slopes of the Riemann waves. -/
theorem total_le_variation_of_slopes (hJ : 1 ≤ J)
    (hu : ∀ q, |S.invSpeed q| ≤ J)
    (hj : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ J * (a + b) ∧
      pressure (u x) - pressure (Function.leftLim u x) = b * S.β x - a * S.α x) :
    S.waves.total ≤ J * (variation (velocity ∘ u) + variation (pressure ∘ u)) := by
  apply S.total_le_variation hJ (Filter.Eventually.of_forall hu)
  intro x hx
  obtain ⟨a, b, ha, hb, hsep, hp⟩ := hj x hx
  exact sound_jump_le hJ (S.balance x hx) hp ha hb hsep

end Slice
end Acoustic
end PeriodicEuler
end
end
