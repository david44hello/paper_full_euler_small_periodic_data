-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BVPrimitive
public import PeriodicEuler.MeasuredRun

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler

/-! # Local pressure variation on an exact lifted profile

The clamped pressure derivative is the lift of the circle derivative.
The half-open lift preserves total variation on every measurable set,
including the mass at its right endpoint. -/

namespace RunInput

/-- The chosen representative in (z,z+1] is a measurable embedding. -/
theorem measurableEmbedding_liftAt (z : ℝ) : MeasurableEmbedding (liftAt z) :=
  (MeasurableEmbedding.subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurableEquivIoc (1 : ℝ) z).measurableEmbedding

theorem totalVariation_liftAt (μ : SignedMeasure Circle) (z : ℝ) :
    SignedMeasure.totalVariation (μ.map (liftAt z)) = μ.totalVariation.map (liftAt z) := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    (measurableEmbedding_liftAt z).variation_map]

theorem mass_liftAt (μ : SignedMeasure Circle) (z : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (SignedMeasure.totalVariation (μ.map (liftAt z))).real s = μ.totalVariation.real (liftAt z ⁻¹' s) := by
  rw [totalVariation_liftAt, measureReal_def, Measure.map_apply
    (measurableEmbedding_liftAt z).measurable hs, measureReal_def]

/-- Real signed measures are determined by the increments on bounded intervals. -/
theorem signedMeasure_ext_Ioc {μ ν : SignedMeasure ℝ}
    (h : ∀ x y : ℝ, x ≤ y → μ (Ioc x y) = ν (Ioc x y)) : μ = ν := by
  refine VectorMeasure.ext_of_generateFrom _ ?_
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ)) (isPiSystem_Ioc id id) ?_
  · rintro _ ⟨x, y, hxy, rfl⟩
    exact h x y hxy.le
  let I (n : ℕ) := Ioc (-(n : ℝ)) (n : ℝ)
  have mono : Monotone I := fun _ _ hnm =>
    Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hnm)) (Nat.cast_le.mpr hnm)
  have cover : ⋃ n, I n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, (abs_lt.mp hn).1, (abs_lt.mp hn).2.le⟩
  rw [← cover]
  apply tendsto_nhds_unique (VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat mono
    (v := μ) (fun _ => measurableSet_Ioc))
  have he (n : ℕ) : μ (I n) = ν (I n) :=
    h _ _ ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n))
  simp only [he]
  exact VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat mono (fun _ => measurableSet_Ioc)

variable {u : Profile}

/-- The real Stieltjes derivative of clamped pressure keeps exactly one
representative of each pressure atom, including the seam. -/
theorem BVPrimitive.dp_map (hu : PeriodBV u) (z : ℝ) :
    BVPrimitive.dp hu z = (Acoustic.dp hu).map (liftAt z) := by
  apply signedMeasure_ext_Ioc
  intro x y hxy
  rw [BVPrimitive.dp_Ioc hu z hxy, map_liftAt_Ioc]
  have hx : z ≤ Localize.clampAt z (z+1) x := le_max_left _ _
  have hy : Localize.clampAt z (z+1) y ≤ z+1 :=
    max_le (by linarith) (min_le_right _ _)
  exact (Acoustic.derivative_arc (Acoustic.pressure_bv hu)
    (Localize.clamp_mono z (z+1) hxy) (by linarith)).symm

end RunInput

namespace Acoustic

variable {s : Set Circle}

private theorem restrict_points (μ : SignedMeasure Circle) (hs : MeasurableSet s) :
    (fun q => μ.restrict s {q}) = s.indicator (fun q => μ {q}) := by
  classical
  funext q
  rw [VectorMeasure.restrict_apply _ hs (measurableSet_singleton q)]
  by_cases hq : q ∈ s <;> simp [hq]

/-- Restriction removes exactly the atoms outside the chosen set. -/
theorem diffuse_restrict (μ : SignedMeasure Circle) (hs : MeasurableSet s) :
    diffuse (μ.restrict s) = (diffuse μ).restrict s := by
  have hi : Integrable (fun q => μ {q}) Measure.count :=
    integrable_count_iff.mpr (summable_atoms μ).norm
  apply VectorMeasure.ext
  intro t ht
  rw [VectorMeasure.restrict_apply _ hs ht, diffuse, diffuse, sub_apply, sub_apply,
    VectorMeasure.restrict_apply _ hs ht, restrict_points μ hs, atoms, atoms,
    withDensityᵥ_apply (hi.indicator hs) ht, setIntegral_indicator hs,
    withDensityᵥ_apply hi (ht.inter hs)]

/-- Local decomposition of the variation into diffuse and atomic contributions. -/
theorem jump_sum_on (μ : SignedMeasure Circle) (hs : MeasurableSet s) :
    HasSum (fun q => |μ.restrict s {q}|)
      (μ.totalVariation.real s - (diffuse μ).totalVariation.real s) := by
  have h := jump_sum (μ.restrict s)
  rw [diffuse_restrict μ hs] at h
  simp only [measureReal_def, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_restrict hs, Measure.restrict_apply_univ] at h ⊢
  exact h

/-- Combine local diffuse and pointwise atomic comparisons with the same factor. -/
theorem mass_le_of_diffuse_of_atoms {ρ μ ν : SignedMeasure Circle} {J : ℝ}
    (hs : MeasurableSet s)
    (hd : (diffuse ρ).totalVariation.real s ≤
      J * ((diffuse μ).totalVariation.real s + (diffuse ν).totalVariation.real s))
    (ha : ∀ q ∈ s, |ρ {q}| ≤ J * (|μ {q}| + |ν {q}|)) :
    ρ.totalVariation.real s ≤ J * (μ.totalVariation.real s + ν.totalVariation.real s) := by
  have hj (q : Circle) :
      |ρ.restrict s {q}| ≤ J * (|μ.restrict s {q}| + |ν.restrict s {q}|) := by
    rw [congrFun (restrict_points ρ hs) q, congrFun (restrict_points μ hs) q,
      congrFun (restrict_points ν hs) q]
    by_cases hq : q ∈ s
    · simpa only [indicator_of_mem hq] using ha q hq
    · simp [hq]
  have h := hasSum_le hj (jump_sum_on ρ hs) (((jump_sum_on μ hs).add
    (jump_sum_on ν hs)).mul_left J)
  linarith only [h, hd]

namespace Slice

variable {u : Profile} (S : Slice u) {J : ℝ}

/-- On a measurable set the diffuse pressure term has density the
absolute inverse speed with respect to diffuse pressure variation. -/
theorem pressureTerm_mass_on (hs : MeasurableSet s) :
    S.pressureTerm.totalVariation.real s =
      ∫ q in s, |S.invSpeed q| ∂(diffuse (dp S.bv)).totalVariation := by
  rw [measureReal_def, S.pressureTerm_variation, withDensity_apply _ hs,
    SignedMeasure.totalVariation_eq_variation,
    ← integral_norm_eq_lintegral_eNorm S.integrable.aestronglyMeasurable.restrict]
  simp only [Real.norm_eq_abs]

theorem diffuse_pressure_le_on (hs : MeasurableSet s)
    (hl : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation.restrict s, 1 ≤ J * |S.invSpeed q|) :
    (diffuse (dp S.bv)).totalVariation.real s ≤ J * S.pressureTerm.totalVariation.real s := by
  have hi : Integrable (fun q => |S.invSpeed q|) (diffuse (dp S.bv)).totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation]
    exact S.integrable.abs
  have h := integral_mono_ae (integrable_const (1 : ℝ)) (hi.restrict.const_mul J) hl
  rw [S.pressureTerm_mass_on hs, ← integral_const_mul]
  simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ] using h

/-- Both hypotheses are local to the measured set. The wave masses are
added after taking absolute variation in each family separately. -/
theorem pressure_mass_on (hs : MeasurableSet s) (hJ : 0 ≤ J)
    (hl : ∀ᵐ q ∂(diffuse (dp S.bv)).totalVariation.restrict s, 1 ≤ J * |S.invSpeed q|)
    (hj : ∀ q ∈ s, |dp S.bv {q}| ≤ J * (|S.β q| + |S.α q|)) :
    (dp S.bv).totalVariation.real s ≤
      J * (S.μw.totalVariation.real s + S.μz.totalVariation.real s) := by
  apply mass_le_of_diffuse_of_atoms hs
  · refine (S.diffuse_pressure_le_on hs hl).trans (mul_le_mul_of_nonneg_left ?_ hJ)
    rw [← S.diffuse_sub, ← measureReal_add_apply]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    simp only [SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_sub_le s
  · simpa only [S.μw_singleton, S.μz_singleton] using hj

end Slice
end Acoustic

variable {F : RiemannSolver} {u : Profile} {a k B C J : ℝ}

/-- Single-jump pressure estimates and the speed ceiling suffice for
the local comparison on the circle. Positivity comes from the profile. -/
theorem RiemannSolver.OnProfile.pressure_mass_on (h : F.OnProfile u B C)
    (speed : ∀ x, F.speed (u x) ≤ J) (jumps : F.PressureJumps u J)
    {s : Set Circle} (hs : MeasurableSet s) :
    (Acoustic.dp h.bv).totalVariation.real s ≤
      J * (h.acoustic.μw.totalVariation.real s + h.acoustic.μz.totalVariation.real s) := by
  obtain ⟨c, hc, lower⟩ := h.positive
  have pos (x : ℝ) := hc.trans_le (lower x)
  apply h.acoustic.pressure_mass_on hs ((pos 0).le.trans (speed 0))
  · refine Eventually.of_forall fun q => ?_
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ioc q
    change 1 ≤ J * |(F.speed (Acoustic.trace u x))⁻¹|
    rw [Acoustic.trace_coe h.bv, abs_of_pos (inv_pos.mpr (pos x))]
    exact (mul_inv_cancel₀ (pos x).ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (speed x) (inv_nonneg.mpr (pos x).le))
  · intro q _
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ioc q
    rw [h.acoustic.dp_jump]
    change _ ≤ J * (|RiemannSolver.jump u F.β x| + |RiemannSolver.jump u F.α x|)
    rw [RiemannSolver.jump_coe hx, RiemannSolver.jump_coe hx]
    exact jumps x hx

namespace RunInput

/-- Local mass comparison on any measurable part of the lifted line. -/
theorem Exact.pressure_mass_on (e : Exact F u a k B C)
    (speed : ∀ x, F.speed (u x) ≤ J) (jumps : F.PressureJumps u J)
    (z : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (BVPrimitive.dp e.profile.bv z).totalVariation.real s ≤ J * Limits.V (e.lift z) s := by
  rw [BVPrimitive.dp_map, mass_liftAt _ z hs, Limits.V, Limits.tv, Limits.tv,
    Exact.lift, Exact.lift, mass_liftAt _ z hs, mass_liftAt _ z hs]
  exact e.profile.pressure_mass_on speed jumps ((measurableEmbedding_liftAt z).measurable hs)

/-- The exact profile has no mass error. The solver bounds can be taken
on any closed set containing its range. -/
theorem Exact.pressure_mass (e : Exact F u a k B C)
    {V : Set State} {B' M D : ℝ} (est : SolverEstimates F V B' J M D) (hJ : 0 < J)
    (inside : ∀ x, u x ∈ V) (z : ℝ) :
    ∀ x y : ℝ, x < y → y - x ≤ 1 →
      (BVPrimitive.dp e.profile.bv z).totalVariation.real (Ioc x y) ≤
        J * Limits.V (e.lift z) (Ioc x y) := by
  obtain ⟨c, hc, lower⟩ := e.profile.positive
  have speed (x : ℝ) : F.speed (u x) ≤ J :=
    (inv_le_inv₀ hJ (hc.trans_le (lower x))).mp (est.lower _ (inside x))
  have jumps : F.PressureJumps u J := fun x _ =>
    est.pressure _ (SolverEstimates.traces est.closed e.profile.bv inside x) _ (inside x)
  exact fun _ _ _ _ => e.pressure_mass_on speed jumps z measurableSet_Ioc

/-- The `Pressure.mass` field for the density of the BV primitive, allowing
the comparison constant to be enlarged from the speed ceiling to C. -/
theorem BVPrimitive.mass {base : State} (box : MeasuredBox F base)
    (e : Exact F u a k B C) (inside : ∀ x, u x ∈ Metric.closedBall base box.radius)
    (le : box.J ≤ C) (z : ℝ) :
    ∀ x y : ℝ, x < y → y - x ≤ 1 →
      ((BVPrimitive.density F base box.radius e.profile.bv z).slice u z).W.real (Ioc x y) ≤
        C * Limits.V (e.lift z) (Ioc x y) + 0 := by
  intro x y hxy hlen
  rw [add_zero]
  exact (e.pressure_mass box.solver (zero_lt_one.trans_le box.one) inside z x y hxy hlen).trans
    (mul_le_mul_of_nonneg_right le (Limits.V_nonneg _ _))

end RunInput

end PeriodicEuler
end
end
