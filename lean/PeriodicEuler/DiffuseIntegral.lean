-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BVPrimitive

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
namespace PeriodicEuler
namespace RunInput
namespace BVPrimitive

/-! # The diffuse pressure integral on a lifted period

Keep the entire signed pressure derivative until the test set is chosen.
Away from the state jumps its restriction is the restriction of the
diffuse derivative, including any singular continuous part. -/

variable {F : RiemannSolver} {u : Profile} {base : State} {b B D z : ℝ}

/-- State jumps on the chosen half-open lift, including the seam at the right. -/
def jumpSites (u : Profile) (z : ℝ) : Set ℝ :=
  {x | x ∈ Ioc z (z+1) ∧ Function.leftLim u x ≠ u x}

private def stateJump (hu : PeriodBV u) (q : Circle) : State :=
  (Acoustic.du hu {q}, Acoustic.dp hu {q},
    Acoustic.derivative (Acoustic.entropy_bv hu) {q})

private theorem stateJump_coe (hu : PeriodBV u) (x : ℝ) :
    stateJump hu x = u x - Function.leftLim u x := by
  simp only [stateJump, Acoustic.du, Acoustic.dp,
    Acoustic.component_jump hu (show Continuous velocity from continuous_fst),
    Acoustic.component_jump hu (show Continuous pressure from continuous_fst.comp continuous_snd),
    Acoustic.component_jump hu (show Continuous entropy from continuous_snd.comp continuous_snd)]
  rfl

theorem countable_jumpSites (hu : PeriodBV u) (z : ℝ) : (jumpSites u z).Countable := by
  have hs : Summable (fun q => ‖stateJump hu q‖) := by
    apply Acoustic.summable_of_jump_bound hu zero_le_one
    intro x _
    rw [stateJump_coe, abs_of_nonneg (norm_nonneg _), one_mul, dist_eq_norm]
  refine (hs.countable_support.image (liftAt z)).mono ?_
  rintro x ⟨hx, he⟩
  refine ⟨(x : Circle), ?_, AddCircle.equivIoc_coe_of_mem hx⟩
  exact norm_ne_zero_iff.mpr ((stateJump_coe hu x).symm ▸ sub_ne_zero.mpr (Ne.symm he))

private theorem diffuse_eq (μ : SignedMeasure Circle) {s : Set Circle} (hs : MeasurableSet s)
    (h : ∀ q ∈ s, μ {q} = 0) : Acoustic.diffuse μ s = μ s := by
  rw [Acoustic.diffuse, sub_apply, Acoustic.atoms_apply (Acoustic.summable_atoms μ) hs]
  have : IsEmpty ↥(s ∩ Function.support (fun q => μ {q})) :=
    ⟨fun q => q.property.2 (h q q.property.1)⟩
  simp

private theorem diffuse_restrict_eq (μ : SignedMeasure Circle) {s : Set Circle}
    (hs : MeasurableSet s) (h : ∀ q ∈ s, μ {q} = 0) :
    (Acoustic.diffuse μ).restrict s = μ.restrict s := by
  apply VectorMeasure.ext
  intro t ht
  rw [VectorMeasure.restrict_apply _ hs ht, VectorMeasure.restrict_apply _ hs ht]
  exact diffuse_eq μ (ht.inter hs) fun q hq => h q hq.2

/-- Convert integration against a real signed measure to the orientation
against its variation. Only integrability on the test set is needed. -/
private theorem integral_direction (μ : SignedMeasure ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    {f : ℝ → ℝ} (hf : (μ.restrict A).Integrable f) :
    (∫ x in A, f x * direction μ x ∂μ.totalVariation) =
      ∫ᵛ x in A, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
  let N := μ.toJordanDecomposition.mutuallySingular.choose
  obtain ⟨_, hp, hn⟩ := μ.toJordanDecomposition.mutuallySingular.choose_spec
  have pos : (fun x => f x * direction μ x) =ᵐ[μ.toJordanDecomposition.posPart.restrict A] f := by
    apply ae_restrict_of_ae
    filter_upwards [show ∀ᵐ x ∂μ.toJordanDecomposition.posPart, x ∉ N by
      simpa [ae_iff] using hp] with x hx
    rw [show direction μ x = 1 from ite_eq_right hx, mul_one]
  have neg : (fun x => f x * direction μ x) =ᵐ[μ.toJordanDecomposition.negPart.restrict A]
      (fun x => -f x) := by
    apply ae_restrict_of_ae
    filter_upwards [show ∀ᵐ x ∂μ.toJordanDecomposition.negPart, x ∈ N from
      ae_iff.mpr hn] with x hx
    rw [show direction μ x = -1 from ite_eq_left hx, mul_neg_one]
  rw [VectorMeasure.Integrable, VectorMeasure.variation_restrict hA,
    ← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    Measure.restrict_add, integrable_add_measure] at hf
  have split : μ.restrict A = (μ.toJordanDecomposition.posPart.restrict A).toSignedMeasure -
      (μ.toJordanDecomposition.negPart.restrict A).toSignedMeasure := by
    rw [← VectorMeasure.restrict_toSignedMeasure hA, ← VectorMeasure.restrict_toSignedMeasure hA,
      ← VectorMeasure.restrict_sub, ← JordanDecomposition.toSignedMeasure,
      SignedMeasure.toSignedMeasure_toJordanDecomposition]
  have pairing : ContinuousLinearMap.mul ℝ ℝ =
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
    exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => mul_comm x y
  rw [SignedMeasure.totalVariation, Measure.restrict_add,
    integral_add_measure (hf.1.congr pos.symm) (hf.2.neg.congr neg.symm),
    integral_congr_ae pos, integral_congr_ae neg, integral_neg, ← sub_eq_add_neg,
    split, pairing, VectorMeasure.integral_sub_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  · rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf.1
  · rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf.2

private theorem lift_embedding (z : ℝ) : MeasurableEmbedding (liftAt z) :=
  (MeasurableEmbedding.subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurableEquivIoc (1 : ℝ) z).measurableEmbedding

private theorem lift_coe (z : ℝ) (q : Circle) : (liftAt z q : Circle) = q :=
  AddCircle.coe_equivIoc (a := z)

private theorem zero_atoms (h : F.OnProfile u B D) {q : Circle}
    (he : Function.leftLim u (liftAt z q) = u (liftAt z q)) :
    Acoustic.dp h.bv {q} = 0 ∧ h.acoustic.μw {q} = 0 ∧ h.acoustic.μz {q} = 0 := by
  have hj := stateJump_coe h.bv (liftAt z q)
  rw [lift_coe, he, sub_self] at hj
  have hc := stateJump_coe h.bv (periodLift q)
  rw [show (periodLift q : Circle) = q from AddCircle.coe_equivIoc (a := 0), hj] at hc
  have ht := sub_eq_zero.mp hc.symm
  have hw := h.bound _ (periodLift_mem q)
  rw [← ht, dist_self, mul_zero, abs_nonpos_iff] at hw
  rw [h.μw_singleton, h.μz_singleton, RiemannSolver.jump, RiemannSolver.jump, ← ht]
  exact ⟨congrArg pressure hj, hw, sub_eq_zero.mpr (sub_eq_zero.mp hw).symm⟩

/-- On the test set the lifted pressure measure is the pushforward of the
restricted diffuse derivative. This also supplies integrability of the weight. -/
private theorem integral_lift (S : Acoustic.Slice u) (μ : SignedMeasure ℝ)
    (hμ : μ = (Acoustic.dp S.bv).map (liftAt z)) {A : Set ℝ} (hA : MeasurableSet A)
    (hp : ∀ q ∈ liftAt z ⁻¹' A, Acoustic.dp S.bv {q} = 0) :
    (∫ x in A, S.invSpeed (x : Circle) * direction μ x ∂μ.totalVariation) =
      S.pressureTerm (liftAt z ⁻¹' A) := by
  let f := fun x : ℝ => S.invSpeed (x : Circle)
  have hl := lift_embedding z
  have hf : f ∘ liftAt z = S.invSpeed := by
    funext q
    simp only [f, Function.comp_apply, lift_coe]
  have hres : μ.restrict A =
      ((Acoustic.diffuse (Acoustic.dp S.bv)).restrict (liftAt z ⁻¹' A)).map (liftAt z) := by
    rw [hμ, VectorMeasure.restrict_map _ hl.measurable hA,
      diffuse_restrict_eq _ (hl.measurable hA) hp]
  have hi : (μ.restrict A).Integrable f := by
    rw [hres, hl.integrable_map_vectorMeasure, hf]
    exact S.integrable.integrableOn
  rw [integral_direction μ hA hi, hres, hl.integral_map_vectorMeasure, S.pressureTerm_apply]
  simp only [f, lift_coe]

/-- The clamped primitive agrees with the difference of the signed wave
measures on every measurable set missing the lifted state jumps. The set
may extend outside the fundamental interval. Only velocity independence
at the frozen velocity is needed from the speed law. -/
theorem integral_off_jumps (h : F.OnProfile u B D)
    (inside : ∀ x, u x ∈ closedBall base b)
    (hvel : ∀ U ∈ closedBall base b,
      F.speed (velocity base, pressure U, entropy U) = F.speed U)
    (hdp : dp h.bv z = (Acoustic.dp h.bv).map (liftAt z))
    {A : Set ℝ} (hA : MeasurableSet A) (hoff : A ⊆ (jumpSites u z)ᶜ) :
    let v := (density F base b h.bv z).slice u z
    v.integral v.S A =
      (h.acoustic.μw.map (liftAt z)) A - (h.acoustic.μz.map (liftAt z)) A := by
  have hl := lift_embedding z
  have hs := hl.measurable hA
  have mem (q : Circle) : liftAt z q ∈ Ioc z (z+1) :=
    (AddCircle.equivIoc (1 : ℝ) z q).property
  have eq (q : Circle) (hq : q ∈ liftAt z ⁻¹' A) :
      Function.leftLim u (liftAt z q) = u (liftAt z q) :=
    by_contra fun hn => hoff hq ⟨mem q, hn⟩
  have ha (q : Circle) (hq : q ∈ liftAt z ⁻¹' A) := zero_atoms h (eq q hq)
  change (∫ x in A, (density F base b h.bv z).value x (leftEntropy u z x)
    ∂(dp h.bv z).totalVariation) = _
  calc
    _ = ∫ x in A, h.acoustic.invSpeed (x : Circle) * direction (dp h.bv z) x
        ∂(dp h.bv z).totalVariation := by
      rw [SignedMeasure.totalVariation_eq_variation, hdp, hl.variation_map,
        hl.setIntegral_map, hl.setIntegral_map]
      apply setIntegral_congr_fun hs
      intro q hq
      dsimp only
      rw [density_diagonal F h.bv inside (mem q) (congrArg pressure (eq q hq)),
        eq q hq, hvel _ (inside _), hdp]
      change _ = (F.speed (Acoustic.trace u (liftAt z q)))⁻¹ * _
      rw [Acoustic.trace_coe h.bv]
    _ = h.acoustic.pressureTerm (liftAt z ⁻¹' A) :=
      integral_lift h.acoustic _ hdp hA (fun q hq => (ha q hq).1)
    _ = _ := by
      rw [← h.acoustic.diffuse_sub, sub_apply,
        diffuse_eq _ hs (fun q hq => (ha q hq).2.1),
        diffuse_eq _ hs (fun q hq => (ha q hq).2.2),
        VectorMeasure.map_apply _ hl.measurable hA, VectorMeasure.map_apply _ hl.measurable hA]

/-- Existence form with the same exceptional set for all measurable tests. -/
theorem exists_integral_off_jumps (h : F.OnProfile u B D)
    (inside : ∀ x, u x ∈ closedBall base b)
    (hvel : ∀ U ∈ closedBall base b,
      F.speed (velocity base, pressure U, entropy U) = F.speed U)
    (hdp : dp h.bv z = (Acoustic.dp h.bv).map (liftAt z)) :
    let v := (density F base b h.bv z).slice u z
    ∃ J : Set ℝ, J.Countable ∧ ∀ A : Set ℝ, MeasurableSet A → A ⊆ Jᶜ →
      v.integral v.S A =
        (h.acoustic.μw.map (liftAt z)) A - (h.acoustic.μz.map (liftAt z)) A :=
  ⟨jumpSites u z, countable_jumpSites h.bv z, fun _ => integral_off_jumps h inside hvel hdp⟩

end BVPrimitive
end RunInput
end PeriodicEuler
end
end
