-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Variation
public import PeriodicEuler.Waves

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

/-! Contact and entropy variation at a fixed time. The period is cut at zero,
with the entire seam jump assigned to the representative 1.

* `PeriodBV.variation_eq_diffuse_add_jumps` derives the mass formula for BV profiles.
* `cubicContact_of_sums` works directly with series of real jump strengths.
* `ContactSlice.ofSigned` obtains the data from the wave measures.
* `ContactSlice.compare` applies even at a time of compound jumps.
* `ContactSlice.segment` and `ContactSlice.waveComparison` give the time quantifiers
  used in the continuation and long-time estimates. -/

theorem periodLift_mem (x : Circle) : periodLift x ∈ Ioc (0 : ℝ) 1 := by
  simpa only [periodLift, zero_add] using (AddCircle.equivIoc (1 : ℝ) 0 x).property

private theorem lift_coe {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    periodLift (x : Circle) = x :=
  AddCircle.equivIoc_coe_of_mem (a := 0) (by simpa using hx)

private theorem coe_lift (x : Circle) : (periodLift x : Circle) = x :=
  AddCircle.coe_equivIoc (a := 0)

private theorem lift_measurable : Measurable periodLift :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable

/-- The signed jump in a right-continuous scalar profile. -/
def periodJump (f : ℝ → ℝ) (x : Circle) : ℝ :=
  f (periodLift x) - Function.leftLim f (periodLift x)

private theorem clamp_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : periodClamp x = x := by
  rw [periodClamp, max_eq_left hx.1, min_eq_left hx.2]

variable {f : ℝ → ℝ}

private theorem clamp_right (hf : PeriodBV f) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Function.rightLim (f ∘ periodClamp) x = f x := by
  have hc : Continuous periodClamp := by unfold periodClamp; fun_prop
  have he := clamp_eq (Ioc_subset_Icc_self hx)
  have ht : ContinuousWithinAt (f ∘ periodClamp) (Ici x) x :=
    (hf.2.1 _).comp hc.continuousWithinAt (fun _ hy => periodClamp_mono hy)
  exact ht.rightLim_eq.trans (congrArg f he)

private theorem clamp_left (hf : PeriodBV f) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Function.leftLim (f ∘ periodClamp) x = Function.leftLim f x := by
  symm
  apply leftLim_eq_of_tendsto
  refine (hf.clampBV.tendsto_leftLim x).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hyx
  exact congrArg f (clamp_eq ⟨hy.le, (show y < x from hyx).le.trans hx.2⟩)

theorem PeriodBV.circleDerivative_singleton (hf : PeriodBV f) (x : Circle) :
    hf.circleDerivative {x} = periodJump f x := by
  have hq : Measurable (fun y : ℝ => (y : Circle)) := AddCircle.measurable_mk'
  have hset : (fun y : ℝ => (y : Circle)) ⁻¹' {x} ∩ Ioc 0 1 = {periodLift x} := by
    ext y
    change ((y : Circle) = x ∧ y ∈ Ioc (0 : ℝ) 1) ↔ y = periodLift x
    exact ⟨fun h => (lift_coe h.2).symm.trans (congrArg periodLift h.1),
      fun h => h.symm ▸ ⟨coe_lift x, periodLift_mem x⟩⟩
  rw [circleDerivative, VectorMeasure.map_apply _ hq (measurableSet_singleton x),
    VectorMeasure.restrict_apply _ measurableSet_Ioc (hq (measurableSet_singleton x)), hset,
    BoundedVariationOn.vectorMeasure_singleton, clamp_right hf (periodLift_mem x),
    clamp_left hf (periodLift_mem x), periodJump]

/-- Projection of (0,1] to the circle preserves the total mass of variation.
For the reverse inequality lift the signed measure back to the cut period. -/
private theorem variation_project (μ : SignedMeasure ℝ) :
    ((μ.restrict (Ioc 0 1)).map (fun x : ℝ => (x : Circle))).variation univ =
      μ.variation (Ioc 0 1) := by
  let q := fun x : ℝ => (x : Circle)
  have hq : Measurable q := AddCircle.measurable_mk'
  let ν := μ.restrict (Ioc 0 1)
  have hback : (ν.map q).map periodLift = ν := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ lift_measurable hs, VectorMeasure.map_apply _ hq
      (lift_measurable hs)]
    unfold ν
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc (hq (lift_measurable hs)),
      VectorMeasure.restrict_apply _ measurableSet_Ioc hs]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage]
    exact and_congr_left fun hx => by rw [show periodLift (q x) = x from lift_coe hx]
  have hm : ν.variation univ = μ.variation (Ioc 0 1) := by
    rw [show ν = μ.restrict (Ioc 0 1) from rfl, VectorMeasure.variation_restrict measurableSet_Ioc,
      Measure.restrict_apply_univ]
  rw [← hm]
  refine le_antisymm ((VectorMeasure.variation_map_le univ).trans_eq (Measure.map_apply hq
    MeasurableSet.univ)) ?_
  calc
    ν.variation univ = ((ν.map q).map periodLift).variation univ := by rw [hback]
    _ ≤ (ν.map q).variation.map periodLift univ := VectorMeasure.variation_map_le _
    _ = (ν.map q).variation univ := Measure.map_apply lift_measurable MeasurableSet.univ

/-- The Jordan total variation of the signed derivative is exactly the
partition variation used in the continuation estimates. -/
theorem PeriodBV.circleDerivative_mass (hf : PeriodBV f) :
    hf.circleDerivative.totalVariation.real univ = variation f := by
  rw [measureReal_def, SignedMeasure.totalVariation_eq_variation, circleDerivative,
    variation_project, BoundedVariationOn.variation_vectorMeasure_Ioc,
    eVariationOn.congr (fun x hx => clamp_right hf hx),
    eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt (hf.2.1 0)]
  rfl

/-- Countable additivity together with the Hahn–Jordan formula for the
variation of a singleton. The right side is the total minus the mass
outside the chosen set, so zero jumps may also be listed. -/
theorem signed_jump_mass {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : SignedMeasure X) {J : Set X} (hc : J.Countable) :
    HasSum (fun x : J => |μ {↑x}|) (μ.totalVariation.real univ - μ.totalVariation.real Jᶜ) := by
  have hs : (∑' x : J, μ.totalVariation {↑x}) = μ.totalVariation J :=
    tsum_measure_preimage_singleton (f := id) hc (fun x _ => measurableSet_singleton x)
  have hfin : (∑' x : J, μ.totalVariation {↑x}) ≠ ⊤ := hs.trans_ne (measure_ne_top _ _)
  have ht := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun x => measure_ne_top _ _), hs] at ht
  have he (x : J) : (μ.totalVariation {↑x}).toReal = |μ {↑x}| := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_singleton,
      toReal_eNorm, Real.norm_eq_abs]
  rw [← measureReal_add_measureReal_compl hc.measurableSet, add_sub_cancel_right]
  simpa only [he, measureReal_def] using ht

private theorem mass_eq_of_restrict_eq {X : Type*} [MeasurableSpace X] {μ ν : SignedMeasure X}
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : μ.restrict E = ν.restrict F) :
    μ.totalVariation.real E = ν.totalVariation.real F := by
  have hv := congrArg (fun ρ : SignedMeasure X => ρ.variation univ) h
  simp only [VectorMeasure.variation_restrict hE, VectorMeasure.variation_restrict hF,
    Measure.restrict_apply_univ] at hv
  rw [measureReal_def, measureReal_def, SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation, hv]

/-- The residual masses agree whenever the signed measures agree off J. -/
theorem diffuse_mass_eq {X : Type*} [MeasurableSpace X] {μ ν : SignedMeasure X} {J : Set X}
    (hJ : MeasurableSet J) (h : μ.restrict Jᶜ = ν.restrict Jᶜ) :
    μ.totalVariation.real Jᶜ = ν.totalVariation.real Jᶜ :=
  mass_eq_of_restrict_eq hJ.compl hJ.compl h

theorem PeriodBV.jump_mass (hf : PeriodBV f) {J : Set Circle} (hc : J.Countable) :
    HasSum (fun x : J => |periodJump f x|)
      (variation f - hf.circleDerivative.totalVariation.real Jᶜ) := by
  simpa only [hf.circleDerivative_singleton, hf.circleDerivative_mass] using
    signed_jump_mass hf.circleDerivative hc

theorem PeriodBV.variation_split (hf : PeriodBV f) {J : Set Circle} (hc : J.Countable) :
    variation f = hf.circleDerivative.totalVariation.real Jᶜ + ∑' x : J, |periodJump f x| := by
  rw [(hf.jump_mass hc).tsum_eq, add_sub_cancel]

/-- The points carrying nonzero mass. They are countable by finiteness
of the Jordan total variation. -/
def atomSites (μ : SignedMeasure Circle) : Set Circle :=
  Function.support (fun x => |μ {x}|)

theorem atomSites_countable (μ : SignedMeasure Circle) : (atomSites μ).Countable := by
  apply (Measure.countable_meas_level_set_pos (μ := μ.totalVariation)
    (measurable_id : Measurable (id : Circle → Circle))).mono
  intro x hx
  change 0 < μ.totalVariation {x}
  rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_singleton]
  exact eNorm_pos.mpr (abs_ne_zero.mp hx)

/-- Mass of the part without point atoms, including singular continuous mass. -/
def diffuseMass (μ : SignedMeasure Circle) : ℝ :=
  μ.totalVariation.real (atomSites μ)ᶜ

theorem diffuseMass_eq_of_signed {μ ν : SignedMeasure Circle}
    (h : μ.restrict (atomSites μ)ᶜ = ν.restrict (atomSites ν)ᶜ) :
    diffuseMass μ = diffuseMass ν :=
  mass_eq_of_restrict_eq (atomSites_countable μ).measurableSet.compl
    (atomSites_countable ν).measurableSet.compl h

/-- Absolute atomic mass as an unordered real series with countable support. -/
theorem signed_atomic_sum (μ : SignedMeasure Circle) :
    HasSum (fun x => |μ {x}|) (μ.totalVariation.real univ - diffuseMass μ) :=
  (hasSum_subtype_iff_of_support_subset (Subset.refl (atomSites μ))).mp
    (signed_jump_mass μ (atomSites_countable μ))

theorem diffuseMass_eq_of_subset (μ : SignedMeasure Circle) {J : Set Circle}
    (hc : J.Countable) (h : atomSites μ ⊆ J) :
    diffuseMass μ = μ.totalVariation.real Jᶜ := by
  have hs : HasSum (fun x => |μ {x}|) (μ.totalVariation.real univ - μ.totalVariation.real Jᶜ) :=
    (hasSum_subtype_iff_of_support_subset h).mp (signed_jump_mass μ hc)
  exact sub_right_injective ((signed_atomic_sum μ).unique hs)

theorem PeriodBV.variation_eq_diffuse_add_jumps (hf : PeriodBV f) :
    variation f = diffuseMass hf.circleDerivative + ∑' x : Circle, |periodJump f x| := by
  have hs := signed_atomic_sum hf.circleDerivative
  simp only [hf.circleDerivative_singleton, hf.circleDerivative_mass] at hs
  rw [hs.tsum_eq, add_sub_cancel]

/-- A Riemann jump can carry both acoustic waves and a contact. In
particular the absolute values of their entropy increments need not add. -/
structure CompoundContact (jump k α β L : ℝ) : Prop where
  split : ∃ sz sw : ℝ, jump = sz + k + sw ∧ |sz| ≤ L * |α|^3 ∧ |sw| ≤ L * |β|^3

/-- Rarefactions have zero entropy increment. Only the negative-strength
waves require the shock estimate. -/
theorem CompoundContact.of_shocks {j k α β L sz sw : ℝ} (hL : 0 ≤ L)
    (hj : j = sz + k + sw)
    (hz : α < 0 → |sz| ≤ L * |α|^3) (rz : 0 ≤ α → sz = 0)
    (hw : β < 0 → |sw| ≤ L * |β|^3) (rw' : 0 ≤ β → sw = 0) :
    CompoundContact j k α β L := by
  have aux {σ s : ℝ} (hs : σ < 0 → |s| ≤ L * |σ|^3) (hr : 0 ≤ σ → s = 0) :
      |s| ≤ L * |σ|^3 := by
    rcases lt_or_ge σ 0 with h | h
    · exact hs h
    · rw [hr h, abs_zero]
      positivity
  exact ⟨sz, sw, hj, aux hz rz, aux hw rw'⟩

theorem CompoundContact.error {j k α β L : ℝ} (h : CompoundContact j k α β L) :
    |(|j| - |k|)| ≤ L * (|α|^3 + |β|^3) := by
  obtain ⟨sz, sw, hj, hz, hw⟩ := h.split
  refine (abs_abs_sub_abs_le j k).trans ?_
  rw [show j - k = sz + sw by rw [hj]; ring, mul_add]
  exact (abs_add_le _ _).trans (add_le_add hz hw)

private theorem pair_cubes_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^3 + y^3 ≤ (x+y)^3 := by
  linarith only [mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]

/-- Only finite partial sums of the sound strengths are needed. The
diffuse part of the sound measures may be nonzero. -/
theorem sound_jump_cubes {ι : Type*} {α β : ι → ℝ} {A : ℝ}
    (hA : ∀ s : Finset ι, ∑ i ∈ s, (|α i| + |β i|) ≤ A) :
    Summable (fun i => |α i|^3 + |β i|^3) ∧ (∑' i, (|α i|^3 + |β i|^3)) ≤ A^3 := by
  have hs (s : Finset ι) : ∑ i ∈ s, (|α i|^3 + |β i|^3) ≤ A^3 := by
    calc
      _ ≤ ∑ i ∈ s, (|α i| + |β i|)^3 :=
        Finset.sum_le_sum fun i _ => pair_cubes_le _ _ (abs_nonneg _) (abs_nonneg _)
      _ ≤ (∑ i ∈ s, (|α i| + |β i|))^3 :=
        Compression.sum_cubes_le_cube (fun i _ => by positivity)
      _ ≤ A^3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hA s) 3
  have h := summable_of_sum_le (fun _ => by positivity) hs
  exact ⟨h, h.tsum_le_of_sum_le hs⟩

/-- Countably indexed comparison from two absolute jump sums with common
residual mass d. The sharper bound by the sum of cubes is retained. -/
theorem cubicContact {ι : Type*} {j k α β : ι → ℝ} {V K d A L : ℝ}
    (hL : 0 ≤ L) (hv : HasSum (fun i => |j i|) (V - d))
    (hk : HasSum (fun i => |k i|) (K - d))
    (hjump : ∀ i, CompoundContact (j i) (k i) (α i) (β i) L)
    (hA : ∀ s : Finset ι, ∑ i ∈ s, (|α i| + |β i|) ≤ A) :
    |V - K| ≤ L * (∑' i, (|α i|^3 + |β i|^3)) ∧
      L * (∑' i, (|α i|^3 + |β i|^3)) ≤ L * A^3 := by
  obtain ⟨hs, hle⟩ := sound_jump_cubes hA
  refine ⟨?_, mul_le_mul_of_nonneg_left hle hL⟩
  have h := hv.sub hk
  rw [sub_sub_sub_cancel_right] at h
  have ht := hs.hasSum.mul_left L
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (hjump i).error).1) ht.neg h,
    hasSum_le (fun i => (abs_le.mp (hjump i).error).2) h ht⟩

/-- Direct form for real series. The acoustic mass b represented by the
jumps may be strictly smaller than the full sound mass A. -/
theorem cubicContact_of_sums {ι : Type*} {j k α β : ι → ℝ} {V K d b A L D : ℝ}
    (hL : 0 ≤ L) (hD : L ≤ D) (hv : HasSum (fun i => |j i|) (V - d))
    (hk : HasSum (fun i => |k i|) (K - d))
    (hjump : ∀ i, CompoundContact (j i) (k i) (α i) (β i) L)
    (hb : HasSum (fun i => |α i| + |β i|) b) (hA : b ≤ A) :
    V ≤ K + D * A^3 ∧ K ≤ V + D * A^3 := by
  have hsum (s : Finset ι) : ∑ i ∈ s, (|α i| + |β i|) ≤ A :=
    (sum_le_hasSum s (fun _ _ => by positivity) hb).trans hA
  have ha : 0 ≤ A := by simpa using hsum ∅
  obtain ⟨h₁, h₂⟩ := cubicContact hL hv hk hjump hsum
  have h := abs_le.mp ((h₁.trans h₂).trans (mul_le_mul_of_nonneg_right hD (pow_nonneg ha 3)))
  constructor <;> linarith only [h]

/-- A wave measure pays for every finite subfamily of its atoms. -/
theorem WaveMass.atom_sum_le (μ : WaveMass) {J : Set Circle} {σ : J → ℝ}
    (h : ∀ x, |σ x| ≤ (μ : Measure Circle).real {↑x}) (s : Finset J) :
    ∑ x ∈ s, |σ x| ≤ WaveMass.size μ := by
  refine (Finset.sum_le_sum (fun x _ => h x)).trans
    (sum_measureReal_le_measureReal_univ (fun _ _ => measurableSet_singleton _) ?_)
  intro x _ y _ hxy
  exact disjoint_singleton.mpr (fun e => hxy (Subtype.ext e))

/-- One spatial slice of the contact and sound wave measures. J can include
compound or zero jumps. On its complement only equality of the two total
variation masses is required. Equality of signed restrictions suffices by
`diffuse_mass_eq`. At an atom the two sound contributions are signed. -/
structure ContactSlice (S : ℝ → ℝ) (W : Waves) (K L : ℝ) where
  bv : PeriodBV S
  μ : SignedMeasure Circle
  mass : μ.totalVariation.real univ = K
  J : Set Circle
  countable : J.Countable
  diffuse : bv.circleDerivative.totalVariation.real Jᶜ = μ.totalVariation.real Jᶜ
  α : J → ℝ
  β : J → ℝ
  z : ∀ x, |α x| ≤ (W.z : Measure Circle).real {↑x}
  w : ∀ x, |β x| ≤ (W.w : Measure Circle).real {↑x}
  jump : ∀ x : J, CompoundContact (periodJump S x) (μ {↑x}) (α x) (β x) L

namespace ContactSlice

section

variable {S : ℝ → ℝ} {W : Waves} {K L D a : ℝ}

/-- The signed wave formulation. Only atoms of the entropy derivative
or of the contact measure can affect the comparison. Taking their union
also detects a contact exactly cancelled by the sound entropy increments. -/
def ofSigned (hS : PeriodBV S) (μc μz μw : SignedMeasure Circle)
    (hc : μc.totalVariation.real univ = K)
    (hz : μz.totalVariation = (W.z : Measure Circle))
    (hw : μw.totalVariation = (W.w : Measure Circle))
    (hd : diffuseMass hS.circleDerivative = diffuseMass μc)
    (hj : ∀ x : Circle, periodJump S x ≠ 0 ∨ μc {x} ≠ 0 →
      CompoundContact (periodJump S x) (μc {x}) (μz {x}) (μw {x}) L) :
    ContactSlice S W K L where
  bv := hS
  μ := μc
  mass := hc
  J := atomSites hS.circleDerivative ∪ atomSites μc
  countable := (atomSites_countable _).union (atomSites_countable _)
  diffuse := by
    have hu := (atomSites_countable hS.circleDerivative).union (atomSites_countable μc)
    rw [← diffuseMass_eq_of_subset _ hu subset_union_left,
      ← diffuseMass_eq_of_subset _ hu subset_union_right]
    exact hd
  α x := μz {↑x}
  β x := μw {↑x}
  z x := by rw [← hz, ← Real.norm_eq_abs]; exact μz.norm_le_totalVariation _
  w x := by rw [← hw, ← Real.norm_eq_abs]; exact μw.norm_le_totalVariation _
  jump x := by
    apply hj
    simpa only [atomSites, mem_union, Function.mem_support, hS.circleDerivative_singleton,
      abs_ne_zero] using x.property

theorem nonneg (d : ContactSlice S W K L) : 0 ≤ K :=
  d.mass ▸ measureReal_nonneg

theorem sound_sum (d : ContactSlice S W K L) (s : Finset d.J) :
    ∑ x ∈ s, (|d.α x| + |d.β x|) ≤ W.total := by
  rw [Finset.sum_add_distrib, Waves.total, add_comm]
  exact add_le_add (WaveMass.atom_sum_le W.w d.w s) (WaveMass.atom_sum_le W.z d.z s)

theorem error (d : ContactSlice S W K L) (hL : 0 ≤ L) :
    |variation S - K| ≤ L * W.total^3 := by
  have hμ := signed_jump_mass d.μ d.countable
  rw [d.mass, ← d.diffuse] at hμ
  obtain ⟨h₁,h₂⟩ := cubicContact hL (d.bv.jump_mass d.countable) hμ d.jump d.sound_sum
  exact h₁.trans h₂

/-- The two pointwise comparisons, at any time, with a common upper
constant D and an optional upper bound on the sound mass. -/
theorem bounds (d : ContactSlice S W K L) (hL : 0 ≤ L) (hD : L ≤ D) (ha : W.total ≤ a) :
    variation S ≤ K + D * a^3 ∧ K ≤ variation S + D * a^3 := by
  have hW : 0 ≤ W.total := add_nonneg measureReal_nonneg measureReal_nonneg
  have he := (d.error hL).trans (mul_le_mul hD (pow_le_pow_left₀ hW ha 3)
    (pow_nonneg hW 3) (hL.trans hD))
  rw [abs_le] at he
  constructor <;> linarith only [he]

theorem compare (d : ContactSlice S W K L) (hL : 0 ≤ L) (hD : L ≤ D) :
    variation S ≤ K + D * W.total^3 ∧ K ≤ variation S + D * W.total^3 :=
  d.bounds hL hD le_rfl

end

variable {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ} {a k L D T : ℝ}

/-- The fields `Segment.initialJump` and `Segment.contactJump`. The start
is separate because the a.e. hypotheses give no information there. -/
theorem segment (hL : 0 ≤ L) (hD : L ≤ D)
    (h₀ : (W 0).total ≤ a) (ha : ∀ᵐ t : ℝ, t ∈ Icc 0 T → (W t).total ≤ a)
    (d₀ : ContactSlice (field U entropy 0) (W 0) (K 0) L)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc 0 T → Nonempty (ContactSlice (field U entropy t) (W t) (K t) L)) :
    variation (field U entropy 0) ≤ K 0 + D * a^3 ∧
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ variation (field U entropy t) + D * a^3 := by
  refine ⟨(d₀.bounds hL hD h₀).1, ?_⟩
  filter_upwards [hd,ha] with t ht hb
  intro hm
  exact ((ht hm).some.bounds hL hD (hb hm)).2

theorem segment_of_controlled {G : Gas} (hL : 0 ≤ L) (hD : L ≤ D)
    (h : Controlled G U (fun t => (W t).total) K a k T)
    (d₀ : ContactSlice (field U entropy 0) (W 0) (K 0) L)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc 0 T → Nonempty (ContactSlice (field U entropy t) (W t) (K t) L)) :
    variation (field U entropy 0) ≤ K 0 + D * a^3 ∧
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ variation (field U entropy t) + D * a^3 :=
  segment hL hD h.start.1 (h.bounds.mono fun _ ht hm => (ht hm).1) d₀ hd

/-- Contact component of `WaveComparison`, with the instantaneous
sound mass. -/
theorem contactJump (hL : 0 ≤ L) (hD : L ≤ D)
    (hd : ∀ᵐ t : ℝ, 0 ≤ t → Nonempty (ContactSlice (field U entropy t) (W t) (K t) L)) :
    ∀ᵐ t : ℝ, 0 ≤ t → K t ≤ variation (field U entropy t) + D * (W t).total^3 := by
  filter_upwards [hd] with t ht using fun hm => ((ht hm).some.compare hL hD).2

/-- The full predicate in `WaveComparison` after unfolding `soundMass`.
The velocity and pressure variation estimates are the independent inputs. -/
theorem waveComparison {C : ℝ} (hL : 0 ≤ L) (hD : L ≤ D)
    (hd : ∀ᵐ t : ℝ, 0 ≤ t → Nonempty (ContactSlice (field U entropy t) (W t) (K t) L))
    (hac : ∀ᵐ t : ℝ, 0 ≤ t →
      VarLe (field U velocity t) (C * (W t).total) ∧
      VarLe (field U pressure t) (C * (W t).total)) :
    ∀ᵐ t : ℝ, 0 ≤ t →
      VarLe (field U velocity t) (C * (W t).total) ∧
      VarLe (field U pressure t) (C * (W t).total) ∧
      K t ≤ variation (field U entropy t) + D * (W t).total^3 := by
  filter_upwards [hac,contactJump hL hD hd] with t ht hc
  exact fun hm => ⟨(ht hm).1, (ht hm).2, hc hm⟩

end ContactSlice

end PeriodicEuler
end
end
