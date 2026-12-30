-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Jump

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Acoustic

/-!
# Acoustic wave measures on the circle

`velocityCharge_of_arc` uses just the sum of the signed waves on short
half-open arcs. For given signed waves, `velocityCharge_of_identities`
derives that sum from the diffuse formulas and balance of the atoms.

`Slice.ofRiemann` constructs the data from a periodic BV state, sound speed
and the intermediate velocity of the Riemann solver. `Slice.μw` and
`Slice.μz` give the signed measures. Use `velocityCharge` when the supplied
wave masses agree with `Slice.waves` on almost every nonnegative time slice.
-/

/-- The half-open arc is the correct convention for a right-continuous trace. -/
def arc (x y : ℝ) : Set Circle := (fun r : ℝ => (r : Circle)) '' Ioc x y

theorem measurable_arc {x y : ℝ} (h : y - x ≤ 1) : MeasurableSet (arc x y) :=
  measurableSet_Ioc.image_of_measurable_injOn project_measurable (project_injective h)

theorem abs_le_amount (μ : SignedMeasure Circle) {x y : ℝ} (h : y - x ≤ 1) :
    |μ (arc x y)| ≤ WaveMass.amount (mass μ) (closedArc x y h) := by
  exact (abs_le_variation μ (measurable_arc h)).trans
    (measureReal_mono (image_mono Ioc_subset_Icc_self))

/-- The arc inequality on a single slice. Only the half-open arc is
used for the signed increment. The closed arc can have more mass. -/
theorem charge_of_arc {μw μz : SignedMeasure Circle} {x y a b : ℝ}
    (h : y - x ≤ 1) (he : (μw + μz) (arc x y) = b - a) :
    dist a b ≤ WaveMass.amount (mass μw) (closedArc x y h) +
      WaveMass.amount (mass μz) (closedArc x y h) := by
  rw [dist_comm, Real.dist_eq, ← he, add_apply]
  exact (abs_add_le _ _).trans (add_le_add (abs_le_amount μw h) (abs_le_amount μz h))

/-- An interface for signed waves obtained by any construction. -/
theorem velocityCharge_of_arc {U : Flow} {W : ℝ → Waves}
    (ha : ∀ᵐ t : ℝ, 0 ≤ t → ∃ μw μz : SignedMeasure Circle,
      (W t).w = mass μw ∧ (W t).z = mass μz ∧
      ∀ x y : ℝ, x < y → y - x ≤ 1 →
        (μw + μz) (arc x y) = field U velocity t y - field U velocity t x) :
    VelocityCharge U W := by
  filter_upwards [ha] with t ht
  intro ht₀ x y hxy h
  obtain ⟨μw, μz, hw, hz, ha'⟩ := ht ht₀
  rw [hw, hz]
  exact charge_of_arc h (ha' x y hxy h)

/-! ### Stieltjes derivative on one period -/

private theorem arc_translate (x y d : ℝ)
    (hd : Function.Periodic (fun r : ℝ => (r : Circle)) d) :
    arc (x - d) (y - d) = arc x y := by
  ext z
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨a + d, ⟨by linarith, by linarith⟩, hd a⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨a - d, ⟨by linarith, by linarith⟩, hd.sub_eq a⟩

/-- Split at a cut anywhere on a short lift. In particular the two images
are disjoint even if the whole lift has length exactly one. -/
theorem arc_split (μ : SignedMeasure Circle) {x a y : ℝ}
    (hxa : x ≤ a) (hay : a ≤ y) (h : y - x ≤ 1) :
    μ (arc x y) = μ (arc x a) + μ (arc a y) := by
  have hd : Disjoint (arc x a) (arc a y) := by
    rw [disjoint_left]
    rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩ ⟨v, ⟨hv, hv'⟩, heq⟩
    have eq := project_injective h (show v ∈ Ioc x y from ⟨hxa.trans_lt hv, hv'⟩)
      ⟨hu, hu'.trans hay⟩ heq
    exact (hu'.trans_lt hv).ne eq.symm
  have eq : arc x y = arc x a ∪ arc a y := by
    unfold arc
    rw [← image_union, Ioc_union_Ioc_eq_Ioc hxa hay]
  rw [eq, VectorMeasure.of_union hd (measurable_arc (by linarith)) (measurable_arc (by linarith))]

/-- It suffices to identify increments inside the fundamental interval.
Periodicity then gives all lifts, including arcs across the seam. -/
theorem arc_of_base {μ : SignedMeasure Circle} {f : ℝ → ℝ} (hp : Function.Periodic f 1)
    (hb : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (arc a b) = f b - f a)
    {x y : ℝ} (hxy : x ≤ y) (h : y - x ≤ 1) : μ (arc x y) = f y - f x := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : a ≤ b) (hlen : b - a ≤ 1) :
      μ (arc a b) = f b - f a := by
    rcases le_total b 1 with h₁ | h₁
    · exact hb a b ha hab h₁
    rw [arc_split μ ha' h₁ hlen, hb a 1 ha ha' le_rfl, ← arc_translate 1 b 1 project_periodic,
      sub_self, hb 0 (b - 1) le_rfl (by linarith) (by linarith), hp.sub_eq]
    have hp₀ : f 1 = f 0 := by simpa using hp 0
    rw [hp₀]
    ring
  let d : ℝ := ⌊x⌋ * (1 : ℝ)
  have hd : Function.Periodic f d := hp.int_mul ⌊x⌋
  rw [← arc_translate x y d (project_periodic.int_mul ⌊x⌋), aux, hd.sub_eq, hd.sub_eq]
  · simp only [d, mul_one, sub_nonneg, Int.floor_le]
  · unfold d
    linarith [Int.lt_floor_add_one x]
  · exact sub_le_sub_right hxy d
  · linarith

theorem derivative_arc {f : ℝ → ℝ} (hf : PeriodBV f) {x y : ℝ}
    (hxy : x ≤ y) (h : y - x ≤ 1) : derivative hf (arc x y) = f y - f x := by
  refine arc_of_base hf.1 ?_ hxy h
  intro a b ha hab hb
  rw [arc, derivative_image hf measurableSet_Ioc (Ioc_subset_Ioc ha hb),
    BoundedVariationOn.vectorMeasure_Ioc _ hab, clipped_right hf ⟨ha.trans hab, hb⟩,
    clipped_right hf ⟨ha, hab.trans hb⟩]

/-! ### Atomic and diffuse parts -/

theorem atoms_singleton {a : Circle → ℝ} (ha : Summable a) (q : Circle) :
    atoms a {q} = a q := by
  rw [atoms, withDensityᵥ_apply (integrable_count_iff.mpr ha.norm) (measurableSet_singleton q),
    integral_singleton]
  simp [measureReal_def]

theorem atoms_add {a b : Circle → ℝ} (ha : Summable a) (hb : Summable b) :
    atoms a + atoms b = atoms (a + b) :=
  (withDensityᵥ_add (integrable_count_iff.mpr ha.norm) (integrable_count_iff.mpr hb.norm)).symm

@[simp] theorem diffuse_singleton (μ : SignedMeasure Circle) (q : Circle) :
    diffuse μ {q} = 0 := by
  rw [diffuse, sub_apply, atoms_singleton (summable_atoms μ), sub_self]

/-- The atomic term is a countable sum, including when the set itself
is uncountable. -/
theorem atoms_apply {a : Circle → ℝ} (ha : Summable a) {s : Set Circle} (hs : MeasurableSet s) :
    atoms a s = ∑' q : ↥(s ∩ Function.support a), a q := by
  have hi : Integrable a Measure.count := integrable_count_iff.mpr ha.norm
  have hc : (s ∩ Function.support a).Countable := ha.countable_support.mono inter_subset_right
  rw [atoms, withDensityᵥ_apply hi hs,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := a) hs
      (show s ∩ Function.support a ⊆ s from inter_subset_left) (by
        intro q hq
        by_contra hn
        exact hq.2 ⟨hq.1, hn⟩),
    setIntegral_countable a hc hi.integrableOn]
  simp [measureReal_def]

/-- On the compact metric circle, vanishing singleton values of a signed
measure imply that its total variation is atomless. -/
theorem noAtoms_of_singleton {μ : SignedMeasure Circle} (h : ∀ q : Circle, μ {q} = 0) :
    NoAtoms μ.totalVariation := by
  constructor
  intro s hs
  have ho (q : Circle) : ∃ V : Set Circle, q ∈ V ∧ IsOpen V ∧ μ.totalVariation V <
      μ.totalVariation s := by
    have he : μ.totalVariation {q} = 0 := by
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_singleton, h]
      simp
    obtain ⟨V, hV, hopen, hlt⟩ := Set.exists_isOpen_lt_of_lt {q} _
      (he.trans_lt hs.pos)
    exact ⟨V, hV (mem_singleton _), hopen, hlt⟩
  choose V hm hop hlt using ho
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hop
    (fun q _ => mem_iUnion.mpr ⟨q, hm q⟩)
  have hnull : μ.totalVariation (⋃ q ∈ (t : Set Circle), s ∩ V q) = 0 := by
    rw [measure_biUnion_null_iff t.countable_toSet]
    intro q _
    exact (hs.measure_eq_zero_or_eq inter_subset_left).resolve_right
      ((measure_mono inter_subset_right).trans_lt (hlt q)).ne
  apply hs.measure_ne_zero
  apply measure_mono_null _ hnull
  intro q hq
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (ht (mem_univ q))
  exact mem_iUnion₂.mpr ⟨p, hp, hq, hqp⟩

theorem diffuse_noAtoms (μ : SignedMeasure Circle) : NoAtoms (diffuse μ).totalVariation :=
  noAtoms_of_singleton (diffuse_singleton μ)

/-- Diffuse and singleton identities determine the sum on every Borel set.
The pressure term may be any common signed measure. -/
theorem sum_of_identities {μw μz du P : SignedMeasure Circle}
    (hw : diffuse μw = (1 / 2 : ℝ) • (diffuse du + P))
    (hz : diffuse μz = (1 / 2 : ℝ) • (diffuse du - P))
    (hj : ∀ q : Circle, μw {q} + μz {q} = du {q}) :
    μw + μz = du := by
  have hc : diffuse μw + diffuse μz = diffuse du := by
    rw [hw, hz, sub_eq_add_neg, ← smul_add, add_add_add_comm, add_neg_cancel, add_zero,
      smul_add, ← add_smul, add_halves, one_smul]
  have ha : atoms (fun q => μw {q}) + atoms (fun q => μz {q}) = atoms (fun q => du {q}) := by
    rw [atoms_add (summable_atoms μw) (summable_atoms μz)]
    exact congrArg atoms (funext hj)
  unfold diffuse at hc
  rw [sub_add_sub_comm, ha] at hc
  exact sub_left_inj.mp hc

/-- Only the diffuse identities and pointwise Riemann balance are needed
when the signed waves have already been supplied. -/
theorem velocityCharge_of_identities {U : Flow} {W : ℝ → Waves}
    (ha : ∀ᵐ t : ℝ, 0 ≤ t → ∃ (hv : PeriodBV (field U velocity t))
        (μw μz P : SignedMeasure Circle),
      (W t).w = mass μw ∧ (W t).z = mass μz ∧
      diffuse μw = (1 / 2 : ℝ) • (diffuse (derivative hv) + P) ∧
      diffuse μz = (1 / 2 : ℝ) • (diffuse (derivative hv) - P) ∧
      ∀ x ∈ Ioc (0 : ℝ) 1, μw {(x : Circle)} + μz {(x : Circle)} =
        field U velocity t x - Function.leftLim (field U velocity t) x) :
    VelocityCharge U W := by
  apply velocityCharge_of_arc
  filter_upwards [ha] with t ht
  intro ht₀
  obtain ⟨hv, μw, μz, P, hw, hz, hdw, hdz, hj⟩ := ht ht₀
  have he : μw + μz = derivative hv := by
    apply sum_of_identities hdw hdz
    intro q
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ioc q
    rw [derivative_singleton, hj x hx]
  refine ⟨μw, μz, hw, hz, ?_⟩
  intro x y hxy h
  rw [he, derivative_arc hv hxy.le h]

/-! ### Components of the state and weighting by inverse sound speed -/

variable {u : Profile}

namespace Slice

variable (S : Slice u)

theorem balance_point (q : Circle) : S.β q + S.α q = du S.bv {q} := by
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ioc q
  exact (S.balance x hx).trans (component_jump S.bv continuous_fst (velocity_bv S.bv) x).symm

theorem summable_z : Summable S.α := by
  have he : S.α = (fun q => du S.bv {q}) - S.β := by
    funext q
    rw [Pi.sub_apply, ← S.balance_point, add_sub_cancel_left]
  rw [he]
  exact (summable_atoms _).sub S.summable_w

theorem pressureTerm_apply (s : Set Circle) :
    S.pressureTerm s = ∫ᵛ q in s, S.invSpeed q
      ∂[ContinuousLinearMap.mul ℝ ℝ; diffuse (dp S.bv)] :=
  VectorMeasure.withDensity_apply S.integrable

@[simp] theorem pressureTerm_singleton (q : Circle) : S.pressureTerm {q} = 0 := by
  rw [S.pressureTerm_apply, VectorMeasure.integral_singleton, diffuse_singleton, map_zero]

theorem pressureTerm_noAtoms : NoAtoms S.pressureTerm.totalVariation :=
  noAtoms_of_singleton S.pressureTerm_singleton

@[simp] theorem μw_singleton (q : Circle) : S.μw {q} = S.β q := by
  simp only [μw, add_apply, smul_apply, diffuse_singleton, pressureTerm_singleton,
    add_zero, smul_zero, atoms_singleton S.summable_w, zero_add]

@[simp] theorem μz_singleton (q : Circle) : S.μz {q} = S.α q := by
  simp only [μz, add_apply, smul_apply, sub_apply, diffuse_singleton, pressureTerm_singleton,
    sub_zero, smul_zero, atoms_singleton S.summable_z, zero_add]

theorem diffuse_w : diffuse S.μw = (1 / 2 : ℝ) • (diffuse (du S.bv) + S.pressureTerm) := by
  rw [diffuse, show (fun q => S.μw {q}) = S.β from funext S.μw_singleton, μw, add_sub_cancel_right]

theorem diffuse_z : diffuse S.μz = (1 / 2 : ℝ) • (diffuse (du S.bv) - S.pressureTerm) := by
  rw [diffuse, show (fun q => S.μz {q}) = S.α from funext S.μz_singleton, μz, add_sub_cancel_right]

theorem sum_eq_du : S.μw + S.μz = du S.bv := by
  apply sum_of_identities S.diffuse_w S.diffuse_z
  intro q
  rw [S.μw_singleton, S.μz_singleton, S.balance_point]

theorem sum_arc {x y : ℝ} (hxy : x ≤ y) (h : y - x ≤ 1) :
    (S.μw + S.μz) (arc x y) = velocity (u y) - velocity (u x) := by
  rw [S.sum_eq_du]
  exact derivative_arc (velocity_bv S.bv) hxy h

theorem charge {x y : ℝ} (hxy : x ≤ y) (h : y - x ≤ 1) :
    dist (velocity (u x)) (velocity (u y)) ≤
      WaveMass.amount S.waves.w (closedArc x y h) + WaveMass.amount S.waves.z (closedArc x y h) :=
  charge_of_arc h (S.sum_arc hxy h)

end Slice

/-- The wave masses on ordinary time slices give the hypothesis of
`shock_of_clusters` in Jump.lean. -/
theorem velocityCharge {U : Flow} {W : ℝ → Waves}
    (ha : ∀ᵐ t : ℝ, 0 ≤ t → ∃ S : Slice (U t), W t = S.waves) :
    VelocityCharge U W := by
  filter_upwards [ha] with t ht
  intro ht₀ x y hxy h
  obtain ⟨S, hS⟩ := ht ht₀
  rw [hS]
  exact S.charge hxy.le h

/-! ### Construction from Riemann traces -/

end Acoustic
end PeriodicEuler
end
end
