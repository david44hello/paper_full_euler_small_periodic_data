-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SampleProfile
public import PeriodicEuler.RiemannMeasures

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Sampling.CircleMesh
open Acoustic

set_option autoImplicit false

/-! The sampled wave measures in the restart lemma. Local constancy on the
lifted gaps rules out even singular continuous variation. The remaining
atoms are controlled by the solver assumptions on the sampled profile. -/

variable {W : Measure Circle} {bad : Set Circle} {η : ℝ}
variable (m : CircleMesh W bad η) {u : Profile}

/-- On a neighborhood of any lift off the nodes, the same cut is used
throughout. -/
theorem sampleProfile_locally_constant (u : Profile) {x : ℝ}
    (hx : (x : Circle) ∉ m.mesh.nodes) :
    ∀ᶠ y in 𝓝 x, m.sampleProfile u y = m.sampleProfile u x := by
  obtain ⟨i, hi, k, ht⟩ := m.exists_gap x
  have hl : m.lift i + k < x := by
    refine ht.1.lt_of_ne fun he => hx (m.mem_nodes.mpr ⟨i, hi, ?_⟩)
    have hk : ((k : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by simp⟩
    rw [← he, AddCircle.coe_add, hk, add_zero, node]
  filter_upwards [Ioo_mem_nhds hl ht.2] with y hy
  rw [m.sampleProfile_eq_add_int u hi k (mem_Ico_of_Ioo hy), m.sampleProfile_eq_add_int u hi k ht]

/-- Control the variation before projection to the circle. At the right
end of the fundamental period the constant extension still takes its
values in the same gap, by continuity of the clipping map. -/
theorem sampleProfile_derivative_support {g : State → ℝ}
    (hg : PeriodBV (g ∘ m.sampleProfile u)) :
    (derivative hg).totalVariation (↑m.mesh.nodes : Set Circle)ᶜ = 0 := by
  have hπ : Measurable (fun t : ℝ => (t : Circle)) := AddCircle.measurable_mk'
  have hs := m.mesh.nodes.countable_toSet.measurableSet.compl
  rw [SignedMeasure.totalVariation_eq_variation, derivative]
  apply nonpos_iff_eq_zero.mp
  refine (VectorMeasure.variation_map_le _).trans ?_
  rw [Measure.map_apply hπ hs, VectorMeasure.variation_restrict measurableSet_Ioc,
    Measure.restrict_apply (hπ hs)]
  apply le_of_eq
  apply measure_null_of_locally_null
  rintro x ⟨hx, hx₀, hx₁⟩
  have hc : Continuous clip := by unfold clip; fun_prop
  have he : clip x = x := by rw [clip, max_eq_left hx₀.le, min_eq_left hx₁]
  have ht : Tendsto clip (𝓝 x) (𝓝 x) := by simpa only [he] using hc.tendsto x
  have hconst := ht.eventually (m.sampleProfile_locally_constant u hx)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hconst
  refine ⟨Ioo a b, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hab), ?_⟩
  apply nonpos_iff_eq_zero.mp
  refine (clipped_bv hg).variation_vectorMeasure_Ioo_le.trans_eq ?_
  apply eVariationOn.constant_on
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  exact congrArg g ((hsub hy).trans (hsub hz).symm)

/-- For a countable set of sites, support of the total variation amounts
to absence of a diffuse part and vanishing signed atoms elsewhere. -/
private theorem support_iff (μ : SignedMeasure Circle) {J : Set Circle} (hJ : J.Countable) :
    μ.totalVariation Jᶜ = 0 ↔ diffuse μ = 0 ∧ ∀ q ∉ J, μ {q} = 0 := by
  have aux (ha : ∀ q ∉ J, μ {q} = 0) : diffuse μ = 0 ↔ μ.totalVariation Jᶜ = 0 := by
    have hsub : atomSites μ ⊆ J := by
      intro q hq
      exact by_contra fun hn => hq (abs_eq_zero.mpr (ha q hn))
    rw [← VectorMeasure.variation_eq_zero, ← SignedMeasure.totalVariation_eq_variation,
      ← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff (measure_ne_top _ _),
      diffuse_mass, diffuseMass_eq_of_subset μ hJ hsub, measureReal_eq_zero_iff (measure_ne_top _ _)]
  constructor
  · intro h
    have ha : ∀ q ∉ J, μ {q} = 0 := by
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_eq_zero
        hJ.measurableSet.compl] at h
      exact fun q hq => h _ (singleton_subset_iff.mpr hq) (measurableSet_singleton q)
    exact ⟨(aux ha).mpr h, ha⟩
  · rintro ⟨hd, ha⟩
    exact (aux ha).mp hd

/-- Every scalar BV component of the sampled data has purely atomic
derivative. -/
theorem sampleProfile_diffuse_eq_zero {g : State → ℝ}
    (hg : PeriodBV (g ∘ m.sampleProfile u)) :
    diffuse (derivative hg) = 0 :=
  ((support_iff _ m.mesh.nodes.countable_toSet).mp (m.sampleProfile_derivative_support hg)).1

variable {F : RiemannSolver} {B D : ℝ}

/-- Equal traces force both sound strengths to vanish by the velocity
bound and balance. The zero-strength rarefaction clauses then force
both contact entropy traces to equal the common entropy. -/
private theorem atoms_zero_of_continuous {v : Profile} (h : F.OnProfile v B D) {q : Circle}
    (hc : ContinuousAt v (periodLift q)) :
    h.acoustic.μw {q} = 0 ∧ h.acoustic.μz {q} = 0 ∧ h.μc {q} = 0 := by
  have he := hc.continuousWithinAt.leftLim_eq
  have hw := h.bound _ (periodLift_mem q)
  have hz := h.z _ (periodLift_mem q)
  have hs := h.w _ (periodLift_mem q)
  rw [he, dist_self, mul_zero, abs_nonpos_iff] at hw
  rw [he] at hz hs
  have ha : F.α (v (periodLift q)) (v (periodLift q)) = 0 :=
    sub_eq_zero.mpr (sub_eq_zero.mp hw).symm
  rw [h.μw_singleton, h.μz_singleton, h.μc_singleton]
  simp only [RiemannSolver.jump, he]
  exact ⟨hw, ha, sub_eq_zero.mpr ((sub_eq_zero.mp (hs.rare hw.ge)).symm.trans
    (sub_eq_zero.mp (hz.rare ha.ge)).symm)⟩

/-- The three support hypotheses of `RiemannChart.samples`, in order.
No assumption on the original profile or extra diagonal law is needed. -/
theorem sampleProfile_wave_support (h : F.OnProfile (m.sampleProfile u) B D) :
    h.acoustic.μw.totalVariation (↑m.mesh.nodes : Set Circle)ᶜ = 0 ∧
    h.acoustic.μz.totalVariation (↑m.mesh.nodes : Set Circle)ᶜ = 0 ∧
    h.μc.totalVariation (↑m.mesh.nodes : Set Circle)ᶜ = 0 := by
  have hv : diffuse (du h.acoustic.bv) = 0 :=
    m.sampleProfile_diffuse_eq_zero (velocity_bv h.acoustic.bv)
  have hp : diffuse (dp h.acoustic.bv) = 0 :=
    m.sampleProfile_diffuse_eq_zero (pressure_bv h.acoustic.bv)
  have ht : h.acoustic.pressureTerm = 0 := by
    rw [Slice.pressureTerm, hp, VectorMeasure.withDensity_zero_vectorMeasure]
  have ha (q : Circle) (hq : q ∉ m.mesh.nodes) :=
    atoms_zero_of_continuous h (q := q) (m.sampleProfile_continuousAt u (by
      rw [show (periodLift q : Circle) = q from AddCircle.coe_equivIoc (a := 0)]
      exact hq))
  have hs := m.mesh.nodes.countable_toSet
  refine ⟨(support_iff _ hs).mpr ⟨?_, fun q hq => (ha q hq).1⟩,
    (support_iff _ hs).mpr ⟨?_, fun q hq => (ha q hq).2.1⟩,
    (support_iff _ hs).mpr ⟨?_, fun q hq => (ha q hq).2.2⟩⟩
  · rw [h.acoustic.diffuse_w, hv, ht, add_zero, smul_zero]
  · rw [h.acoustic.diffuse_z, hv, ht, sub_zero, smul_zero]
  · rw [h.diffuse]
    exact m.sampleProfile_diffuse_eq_zero (entropy_bv h.bv)

end Sampling.CircleMesh
end PeriodicEuler
end
end
