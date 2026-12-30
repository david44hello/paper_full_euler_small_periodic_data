-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.AcousticVariation
public import PeriodicEuler.CircleMesh

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

open Acoustic

set_option autoImplicit false

/-! On a lifted open gap the increments of a right-continuous profile
use half-open subintervals. Their images remain disjoint for a gap of
length at most one, even across the period cut. Neither endpoint is used. -/

variable {u : Profile} {a b : ℝ}

namespace PeriodBV

/-- Sum of the variations of the velocity, pressure and entropy derivatives. -/
def stateVariation (hu : PeriodBV u) : Measure Circle :=
  (du hu).totalVariation + (dp hu).totalVariation + (derivative (entropy_bv hu)).totalVariation

instance stateVariation_finite (hu : PeriodBV u) : IsFiniteMeasure hu.stateVariation := by
  unfold stateVariation
  infer_instance

/-- The half-open arc pays for one state increment on any lift. -/
theorem edist_le_stateVariation (hu : PeriodBV u) (hab : a ≤ b) (hlen : b - a ≤ 1) :
    edist (u b) (u a) ≤ hu.stateVariation (arc a b) := by
  have bound {f : ℝ → ℝ} (hf : PeriodBV f) :
      edist (f b) (f a) ≤ (derivative hf).totalVariation (arc a b) := by
    rw [edist_dist, Real.dist_eq, ← derivative_arc hf hab hlen]
    exact (ENNReal.ofReal_le_ofReal (abs_le_variation _ (measurable_arc hlen))).trans_eq
      (ofReal_measureReal (measure_ne_top _ _))
  rw [Prod.edist_eq, Prod.edist_eq, stateVariation, add_apply, add_apply]
  exact max_le ((bound (velocity_bv hu)).trans (le_self_add.trans le_self_add))
    (max_le ((bound (pressure_bv hu)).trans (le_add_self.trans le_self_add))
      ((bound (entropy_bv hu)).trans le_add_self))

/-- Variation inside a lifted gap, including any interior jump at the seam.
The endpoints need not lie in the fundamental period or be continuity points. -/
theorem eVariationOn_Ioo_le_stateVariation (hu : PeriodBV u) (hlen : b - a ≤ 1) :
    eVariationOn u (Ioo a b) ≤ hu.stateVariation ((fun t : ℝ => (t : Circle)) '' Ioo a b) := by
  have inj : InjOn (fun t : ℝ => (t : Circle)) (Ioo a b) := by
    have sub : Ioo a b ⊆ Ioc a (a + 1) :=
      Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by linarith))
    exact fun _ hx _ hy => (AddCircle.coe_eq_coe_iff_of_mem_Ioc (sub hx) (sub hy)).mp
  apply iSup_le
  rintro ⟨n, f, hf, hm⟩
  let A (i : ℕ) := arc (f i) (f (i+1))
  have len (i : ℕ) : f (i+1) - f i ≤ 1 :=
    (sub_le_sub (hm (i+1)).2.le (hm i).1.le).trans hlen
  have sub (i : ℕ) : Ioc (f i) (f (i+1)) ⊆ Ioo a b :=
    fun _ hx => ⟨(hm i).1.trans hx.1, hx.2.trans_lt (hm (i+1)).2⟩
  have hd : (Finset.range n : Set ℕ).PairwiseDisjoint A :=
    fun i _ j _ hij => (hf.pairwise_disjoint_on_Ioc_succ hij).image inj (sub i) (sub j)
  calc
    _ ≤ ∑ i ∈ Finset.range n, hu.stateVariation (A i) :=
      Finset.sum_le_sum fun i _ => hu.edist_le_stateVariation (hf (Nat.le_succ i)) (len i)
    _ = hu.stateVariation (⋃ i ∈ Finset.range n, A i) :=
      (measure_biUnion_finset hd (fun i _ => measurable_arc (len i))).symm
    _ ≤ _ := measure_mono (iUnion₂_subset fun i _ => image_mono (sub i))

variable {W : Measure Circle} [IsFiniteMeasure W]

/-- Any larger finite measure works with constant one. -/
theorem eVariationOn_Ioo_le (hu : PeriodBV u) (hW : hu.stateVariation ≤ W)
    (hlen : b - a ≤ 1) :
    eVariationOn u (Ioo a b) ≤
      ENNReal.ofReal (W.real ((fun t : ℝ => (t : Circle)) '' Ioo a b)) := by
  rw [ofReal_measureReal]
  exact (hu.eVariationOn_Ioo_le_stateVariation hlen).trans (hW _)

/-- The scaled version allows a different normalization of the dominating measure. -/
theorem eVariationOn_Ioo_le_mul (hu : PeriodBV u) {K : ℝ}
    (hW : hu.stateVariation ≤ ENNReal.ofReal K • W) (hlen : b - a ≤ 1) :
    eVariationOn u (Ioo a b) ≤
      ENNReal.ofReal (K * W.real ((fun t : ℝ => (t : Circle)) '' Ioo a b)) := by
  rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]
  exact (hu.eVariationOn_Ioo_le_stateVariation hlen).trans (hW _)

/-- Each coordinate projection is 1-Lipschitz. This bounds the extra mass
in the mesh point count when the profile has a prescribed variation bound. -/
theorem stateVariation_univ_le (hu : PeriodBV u) {δ : ℝ} (hv : VarLe u δ) :
    hu.stateVariation.real univ ≤ 3 * δ := by
  have proj {g : State → ℝ} (hg : LipschitzWith 1 g) : variation (g ∘ u) ≤ δ := by
    apply VarLe.real
    refine ⟨hv.1, le_trans ?_ hv.2⟩
    simpa using hg.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ u (Icc 0 1))
  rw [stateVariation, measureReal_add_apply, measureReal_add_apply, du, dp,
    derivative_mass, derivative_mass, derivative_mass, show 3 * δ = δ + δ + δ by ring]
  refine add_le_add (add_le_add (proj LipschitzWith.prod_fst) (proj ?_)) (proj ?_)
  · simpa only [one_mul] using!
      (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ))
  · simpa only [one_mul] using!
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ))

/-- One finite measure for the state and all three signed wave families. -/
def samplingMeasure (hu : PeriodBV u) (μw μz μc : SignedMeasure Circle) : Measure Circle :=
  hu.stateVariation + (μw.totalVariation + μz.totalVariation + μc.totalVariation)

instance samplingMeasure_finite (hu : PeriodBV u) (μw μz μc : SignedMeasure Circle) :
    IsFiniteMeasure (hu.samplingMeasure μw μz μc) := by
  unfold samplingMeasure
  infer_instance

theorem samplingMeasure_dominates (hu : PeriodBV u) (μw μz μc : SignedMeasure Circle) :
    let V := hu.samplingMeasure μw μz μc
    hu.stateVariation ≤ V ∧ μw.totalVariation ≤ V ∧ μz.totalVariation ≤ V ∧ μc.totalVariation ≤ V :=
  ⟨Measure.le_add_right le_rfl,
    Measure.le_add_left (Measure.le_add_right (Measure.le_add_right le_rfl)),
    Measure.le_add_left (Measure.le_add_right (Measure.le_add_left le_rfl)),
    Measure.le_add_left (Measure.le_add_left le_rfl)⟩

/-- A sampled cell can be used on every integer translate of the mesh. -/
theorem eVariationOn_Ioo_add_int (hu : PeriodBV u) (k : ℤ) :
    eVariationOn u (Ioo (a + k) (b + k)) = eVariationOn u (Ioo a b) := by
  have he : u ∘ (fun t : ℝ => t + k) = u := by
    funext t
    simpa only [Function.comp_apply, mul_one] using hu.1.int_mul k t
  rw [← image_add_const_Ioo, ← eVariationOn.comp_eq_of_monotoneOn u _
    (fun _ _ _ _ h => add_le_add_left h _), he]

end PeriodBV

/-- The open-gap estimate needed in the sampling clause of `Drift.Cells`.
The ordering of the nodes gives the length bound even for a one-node mesh. -/
theorem Sampling.CircleMesh.gap_variation {W : Measure Circle} [IsFiniteMeasure W]
    {bad : Set Circle} {η : ℝ} (m : Sampling.CircleMesh W bad η) (hu : PeriodBV u)
    (hW : hu.stateVariation ≤ W) {i : ℕ} (hi : i ∈ m.grid.I) :
    eVariationOn u (Ioo (m.lift i) (m.lift (i+1))) ≤ ENNReal.ofReal η := by
  have inc : StrictMonoOn m.lift (Iic m.grid.n) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro j hj
    obtain ⟨hl, hr⟩ := (m.sample_point (m.grid.mem_I.mpr hj)).1
    exact hl.trans hr
  have hi' : i + 1 ≤ m.grid.n := m.grid.mem_I.mp hi
  have hlen : m.lift (i+1) - m.lift i ≤ 1 := by
    have h₀ := inc.monotoneOn (mem_Iic.mpr (Nat.zero_le _))
      (mem_Iic.mpr (m.grid.mem_I.mp hi).le) (Nat.zero_le i)
    have hn := inc.monotoneOn (mem_Iic.mpr hi') (mem_Iic.mpr le_rfl) hi'
    rw [m.period] at hn
    linarith
  have hpos := inc (mem_Iic.mpr (m.grid.mem_I.mp hi).le) (mem_Iic.mpr hi') (Nat.lt_succ_self i)
  exact (hu.eVariationOn_Ioo_le hW hlen).trans (ENNReal.ofReal_le_ofReal
    ((le_add_of_nonneg_right (sub_nonneg.mpr hpos.le)).trans (m.gap_bound hi)))

/-- The same bound on the copy of the gap containing a given real sample. -/
theorem Sampling.CircleMesh.gap_variation_add_int {W : Measure Circle} [IsFiniteMeasure W]
    {bad : Set Circle} {η : ℝ} (m : Sampling.CircleMesh W bad η) (hu : PeriodBV u)
    (hW : hu.stateVariation ≤ W) {i : ℕ} (hi : i ∈ m.grid.I) (k : ℤ) :
    eVariationOn u (Ioo (m.lift i + k) (m.lift (i+1) + k)) ≤ ENNReal.ofReal η := by
  rw [hu.eVariationOn_Ioo_add_int]
  exact m.gap_variation hu hW hi

end PeriodicEuler
end
end
