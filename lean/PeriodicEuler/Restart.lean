-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler

variable {ι α : Type*} {x y d : ι → ℝ} {B M N e : ℝ}

private theorem restart_cube_le {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b + e) (hl : B * l ≤ a) :
    a ^ 3 ≤ (if B / 2 * l ≤ b then b ^ 3 else 0) + 3 * e * a ^ 2 := by
  split
  · -- The remainder after subtracting the tangent at a is (b - a)² (b + 2a).
    linarith only [mul_nonneg (sq_nonneg (b - a)) (show 0 ≤ b + 2 * a by positivity),
      mul_le_mul_of_nonneg_right hab (sq_nonneg a)]
  · next h =>
      have hsmall : a ≤ 2 * e := by linarith
      linarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg a), pow_nonneg ha 3]

/-- Lemma 2.6(ii), finite estimate. The total sampled mass controls the whole
error, even when the number of disjoint intervals grows. The signs of the
threshold and lengths are immaterial once the sampled density bound holds. -/
theorem restart_sum_cubes_le {s : Finset ι} (he : 0 ≤ e)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hm : ∑ i ∈ s, x i ≤ M) (hxy : ∀ i ∈ s, x i ≤ y i + e)
    (hd : ∀ i ∈ s, B * d i ≤ x i) :
    ∑ i ∈ s, x i ^ 3 ≤
      (∑ i ∈ s.filter (fun i => B / 2 * d i ≤ y i), y i ^ 3) + 3 * e * M ^ 2 := by
  have hs : ∑ i ∈ s, x i ^ 2 ≤ M ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg hx).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg hx) hm 2)
  calc
    _ ≤ ∑ i ∈ s, ((if B / 2 * d i ≤ y i then y i ^ 3 else 0) + 3 * e * x i ^ 2) :=
      Finset.sum_le_sum fun i hi => restart_cube_le (hx i hi) (hy i hi) (hxy i hi) (hd i hi)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _

variable {I : ι → Set α}

/-- A finite disjoint family contributes at most the concentration. The
total mass bound gives boundedness of the real supremum. -/
theorem sum_cubes_le_cubeConcentration (hx : ∀ i, 0 ≤ x i)
    (hm : ∀ s : Finset ι, (s : Set ι).PairwiseDisjoint I → ∑ i ∈ s, x i ≤ M)
    {s : Finset ι} (hs : (s : Set ι).PairwiseDisjoint I) (hd : ∀ i ∈ s, B * d i ≤ x i) :
    ∑ i ∈ s, x i ^ 3 ≤ cubeConcentration I d x B := by
  refine le_csSup ?_ ⟨s, hs, hd, rfl⟩
  refine ⟨M ^ 3, ?_⟩
  rintro _ ⟨t, ht, _, rfl⟩
  calc
    _ ≤ ∑ i ∈ t, M ^ 2 * x i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiM : x i ≤ M := (Finset.single_le_sum (fun j _ => hx j) hi).trans (hm t ht)
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx i) hiM 2) (hx i)
    _ ≤ M ^ 3 := by
      rw [← Finset.mul_sum, pow_succ M 2]
      exact mul_le_mul_of_nonneg_left (hm t ht) (sq_nonneg M)

/-- Passing the uniform finite estimate to all disjoint families. -/
theorem restart_cubeConcentration_le (he : 0 ≤ e) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hm : ∀ s : Finset ι, (s : Set ι).PairwiseDisjoint I → ∑ i ∈ s, x i ≤ M)
    (hn : ∀ s : Finset ι, (s : Set ι).PairwiseDisjoint I → ∑ i ∈ s, y i ≤ N)
    (hxy : ∀ i, x i ≤ y i + e) :
    cubeConcentration I d x B ≤ cubeConcentration I d y (B / 2) + 3 * e * M ^ 2 := by
  refine csSup_le ⟨0, ∅, by simp⟩ ?_
  rintro _ ⟨s, hs, hd, rfl⟩
  refine (restart_sum_cubes_le he (fun i _ => hx i) (fun i _ => hy i) (hm s hs)
    (fun i _ => hxy i) hd).trans (add_le_add_left ?_ _)
  exact sum_cubes_le_cubeConcentration hy hn
    (hs.subset (Finset.filter_subset _ _)) (fun i hi => (Finset.mem_filter.mp hi).2)

/-- Lemma 2.6(ii). The sampled families may vary freely along the filter.
The error need only tend to zero uniformly in the interval label. -/
theorem limsup_restart_cubeConcentration_le {τ : Type*} {l : Filter τ} [NeBot l]
    {sample : τ → ι → ℝ} {err : τ → ℝ} (herr : Tendsto err l (𝓝 0))
    (hy : ∀ i, 0 ≤ y i)
    (hn : ∀ s : Finset ι, (s : Set ι).PairwiseDisjoint I → ∑ i ∈ s, y i ≤ N)
    (h : ∀ᶠ t in l, 0 ≤ err t ∧ (∀ i, 0 ≤ sample t i) ∧
      (∀ s : Finset ι, (s : Set ι).PairwiseDisjoint I → ∑ i ∈ s, sample t i ≤ M) ∧
      ∀ i, sample t i ≤ y i + err t) :
    limsup (fun t => cubeConcentration I d (sample t) B) l ≤
      cubeConcentration I d y (B / 2) := by
  have ht : Tendsto (fun t => cubeConcentration I d y (B / 2) + 3 * err t * M ^ 2) l
      (𝓝 (cubeConcentration I d y (B / 2))) := by
    simpa using ((herr.const_mul 3).mul_const (M ^ 2)).const_add (cubeConcentration I d y (B / 2))
  refine (limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  · filter_upwards [h] with t ht'
    obtain ⟨he, hx, hm, hxy⟩ := ht'
    exact restart_cubeConcentration_le he hx hy hm hn hxy
  · apply isCoboundedUnder_le_of_eventually_le l (x := (0 : ℝ))
    filter_upwards [h] with t ht'
    simpa using sum_cubes_le_cubeConcentration (d := d) (B := B) ht'.2.1 ht'.2.2.1
      (s := ∅) (by simp) (by simp)

/-- Finite-measure version for a sampling error Cε as ε tends to zero from
above. Disjointness and measurability give both mass bounds. -/
theorem limsup_restart_measure_le [MeasurableSpace α] {μ : ℝ → Measure α}
    [∀ ε, IsFiniteMeasure (μ ε)] {ν : Measure α} [IsFiniteMeasure ν] {C : ℝ}
    (hI : ∀ i, MeasurableSet (I i)) (hC : 0 ≤ C)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (μ ε).real univ ≤ M ∧
      ∀ i, (μ ε).real (I i) ≤ ν.real (I i) + C * ε) :
    limsup (fun ε => cubeConcentration I d (fun i => (μ ε).real (I i)) B) (𝓝[>] (0 : ℝ)) ≤
      cubeConcentration I d (fun i => ν.real (I i)) (B / 2) := by
  have herr : Tendsto (fun ε => C * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul C
  refine limsup_restart_cubeConcentration_le (M := M) (N := ν.real univ) herr
    (fun _ => measureReal_nonneg) (fun s hs =>
      sum_measureReal_le_measureReal_univ (fun i _ => hI i) hs) ?_
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hpos
  exact ⟨mul_nonneg hC (le_of_lt hpos), fun _ => measureReal_nonneg,
    fun s hs => (sum_measureReal_le_measureReal_univ (fun i _ => hI i) hs).trans hε.1, hε.2⟩

end PeriodicEuler
end
end
