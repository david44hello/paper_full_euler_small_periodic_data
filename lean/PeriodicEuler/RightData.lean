-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SpaceChange
public import PeriodicEuler.MassUnits

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace PeriodicEuler

private theorem right_partition_bound {f : ℝ → State} {s : Set ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) :
    eVariationOn f s ≤ ENNReal.ofReal δ ↔
      ∀ p : ℕ → ℝ, Monotone p → (∀ i, p i ∈ s) → ∀ n : ℕ,
        (∑ i ∈ Finset.range n, dist (f (p (i + 1))) (f (p i))) ≤ δ := by
  have hv : eVariationOn f s ≤ ENNReal.ofReal δ ↔
      ∀ p : ℕ → ℝ, Monotone p → (∀ i, p i ∈ s) → ∀ n : ℕ,
        (∑ i ∈ Finset.range n, edist (f (p (i + 1))) (f (p i))) ≤
          ENNReal.ofReal δ := by
    unfold eVariationOn
    simp only [iSup_le_iff, Subtype.forall, Prod.forall, and_imp, edist_comm]
    constructor <;> intro h <;> intros <;> apply h <;> assumption
  have hs (p : ℕ → ℝ) (n : ℕ) :
      (∑ i ∈ Finset.range n, edist (f (p (i + 1))) (f (p i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, dist (f (p (i + 1))) (f (p i))) := by
    simp only [edist_dist]
    exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)).symm
  rw [hv]
  simp only [hs, ENNReal.ofReal_le_ofReal_iff hδ]

private theorem right_short_interval {P δ : ℝ} {u : Profile} (hP : 0 < P)
    (hδ : 0 ≤ δ) (x : ℝ)
    (hv : eVariationOn u (Icc x (x + P)) ≤ ENNReal.ofReal δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, x < b ∧ ∀ y ∈ Ioo x b, dist (u b) (u y) < ε := by
  by_contra! bad
  have chains (n : ℕ) :
      ∃ p : ℕ → ℝ, Monotone p ∧ (∀ i, p i ∈ Ioc x (x + P)) ∧
        (n : ℝ) * ε ≤ ∑ i ∈ Finset.range n, dist (u (p (i + 1))) (u (p i)) := by
    induction n with
    | zero =>
        refine ⟨fun _ => x + P, monotone_const, fun _ =>
          ⟨lt_add_of_pos_right x hP, le_rfl⟩, ?_⟩
        simp
    | succ n ih =>
        obtain ⟨p, hm, hp, hs⟩ := ih
        obtain ⟨y, hy, hd⟩ := bad (p 0) (hp 0).1
        let q : ℕ → ℝ := fun i => Nat.casesOn (motive := fun _ => ℝ) i y p
        refine ⟨q, monotone_nat_of_le_succ ?_, ?_, ?_⟩
        · intro i
          cases i with
          | zero => exact hy.2.le
          | succ i => exact hm (Nat.le_succ i)
        · intro i
          cases i with
          | zero => exact ⟨hy.1, hy.2.le.trans (hp 0).2⟩
          | succ i => exact hp i
        · rw [Finset.sum_range_succ', Nat.cast_succ, add_mul, one_mul]
          exact add_le_add hs hd
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / ε)
  obtain ⟨p, hm, hp, hs⟩ := chains n
  have upper := (right_partition_bound hδ).mp hv p hm
    (fun i => ⟨(hp i).1.le, (hp i).2⟩) n
  exact (not_le_of_gt ((div_lt_iff₀ hε).mp hn)) (hs.trans upper)

private theorem right_data_tendsto {P δ : ℝ} {u : Profile} (hP : 0 < P)
    (per : Function.Periodic u P) (var : VarLeAt P u δ) (x : ℝ) :
    Tendsto u (𝓝[>] x) (𝓝 (Function.rightLim u x)) := by
  have hv : eVariationOn u (Icc x (x + P)) ≤ ENNReal.ofReal δ := by
    rw [SpaceChange.variation_period hP per x]
    exact var.2
  have hc : _root_.Cauchy (Filter.map u (𝓝[>] x)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨b, hb, hs⟩ :=
      right_short_interval hP var.1 x hv (ε / 2) (half_pos hε)
    refine ⟨u '' Ioo x b, ?_, ?_⟩
    · change u ⁻¹' (u '' Ioo x b) ∈ 𝓝[>] x
      exact mem_of_superset (Ioo_mem_nhdsGT hb) (subset_preimage_image u _)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      refine lt_of_le_of_lt (dist_triangle (u y) (u b) (u z)) ?_
      rw [dist_comm (u y) (u b)]
      linarith [hs y hy, hs z hz]
  apply tendsto_rightLim_of_tendsto
  exact cauchy_iff_exists_le_nhds.mp hc

private theorem right_data_window {x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝[>] x) :
    ∃ b : ℝ, x < b ∧ Ioo x b ⊆ s := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨x + ε, lt_add_of_pos_right x hε, ?_⟩
  intro y hy
  refine h ⟨?_, hy.1⟩
  rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
  linarith [hy.2]

private theorem right_data_continuous {u v : Profile}
    (hu : ∀ x, Tendsto u (𝓝[>] x) (𝓝 (v x))) (x : ℝ) :
    ContinuousWithinAt v (Ici x) x := by
  change Tendsto v (𝓝[≥] x) (𝓝 (v x))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs : {z | dist (u z) (v x) < ε / 2} ∈ 𝓝[>] x :=
    Metric.tendsto_nhds.mp (hu x) _ (half_pos hε)
  obtain ⟨b, hb, hsub⟩ := right_data_window hs
  have hbt : Iio b ∈ 𝓝[≥] x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)
  filter_upwards [self_mem_nhdsWithin, hbt] with y hxy hy
  have hle : dist (v y) (v x) ≤ ε / 2 := by
    refine le_of_tendsto ((hu y).dist tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (show y < b from hy)] with z hz
    exact le_of_lt (show dist (u z) (v x) < ε / 2 from
      hsub ⟨lt_of_le_of_lt hxy hz.1, hz.2⟩)
  exact hle.trans_lt (half_lt_self hε)

private theorem right_data_null {g : ℝ → ℝ}
    (hg : ∀ x, Tendsto g (𝓝[>] x) (𝓝 0)) :
    ∀ᵐ x : ℝ, g x ≤ 0 := by
  let E (a b : ℚ) : Set ℝ :=
    {x | (a : ℝ) < g x ∧ x < (b : ℝ) ∧
      ∀ y ∈ Ioo x (b : ℝ), g y < (a : ℝ)}
  have small (a b : ℚ) : (E a b).Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact False.elim (hy.1.not_ge (hx.2.2 y ⟨hlt, hy.2.1⟩).le)
    · exact heq
    · exact False.elim (hx.1.not_ge (hy.2.2 x ⟨hgt, hx.2.1⟩).le)
  have count : (⋃ a : ℚ, ⋃ b : ℚ, E a b).Countable :=
    Set.countable_iUnion fun a =>
      Set.countable_iUnion fun b => (small a b).countable
  apply ae_iff.mpr
  apply Set.Countable.measure_zero
  apply count.mono
  intro x hx
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show 0 < g x from lt_of_not_ge hx)
  have hs : g ⁻¹' Iio (a : ℝ) ∈ 𝓝[>] x := (hg x) (Iio_mem_nhds ha)
  obtain ⟨c, hc, hsub⟩ := right_data_window hs
  obtain ⟨b, hxb, hbc⟩ := exists_rat_btwn hc
  refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, hax, hxb, ?_⟩⟩
  intro y hy
  exact hsub ⟨hy.1, hy.2.trans hbc⟩

private theorem right_data_shift {u v : Profile}
    (hu : ∀ x, Tendsto u (𝓝[>] x) (𝓝 (v x))) (x : ℝ) :
    Tendsto (fun h : ℝ => u (x + h)) (𝓝[>] 0) (𝓝 (v x)) := by
  have ht : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝[>] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using
        (show Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝 (x + 0)) from
          tendsto_const_nhds.add hid)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact lt_add_of_pos_right x hh
  exact (hu x).comp ht

private theorem right_data_variation {P δ : ℝ} {u v : Profile}
    (hP : 0 < P) (per : Function.Periodic u P) (var : VarLeAt P u δ)
    (shift : ∀ x, Tendsto (fun h : ℝ => u (x + h)) (𝓝[>] 0) (𝓝 (v x))) :
    eVariationOn v (Icc 0 P) ≤ ENNReal.ofReal δ := by
  apply (right_partition_bound var.1).mpr
  intro p hm hp n
  have lim : Tendsto
      (fun h : ℝ => ∑ i ∈ Finset.range n,
        dist (u (p (i + 1) + h)) (u (p i + h)))
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.range n, dist (v (p (i + 1))) (v (p i)))) := by
    induction n with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact tendsto_const_nhds
    | succ n ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((shift (p (n + 1))).dist (shift (p n)))
  refine le_of_tendsto lim (Eventually.of_forall fun h => ?_)
  have hb : eVariationOn u (Icc h (h + P)) ≤ ENNReal.ofReal δ := by
    rw [SpaceChange.variation_period hP per h]
    exact var.2
  refine (right_partition_bound var.1).mp hb (fun i => p i + h)
    (fun i j hij => add_le_add_left (hm hij) _) ?_ n
  intro i
  constructor
  · linarith [(hp i).1]
  · linarith [(hp i).2]

/-- Taking the right trace changes a periodic BV profile only on a null
set and does not increase its size, even at the seam. -/
theorem right_data {P δ : ℝ} {base : State} {u : Profile} (hP : 0 < P)
    (per : Function.Periodic u P) (close : ∀ x, dist (u x) base ≤ δ)
    (var : VarLeAt P u δ) :
    SmallAt P base (Function.rightLim u) δ ∧ Function.rightLim u =ᵐ[volume] u := by
  let v : Profile := Function.rightLim u
  have hu : ∀ x, Tendsto u (𝓝[>] x) (𝓝 (v x)) :=
    right_data_tendsto hP per var
  have hc : ∀ x, ContinuousWithinAt v (Ici x) x :=
    right_data_continuous hu
  have shift : ∀ x, Tendsto (fun h : ℝ => u (x + h)) (𝓝[>] 0) (𝓝 (v x)) :=
    right_data_shift hu
  have hv := right_data_variation hP per var shift
  have hb : BoundedVariationOn v (Icc 0 P) := by
    have hf := lt_of_le_of_lt hv ENNReal.ofReal_lt_top
    exact hf.ne
  have hp : Function.Periodic v P := by
    intro x
    have eq : (fun h : ℝ => u (x + P + h)) = (fun h : ℝ => u (x + h)) := by
      funext h
      rw [add_right_comm x P h, per (x + h)]
    apply tendsto_nhds_unique (shift (x + P))
    rw [eq]
    exact shift x
  have hclose : ∀ x, dist (v x) base ≤ δ := by
    intro x
    exact le_of_tendsto ((shift x).dist tendsto_const_nhds)
      (Eventually.of_forall fun h => close (x + h))
  refine ⟨⟨⟨hp, hc, hb⟩, hclose, var.1, hv⟩, ?_⟩
  have hz (x : ℝ) :
      Tendsto (fun y => dist (v y) (u y)) (𝓝[>] x) (𝓝 0) := by
    simpa only [dist_self] using
      ((hc x).mono Ioi_subset_Ici_self).tendsto.dist (hu x)
  filter_upwards [right_data_null hz] with x hx
  exact dist_eq_zero.mp (le_antisymm hx dist_nonneg)

end PeriodicEuler
end
end
