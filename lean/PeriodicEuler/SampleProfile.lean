-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CircleMesh
public import PeriodicEuler.Drift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PeriodicEuler
namespace Sampling.CircleMesh

set_option autoImplicit false

/-! Sampled data before Lemma 2.6. Each node belongs to the interval on
its right. A period starting at a node describes the values, while a
period starting at a cut counts the jumps, one per grid cell. -/

variable {W : Measure Circle} {bad : Set Circle} {η K x : ℝ} {i : ℕ}
variable (m : CircleMesh W bad η)

private theorem cut_between (hi : i ∈ m.grid.I) :
    m.grid.cut (i+1) ∈ Ioo (m.lift i) (m.lift (i+1)) := by
  refine ⟨(m.inside i hi).2, ?_⟩
  have h : i + 1 ≤ m.grid.n := m.grid.mem_I.mp hi
  rcases h.lt_or_eq with h' | h'
  · exact (m.inside _ (m.grid.mem_I.mpr h')).1
  · rw [h', m.grid.period, m.period]
    exact add_lt_add_left (m.inside 0 (m.grid.mem_I.mpr (by omega))).1 _

theorem lift_strictMonoOn : StrictMonoOn m.lift (Iic m.grid.n) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro i hi
  obtain ⟨hl, hr⟩ := m.cut_between (m.grid.mem_I.mpr hi)
  exact hl.trans hr

private theorem gap_subset (hi : i ∈ m.grid.I) :
    Ico (m.lift i) (m.lift (i+1)) ⊆ Ico (m.lift 0) (m.lift 0 + 1) := by
  have h := m.grid.mem_I.mp hi
  have hm := m.lift_strictMonoOn.monotoneOn
  rw [← m.period]
  exact Ico_subset_Ico (hm (Nat.zero_le _) h.le (Nat.zero_le _)) (hm h (mem_Iic.mpr le_rfl) h)

theorem gap_length_le_one (hi : i ∈ m.grid.I) : m.lift (i+1) - m.lift i ≤ 1 := by
  have h := m.grid.mem_I.mp hi
  have hm := m.lift_strictMonoOn.monotoneOn
  have hl : m.lift 0 ≤ m.lift i := hm (Nat.zero_le _) h.le (Nat.zero_le _)
  have hr : m.lift (i+1) ≤ m.lift m.grid.n := hm h (mem_Iic.mpr le_rfl) h
  linarith only [hl, hr, m.period]

/-- Take the last node at or to the left of the representative in the
half-open period starting at the first node. -/
def sampleProfile (u : Profile) : Profile := fun x =>
  AddCircle.liftIco 1 (m.lift 0) (fun y =>
    u (m.grid.cut (Nat.findGreatest (fun j => m.lift j ≤ y) m.grid.n + 1))) (x : Circle)

variable (u : Profile)

theorem sampleProfile_periodic : Function.Periodic (m.sampleProfile u) 1 := by
  intro x
  unfold sampleProfile
  rw [AddCircle.coe_add_period]

theorem sampleProfile_eq (hi : i ∈ m.grid.I) (hx : x ∈ Ico (m.lift i) (m.lift (i+1))) :
    m.sampleProfile u x = u (m.grid.cut (i+1)) := by
  have h := m.grid.mem_I.mp hi
  have hidx : Nat.findGreatest (fun j => m.lift j ≤ x) m.grid.n = i := by
    refine Nat.findGreatest_eq_iff.mpr ⟨h.le, fun _ => hx.1, ?_⟩
    intro j hj hj'
    exact (hx.2.trans_le (m.lift_strictMonoOn.monotoneOn h hj' hj)).not_ge
  rw [sampleProfile, AddCircle.liftIco_coe_apply (m.gap_subset hi hx), hidx]

private theorem shift_value {v : Profile} (hp : Function.Periodic v 1) (k : ℤ) (y : ℝ) :
    v (y + k) = v y := by
  simpa only [mul_one] using hp.int_mul k y

theorem sampleProfile_eq_add_int (hi : i ∈ m.grid.I) (k : ℤ)
    (hx : x ∈ Ico (m.lift i + k) (m.lift (i+1) + k)) :
    m.sampleProfile u x = u (m.grid.cut (i+1)) := by
  rw [← sub_add_cancel x (k : ℝ), shift_value (m.sampleProfile_periodic u)]
  exact m.sampleProfile_eq u hi ⟨le_sub_iff_add_le.mpr hx.1, sub_lt_iff_lt_add.mpr hx.2⟩

/-- The translates cover the entire line, with a unique convention at nodes. -/
theorem exists_gap (x : ℝ) :
    ∃ i ∈ m.grid.I, ∃ k : ℤ, x ∈ Ico (m.lift i + k) (m.lift (i+1) + k) := by
  let k := ⌊x - m.lift 0⌋
  let y := x - k
  have hl : m.lift 0 ≤ y := by
    dsimp [y, k]
    linarith only [Int.floor_le (x - m.lift 0)]
  have hr : y < m.lift m.grid.n := by
    rw [m.period]
    dsimp [y, k]
    linarith only [Int.lt_floor_add_one (x - m.lift 0)]
  let i := Nat.findGreatest (fun j => m.lift j ≤ y) m.grid.n
  have hi : m.lift i ≤ y := Nat.findGreatest_spec (P := fun j => m.lift j ≤ y)
    (Nat.zero_le m.grid.n) hl
  have hn : i < m.grid.n := (Nat.findGreatest_le (P := fun j => m.lift j ≤ y) _).lt_of_ne
    (fun he => hr.not_ge (he ▸ hi))
  have hs : y < m.lift (i+1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := fun j => m.lift j ≤ y) (Nat.lt_succ_self i) hn)
  exact ⟨i, m.grid.mem_I.mpr hn, k, le_sub_iff_add_le.mp hi, sub_lt_iff_lt_add.mp hs⟩

theorem sampleProfile_rightContinuous (x : ℝ) :
    ContinuousWithinAt (m.sampleProfile u) (Ici x) x := by
  obtain ⟨i, hi, k, hx⟩ := m.exists_gap x
  rw [ContinuousWithinAt, m.sampleProfile_eq_add_int u hi k hx]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ico_mem_nhdsGE_of_mem hx] with y hy
  exact (m.sampleProfile_eq_add_int u hi k hy).symm

/-- To the left of the first node use the last interval of the preceding
period. This also covers a mesh with just one node. -/
private theorem sampleProfile_before (hi : i ∈ m.grid.I)
    (hx : x ∈ Ico (m.grid.cut i) (m.lift i)) :
    m.sampleProfile u x = u (m.grid.cut (if i = 0 then m.grid.n else i)) := by
  cases i with
  | zero =>
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (m.grid.mem_I.mp hi).ne'
    change m.grid.n = j + 1 at hj
    have hj' : j ∈ m.grid.I := m.grid.mem_I.mpr (by omega)
    have h := m.cut_between hj'
    rw [← hj, m.grid.period, m.period] at h
    rw [ite_eq_left rfl, ← m.sampleProfile_periodic u x, hj]
    apply m.sampleProfile_eq u hj'
    rw [← hj, m.period]
    exact ⟨h.1.le.trans (add_le_add_left hx.1 _), add_lt_add_left hx.2 _⟩
  | succ j =>
    have hj := m.grid.mem_I.mpr (Nat.lt_of_succ_lt (m.grid.mem_I.mp hi))
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    exact m.sampleProfile_eq u hj ⟨(m.cut_between hj).1.le.trans hx.1, hx.2⟩

private theorem variation_cell (hi : i ∈ m.grid.I) :
    eVariationOn (m.sampleProfile u) (Icc (m.grid.cut i) (m.grid.cut (i+1))) =
      edist (m.sampleProfile u (m.grid.cut i)) (m.sampleProfile u (m.grid.cut (i+1))) := by
  have h := m.grid.ordered i (m.grid.mem_I.mp hi)
  let f (t : ℝ) := if t < m.lift i then m.grid.cut i else m.grid.cut (i+1)
  have hf : Monotone f := by
    intro a b hab
    unfold f
    split_ifs <;> first | exact le_rfl | exact h.le | order
  have hm : MapsTo f (Icc (m.grid.cut i) (m.grid.cut (i+1))) {m.grid.cut i, m.grid.cut (i+1)} := by
    intro t _
    unfold f
    split <;> simp
  have he : EqOn (m.sampleProfile u) (m.sampleProfile u ∘ f)
      (Icc (m.grid.cut i) (m.grid.cut (i+1))) := by
    intro t ht
    simp only [Function.comp_apply, f]
    split
    · rename_i ht'
      rw [m.sampleProfile_before u hi ⟨ht.1, ht'⟩,
        m.sampleProfile_before u hi ⟨le_rfl, (m.inside i hi).1⟩]
    · rename_i ht'
      rw [m.sampleProfile_eq u hi ⟨le_of_not_gt ht', ht.2.trans_lt (m.cut_between hi).2⟩,
        m.sampleProfile_eq u hi (mem_Ico_of_Ioo (m.cut_between hi))]
  refine le_antisymm ?_ (eVariationOn.edist_le _ (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le))
  rw [eVariationOn.congr he, ← eVariationOn.pair]
  exact eVariationOn.comp_le_of_monotoneOn _ f (hf.monotoneOn _) hm

private theorem variation_grid (v : Profile) (hp : Function.Periodic v 1) :
    eVariationOn v (Icc 0 1) = ∑ i ∈ m.grid.I,
      eVariationOn v (Icc (m.grid.cut i) (m.grid.cut (i+1))) := by
  have hc : StrictMonoOn m.grid.cut (Iic m.grid.n) := strictMonoOn_Iic_of_lt_succ m.grid.ordered
  rw [← Localize.variation_one hp (m.grid.cut 0), ← m.grid.period, ShockMesh.Mesh.I,
    Finset.range_eq_Ico]
  exact (eVariationOn.sum_Ico' v (Nat.zero_le m.grid.n)
    (hc.monotoneOn.mono Icc_subset_Iic_self)).symm

/-- This includes the jump at the first node, irrespective of the
representative of that node on the line. -/
theorem sampleProfile_variation :
    eVariationOn (m.sampleProfile u) (Icc 0 1) = ∑ i ∈ m.grid.I,
      edist (m.sampleProfile u (m.grid.cut i)) (m.sampleProfile u (m.grid.cut (i+1))) := by
  rw [m.variation_grid _ (m.sampleProfile_periodic u)]
  exact Finset.sum_congr rfl fun i hi => m.variation_cell u hi

/-- No regularity of the input is needed for the finite step profile. -/
theorem sampleProfile_periodBV : PeriodBV (m.sampleProfile u) := by
  refine ⟨m.sampleProfile_periodic u, m.sampleProfile_rightContinuous u, ?_⟩
  rw [BoundedVariationOn, m.sampleProfile_variation]
  exact ENNReal.sum_ne_top.mpr fun _ _ => edist_ne_top _ _

variable {u}

theorem sampleProfile_cut (hp : Function.Periodic u 1) (hi : i ≤ m.grid.n) :
    m.sampleProfile u (m.grid.cut i) = u (m.grid.cut i) := by
  rcases i with _ | i
  · have hn : 0 < m.grid.n := by
      by_contra! h
      have e := m.grid.period
      rw [Nat.eq_zero_of_le_zero h] at e
      linarith
    have h := m.grid.mem_I.mpr hn
    rw [m.sampleProfile_before u h ⟨le_rfl, (m.inside 0 h).1⟩, ite_eq_left rfl, m.grid.period, hp]
  · have h := m.grid.mem_I.mpr (show i < m.grid.n from hi)
    exact m.sampleProfile_eq u h (mem_Ico_of_Ioo (m.cut_between h))

theorem sampleProfile_variation_le (hp : Function.Periodic u 1) :
    eVariationOn (m.sampleProfile u) (Icc 0 1) ≤ eVariationOn u (Icc 0 1) := by
  rw [m.sampleProfile_variation, m.variation_grid u hp]
  refine Finset.sum_le_sum fun i hi => ?_
  have hn := m.grid.mem_I.mp hi
  have h := (m.grid.ordered i hn).le
  rw [m.sampleProfile_cut hp hn.le, m.sampleProfile_cut hp (i := i+1) hn]
  exact eVariationOn.edist_le _ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)

theorem sampleProfile_small {base : State} {δ : ℝ} (h : Small base u δ) :
    Small base (m.sampleProfile u) δ := by
  refine ⟨m.sampleProfile_periodBV u, ?_, h.2.2.1, (m.sampleProfile_variation_le h.1.1).trans h.2.2.2⟩
  intro x
  obtain ⟨i, hi, k, hx⟩ := m.exists_gap x
  rw [m.sampleProfile_eq_add_int u hi k hx]
  exact h.2.1 _

/-- At the first node the actual left value comes from the last cut.
This formula works even for nonperiodic input data. -/
theorem sampleProfile_leftLim (u : Profile) (hi : i ∈ m.grid.I) (k : ℤ) :
    Function.leftLim (m.sampleProfile u) (m.lift i + k) =
      u (m.grid.cut (if i = 0 then m.grid.n else i)) := by
  apply leftLim_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (add_lt_add_left (m.inside i hi).1 (k : ℝ))] with y hy
  rw [← sub_add_cancel y (k : ℝ), shift_value (m.sampleProfile_periodic u)]
  exact (m.sampleProfile_before u hi
    ⟨le_sub_iff_add_le.mpr hy.1.le, sub_lt_iff_lt_add.mpr hy.2⟩).symm

theorem sampleProfile_node (u : Profile) (hi : i ∈ m.grid.I) (k : ℤ) :
    m.sampleProfile u (m.lift i + k) = u (m.grid.cut (i+1)) := by
  rw [shift_value (m.sampleProfile_periodic u)]
  have h := m.cut_between hi
  exact m.sampleProfile_eq u hi ⟨le_rfl, h.1.trans h.2⟩

theorem sampleProfile_rightLim (u : Profile) (hi : i ∈ m.grid.I) (k : ℤ) :
    Function.rightLim (m.sampleProfile u) (m.lift i + k) = u (m.grid.cut (i+1)) :=
  (m.sampleProfile_rightContinuous u _).rightLim_eq.trans (m.sampleProfile_node u hi k)

/-- Both traces at any representative of the node, including the one at
the far end of the lifted period. -/
theorem sampleProfile_traces (hp : Function.Periodic u 1)
    (hi : i ∈ m.grid.I) (hx : (x : Circle) = m.node i) :
    Function.leftLim (m.sampleProfile u) x = u (m.grid.cut i) ∧
    m.sampleProfile u x = u (m.grid.cut (i+1)) ∧
    Function.rightLim (m.sampleProfile u) x = u (m.grid.cut (i+1)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k • (1 : ℝ) = x - m.lift i := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, hx, node, sub_self]
  rw [zsmul_eq_mul, mul_one] at hk
  rw [show x = m.lift i + k by linarith only [hk]]
  refine ⟨?_, m.sampleProfile_node u hi k, m.sampleProfile_rightLim u hi k⟩
  rw [m.sampleProfile_leftLim u hi]
  split
  · subst i
    rw [m.grid.period, hp]
  · rfl

theorem sampleProfile_periodLift (hp : Function.Periodic u 1) (hi : i ∈ m.grid.I) :
    Function.leftLim (m.sampleProfile u) (periodLift (m.node i)) = u (m.grid.cut i) ∧
    m.sampleProfile u (periodLift (m.node i)) = u (m.grid.cut (i+1)) :=
  let h := m.sampleProfile_traces hp hi (x := periodLift (m.node i))
    (AddCircle.coe_equivIoc (a := 0))
  ⟨h.1, h.2.1⟩

/-- No other jumps occur. -/
theorem sampleProfile_continuousAt (u : Profile) (hx : (x : Circle) ∉ m.mesh.nodes) :
    ContinuousAt (m.sampleProfile u) x := by
  obtain ⟨i, hi, k, ht⟩ := m.exists_gap x
  have hl : m.lift i + k < x := by
    refine ht.1.lt_of_ne fun he => hx (m.mem_nodes.mpr ⟨i, hi, ?_⟩)
    have hk : ((k : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by simp⟩
    rw [← he, AddCircle.coe_add, hk, add_zero, node]
  rw [ContinuousAt, m.sampleProfile_eq_add_int u hi k ht]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhds hl ht.2] with y hy
  exact (m.sampleProfile_eq_add_int u hi k (mem_Ico_of_Ioo hy)).symm

private theorem variation_shift (hp : Function.Periodic u 1) (a b : ℝ) (k : ℤ) :
    eVariationOn u (Ioo (a + k) (b + k)) = eVariationOn u (Ioo a b) := by
  have h := eVariationOn.comp_eq_of_monotoneOn u (OrderIso.addRight (k : ℝ))
    ((OrderIso.addRight (k : ℝ)).monotone.monotoneOn (Ioo a b))
  rw [OrderIso.image_Ioo, show u ∘ OrderIso.addRight (k : ℝ) = u from funext (shift_value hp k)] at h
  exact h.symm

/-- It suffices to control variation on the open gaps of one lifted
period. Their endpoints, including every translate, form a null set. -/
theorem sampleProfile_cells_of_variation {δ : ℝ} (hp : Function.Periodic u 1) (hδ : 0 ≤ δ)
    (hv : ∀ i ∈ m.grid.I, eVariationOn u (Ioo (m.lift i) (m.lift (i+1))) ≤ ENNReal.ofReal δ) :
    Drift.Cells u (m.sampleProfile u) δ := by
  refine ⟨hδ, ?_⟩
  let pts (p : ℕ × ℤ) := m.lift p.1 + p.2
  filter_upwards [(countable_range pts).ae_notMem volume] with x hx
  obtain ⟨i, hi, k, ht⟩ := m.exists_gap x
  have h := m.cut_between hi
  refine ⟨m.lift i + k, m.lift (i+1) + k, m.grid.cut (i+1) + k,
    ⟨ht.1.lt_of_ne (fun he => hx ⟨(i,k), he⟩), ht.2⟩,
    ⟨add_lt_add_left h.1 _, add_lt_add_left h.2 _⟩, ?_, ?_⟩
  · rw [shift_value hp, m.sampleProfile_eq_add_int u hi k ht]
  · rw [variation_shift hp]
    exact hv i hi

/-- Open-gap state variation controlled by the circle measure gives the
sampling error used in the entropy drift estimate. Neither endpoint atom
contributes to the bound. -/
theorem sampleProfile_cells [IsFiniteMeasure W] (hp : Function.Periodic u 1) (hK : 0 ≤ K)
    (hv : ∀ i ∈ m.grid.I, eVariationOn u (Ioo (m.lift i) (m.lift (i+1))) ≤
      ENNReal.ofReal (K * W.real ((fun t : ℝ => (t : Circle)) '' Ioo (m.lift i) (m.lift (i+1))))) :
    Drift.Cells u (m.sampleProfile u) (K * η) := by
  refine m.sampleProfile_cells_of_variation hp (mul_nonneg hK m.grid.positive.le) fun i hi => ?_
  have h := m.cut_between hi
  exact (hv i hi).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sub_nonneg.mpr (h.1.trans h.2).le)).trans (m.gap_bound hi)) hK))

/-- Choose all sampling cuts at continuity points, still excluding the
prescribed null set. Exclude the projection of every bad lift at once. -/
theorem exists_continuous_mesh (W : Measure Circle) [IsFiniteMeasure W]
    (hu : PeriodBV u) (hbad : volume bad = 0) (hη : 0 < η) :
    ∃ m : CircleMesh W bad η, ∀ i ≤ m.grid.n, ContinuousAt u (m.grid.cut i) := by
  let B := (fun t : ℝ => (t : Circle)) '' {t | ¬ ContinuousAt u t}
  have each (k : ℤ) : ∀ᵐ z : Circle, ContinuousAt u (AddCircle.equivIoc 1 (k : ℝ) z) := by
    have h := (measurePreserving_subtypeVal measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc 1 (a := (k : ℝ)))
    exact h.quasiMeasurePreserving.ae (ae_restrict_of_ae (Limits.ae_continuous hu))
  have hB : volume B = 0 := by
    suffices ∀ᵐ z : Circle, z ∉ B by simpa [ae_iff] using this
    filter_upwards [ae_all_iff.mpr each] with z hz
    rintro ⟨t, ht, rfl⟩
    have hm : t ∈ Ioc ((⌈t⌉ - 1 : ℤ) : ℝ) (((⌈t⌉ - 1 : ℤ) : ℝ) + 1) := by
      push_cast
      exact ⟨sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one t), by simpa using Int.le_ceil t⟩
    have hc := hz (⌈t⌉ - 1)
    rw [AddCircle.equivIoc_coe_of_mem hm] at hc
    exact ht hc
  obtain ⟨p⟩ := nonempty W (measure_union_null hbad hB) hη
  let g : ShockMesh.Mesh W bad η :=
    { p.grid with good := fun i hi h => p.grid.good i hi (Or.inl h) }
  refine ⟨⟨g, p.lift, p.inside, p.period, p.bound⟩, ?_⟩
  intro i hi
  by_contra hn
  exact p.grid.good i hi (Or.inr ⟨p.grid.cut i, hn, rfl⟩)

end Sampling.CircleMesh
end PeriodicEuler
end
end
