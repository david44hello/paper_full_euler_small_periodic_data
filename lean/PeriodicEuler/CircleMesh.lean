-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Partition
public import PeriodicEuler.Sampling

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace Sampling

set_option autoImplicit false

/-! Sampled data before Lemma 2.6. Use the cuts of the finite partition
as sampling points. Each half-open cell has room for an interior node
after removing which the mass plus length is at most half the tolerance.
Thus two adjacent cells pay for the open gap between their nodes. -/

/-- One lifted period. The cuts avoid the prescribed null set and all
atoms of W. The last lift repeats the first node one period later. -/
structure CircleMesh (W : Measure Circle) (bad : Set Circle) (η : ℝ) where
  grid : ShockMesh.Mesh W bad η
  lift : ℕ → ℝ
  inside : ∀ i ∈ grid.I, lift i ∈ Ioo (grid.cut i) (grid.cut (i+1))
  period : lift grid.n = lift 0 + 1
  bound : ∀ i ∈ grid.I, W.real (grid.cell i \ {(lift i : Circle)}) +
    (grid.cut (i+1) - grid.cut i) ≤ η / 2

namespace CircleMesh

variable {W : Measure Circle} {bad : Set Circle} {η ε : ℝ} {i : ℕ}

private theorem positive_count (g : ShockMesh.Mesh W bad η) : 0 < g.n := by
  have h := g.period
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn] at h
  linarith

/-- If the candidate is the left cut, its mass is zero. In that case
we may use any interior point. All positive candidate atoms stay put. -/
private theorem interior_node [IsFiniteMeasure W] (g : ShockMesh.Mesh W bad η)
    (hi : i ∈ g.I) :
    ∃ x ∈ Ioo (g.cut i) (g.cut (i+1)),
      W.real (g.cell i \ {(x : Circle)}) + (g.cut (i+1) - g.cut i) ≤ η / 2 := by
  obtain ⟨x, ⟨hl, hr⟩, he⟩ := g.point_mem hi
  change (x : Circle) = g.point i at he
  rcases hl.eq_or_lt with h | h
  · obtain ⟨y, hy, hy'⟩ := exists_between (g.ordered i (g.mem_I.mp hi))
    refine ⟨y, ⟨hy, hy'⟩, ?_⟩
    have hz : W.real {g.point i} = 0 := by
      rw [← he, ← h, measureReal_def, g.diffuse i (g.mem_I.mp hi).le, ENNReal.toReal_zero]
    have hc : W.real (g.cell i) + (g.cut (i+1) - g.cut i) ≤ η / 2 + W.real {g.point i} :=
      (g.candidate i (g.mem_I.mp hi)).2
    rw [hz, add_zero] at hc
    exact (add_le_add (measureReal_mono sdiff_subset) le_rfl).trans hc
  · exact ⟨x, ⟨h, hr⟩, by rw [he]; exact g.other hi⟩

/-- No restriction on the size of the atoms, or on the total mass. -/
theorem nonempty (W : Measure Circle) [IsFiniteMeasure W] (hbad : volume bad = 0)
    (hη : 0 < η) : Nonempty (CircleMesh W bad η) := by
  obtain ⟨g⟩ := ShockMesh.exists_mesh W hbad hη
  choose! x hx hb using fun i hi => interior_node g (i := i) hi
  let u (i : ℕ) := if i = g.n then x 0 + 1 else x i
  have hu (i) (hi : i ∈ g.I) : u i = x i := ite_eq_right (g.mem_I.mp hi).ne
  refine ⟨⟨g, u, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [hu i hi]
    exact hx i hi
  · simp [u, (positive_count g).ne]
  · intro i hi
    rw [hu i hi]
    exact hb i hi

variable (m : CircleMesh W bad η)

def node (i : ℕ) : Circle := m.lift i

theorem node_mem (hi : i ∈ m.grid.I) : m.node i ∈ m.grid.cell i :=
  ⟨m.lift i, mem_Ico_of_Ioo (m.inside i hi), rfl⟩

theorem node_inj : InjOn m.node (m.grid.I : Set ℕ) := by
  intro i hi j hj he
  by_contra h
  exact disjoint_left.mp (m.grid.disjoint hi hj h) (m.node_mem hi) (he.symm ▸ m.node_mem hj)

/-- Assign the sampling point at a cut to the cell on its right. -/
def mesh : Mesh Circle := by
  classical
  exact {
    nodes := m.grid.I.image m.node
    side := fun z b =>
      let k := Function.invFunOn m.node (m.grid.I : Set ℕ) z
      (fun t : ℝ => (t : Circle)) ''
        (if b then Ioo (m.lift k) (m.grid.cut (k+1)) else Ico (m.grid.cut k) (m.lift k)) }

theorem mem_nodes {z : Circle} : z ∈ m.mesh.nodes ↔ ∃ i ∈ m.grid.I, m.node i = z := by
  classical
  exact Finset.mem_image

theorem card : m.mesh.nodes.card = m.grid.n := by
  classical
  exact (Finset.card_image_of_injOn m.node_inj).trans (Finset.card_range _)

theorem left (hi : i ∈ m.grid.I) : m.mesh.side (m.node i) false =
    (fun t : ℝ => (t : Circle)) '' Ico (m.grid.cut i) (m.lift i) := by
  simp only [mesh, m.node_inj.leftInvOn_invFunOn hi, Bool.false_eq_true, ite_false]

theorem right (hi : i ∈ m.grid.I) : m.mesh.side (m.node i) true =
    (fun t : ℝ => (t : Circle)) '' Ioo (m.lift i) (m.grid.cut (i+1)) := by
  simp only [mesh, m.node_inj.leftInvOn_invFunOn hi, ite_true]

theorem cell (hi : i ∈ m.grid.I) : m.mesh.cell (m.node i) = m.grid.cell i := by
  obtain ⟨hl, hr⟩ := m.inside i hi
  rw [Mesh.cell, m.left hi, m.right hi, ← union_insert]
  unfold node
  rw [← image_insert_eq, insert_left_Ioo hr, ← image_union, Ico_union_Ico_eq_Ico hl.le hr.le]
  rfl

theorem partition : m.mesh.Partition where
  measurable z hz := by
    obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hz
    rw [m.cell hi]
    exact m.grid.measurable hi
  disjoint := by
    intro z hz w hw hne
    obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hz
    obtain ⟨j, hj, rfl⟩ := m.mem_nodes.mp hw
    change Disjoint (m.mesh.cell (m.node i)) (m.mesh.cell (m.node j))
    rw [m.cell hi, m.cell hj]
    exact m.grid.disjoint hi hj (fun h => hne (congrArg m.node h))
  cover := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp (m.grid.cover.symm ▸ mem_univ z :
      z ∈ ⋃ k ∈ m.grid.I, m.grid.cell k)
    exact mem_iUnion₂.mpr ⟨m.node i, m.mem_nodes.mpr ⟨i, hi, rfl⟩, (m.cell hi).symm ▸ hz⟩

private theorem lift_inj (hi : i ∈ m.grid.I) :
    InjOn (fun t : ℝ => (t : Circle)) (m.grid.lift i) :=
  (AddCircle.injOn_coe_Ico (1 : ℝ) (m.grid.cut 0)).mono (m.grid.lift_subset hi)

private theorem left_subset (hi : i ∈ m.grid.I) :
    Ico (m.grid.cut i) (m.lift i) ⊆ m.grid.lift i :=
  Ico_subset_Ico le_rfl (m.inside i hi).2.le

private theorem right_subset (hi : i ∈ m.grid.I) :
    Ioo (m.lift i) (m.grid.cut (i+1)) ⊆ m.grid.lift i :=
  Ioo_subset_Ico_self.trans (Ico_subset_Ico (m.inside i hi).1.le le_rfl)

private theorem side_properties (hi : i ∈ m.grid.I) (b : Bool) :
    MeasurableSet (m.mesh.side (m.node i) b) ∧
    m.node i ∉ m.mesh.side (m.node i) b ∧
    IsPreconnected (insert (m.node i) (m.mesh.side (m.node i) b)) := by
  have aux {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ m.grid.lift i)
      (hn : m.lift i ∉ s) (hc : IsPreconnected (insert (m.lift i) s)) :
      let S := (fun t : ℝ => (t : Circle)) '' s
      MeasurableSet S ∧ m.node i ∉ S ∧ IsPreconnected (insert (m.node i) S) := by
    have hq : Continuous (fun t : ℝ => (t : Circle)) := AddCircle.continuous_mk' _
    refine ⟨hs.image_of_continuousOn_injOn hq.continuousOn ((m.lift_inj hi).mono hsub), ?_, ?_⟩
    · rintro ⟨x, hx, he⟩
      exact hn ((m.lift_inj hi (hsub hx) (mem_Ico_of_Ioo (m.inside i hi)) he) ▸ hx)
    · simpa only [image_insert_eq, node] using hc.image _ hq.continuousOn
  cases b
  · rw [m.left hi]
    exact aux measurableSet_Ico (m.left_subset hi) (by simp)
      (by rw [insert_right_Ico (m.inside i hi).1.le]; exact isPreconnected_Icc)
  · rw [m.right hi]
    exact aux measurableSet_Ioo (m.right_subset hi) (by simp)
      (by rw [insert_left_Ioo (m.inside i hi).2]; exact isPreconnected_Ico)

/-- The side hypothesis of `Mesh.Sample.of_traces`. -/
theorem sides (z : Circle) (hz : z ∈ m.mesh.nodes) (b : Bool) :
    MeasurableSet (m.mesh.side z b) ∧ z ∉ m.mesh.side z b := by
  obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hz
  obtain ⟨hs, hn, _⟩ := m.side_properties hi b
  exact ⟨hs, hn⟩

theorem width (hi : i ∈ m.grid.I) :
    (m.grid.arc i hi).length ≤ η / 2 := by
  rw [m.grid.length_eq hi]
  exact (le_add_of_nonneg_left measureReal_nonneg).trans (m.bound i hi)

theorem residual (hi : i ∈ m.grid.I) :
    W.real (m.grid.cell i \ {m.node i}) < η / 2 :=
  (lt_add_of_pos_right _ (m.grid.length_pos hi)).trans_le (m.bound i hi)

theorem side_bound [IsFiniteMeasure W] (hi : i ∈ m.grid.I) (b : Bool) :
    W.real (m.mesh.side (m.node i) b) + (m.grid.cut (i+1) - m.grid.cut i) ≤ η / 2 := by
  refine (add_le_add (measureReal_mono ?_) le_rfl).trans (m.bound i hi)
  rw [← m.cell hi]
  intro x hx
  refine ⟨m.mesh.side_subset _ b (mem_insert_of_mem _ hx), ?_⟩
  rintro (rfl : x = m.node i)
  exact (m.side_properties hi b).2.1 hx

/-- A single side needs only half the requested precision. -/
theorem fine [IsFiniteMeasure W] : m.mesh.Fine W (η / 2) where
  toPartition := m.partition
  split z hz := by
    obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hz
    rw [m.left hi, m.right hi]
    exact Disjoint.image (disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1.le)
      (m.lift_inj hi) (m.left_subset hi) (m.right_subset hi)
  connected z hz b := by
    obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hz
    exact (m.side_properties hi b).2.2
  small z hz b := by
    obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hz
    exact (le_add_of_nonneg_right (m.grid.length_pos hi).le).trans (m.side_bound hi b)

theorem fine_of_le [IsFiniteMeasure W] (h : η / 2 ≤ ε) : m.mesh.Fine W ε :=
  { m.fine with small := fun z hz b => (m.fine.small z hz b).trans h }

/-- Every atom of size at least half the tolerance is a node. -/
theorem mem_nodes_of_large [IsFiniteMeasure W] {z : Circle} (h : η / 2 ≤ W.real {z}) :
    z ∈ m.mesh.nodes := by
  obtain ⟨w, hw, hz⟩ := m.partition.exists_cell z
  obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hw
  rw [m.cell hi] at hz
  by_contra hn
  have hne : z ≠ m.node i := fun he => hn (he.symm ▸ hw)
  exact (m.residual hi).not_ge (h.trans (measureReal_mono (singleton_subset_iff.mpr ⟨hz, hne⟩)))

theorem count : (m.mesh.nodes.card : ℝ) * η ≤ η + 4 * (W.real univ + 1) :=
  m.card.symm ▸ m.grid.cost

private theorem shift (a b : ℝ) :
    (fun t : ℝ => (t : Circle)) '' Ico (a+1) (b+1) =
    (fun t : ℝ => (t : Circle)) '' Ico a b := by
  ext z
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    refine ⟨x-1, ⟨by linarith, by linarith⟩, ?_⟩
    simpa only [sub_add_cancel] using (AddCircle.coe_add_period 1 (x-1)).symm
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨x+1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 x⟩

theorem node_period : m.node m.grid.n = m.node 0 := by
  rw [node, m.period, AddCircle.coe_add_period]
  rfl

/-- Include the translated first node when taking the successor of the last. -/
private theorem left_end [IsFiniteMeasure W] (hi : i ≤ m.grid.n) :
    m.grid.cut i < m.lift i ∧
    m.mesh.side (m.node i) false = (fun t : ℝ => (t : Circle)) '' Ico (m.grid.cut i) (m.lift i) ∧
    W.real (m.mesh.side (m.node i) false) + (m.lift i - m.grid.cut i) ≤ η / 2 := by
  have aux (k : ℕ) (hk : k ∈ m.grid.I) :
      W.real (m.mesh.side (m.node k) false) + (m.lift k - m.grid.cut k) ≤ η / 2 :=
    (add_le_add le_rfl (sub_le_sub (m.inside k hk).2.le le_rfl)).trans
      (m.side_bound hk false)
  rcases hi.lt_or_eq with h | rfl
  · have hi' := m.grid.mem_I.mpr h
    exact ⟨(m.inside i hi').1, m.left hi', aux i hi'⟩
  · have h₀ := m.grid.mem_I.mpr (positive_count m.grid)
    rw [m.node_period, m.grid.period, m.period, shift, add_sub_add_right_eq_sub]
    exact ⟨add_lt_add_of_lt_of_le (m.inside 0 h₀).1 le_rfl, m.left h₀, aux 0 h₀⟩

/-- The sampling point is strictly between successive nodes. It avoids
the prescribed exceptional set and has zero mass, including at the seam. -/
theorem sample_point [IsFiniteMeasure W] (hi : i ∈ m.grid.I) :
    m.grid.cut (i+1) ∈ Ioo (m.lift i) (m.lift (i+1)) ∧
    (m.grid.cut (i+1) : Circle) ∉ bad ∧ W {(m.grid.cut (i+1) : Circle)} = 0 := by
  have h : i+1 ≤ m.grid.n := m.grid.mem_I.mp hi
  exact ⟨⟨(m.inside i hi).2, (m.left_end h).1⟩, m.grid.good _ h, m.grid.diffuse _ h⟩

theorem gap_eq [IsFiniteMeasure W] (hi : i ∈ m.grid.I) :
    (fun t : ℝ => (t : Circle)) '' Ioo (m.lift i) (m.lift (i+1)) =
      m.mesh.side (m.node i) true ∪ m.mesh.side (m.node (i+1)) false := by
  obtain ⟨hl, he, _⟩ := m.left_end (i := i+1) (m.grid.mem_I.mp hi)
  rw [m.right hi, he, ← image_union, Ioo_union_Ico_eq_Ioo (m.inside i hi).2 hl.le]

/-- Both bounds for the open intervals in the sampled-data construction,
with a common budget for width and mass. Neither endpoint atom is charged. -/
theorem gap_bound [IsFiniteMeasure W] (hi : i ∈ m.grid.I) :
    W.real ((fun t : ℝ => (t : Circle)) '' Ioo (m.lift i) (m.lift (i+1))) +
      (m.lift (i+1) - m.lift i) ≤ η := by
  rw [m.gap_eq hi]
  refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
  have hl := (m.left_end (i := i+1) (m.grid.mem_I.mp hi)).2.2
  linarith only [hl, m.side_bound hi true, (m.inside i hi).1]

/-- The paper's point count when the tolerance is at most one. -/
theorem card_le {M : ℝ} (hη : η ≤ 1) (hM : W.real univ ≤ M) :
    (m.mesh.nodes.card : ℝ) ≤ (5 + 4 * M) / η := by
  rw [le_div_iff₀ m.grid.positive, m.card]
  simpa only [ShockMesh.Mesh.I, Finset.card_range] using m.grid.count hη hM

end CircleMesh

/-- A finite sampling mesh with independently prescribed mass and width
tolerances. Each cell is a single arc and every large atom is a node. -/
theorem exists_fine_mesh_with_width (W : Measure Circle) [IsFiniteMeasure W]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ p : Mesh Circle, p.Fine W ε ∧
      (∀ z ∈ p.nodes, ∀ b, MeasurableSet (p.side z b) ∧ z ∉ p.side z b) ∧
      (∀ z ∈ p.nodes, ∃ j : Arc, j.carrier = p.cell z ∧ j.length < δ) ∧
      (∀ z : Circle, ε ≤ W.real {z} → z ∈ p.nodes) ∧
      (p.nodes.card : ℝ) * min ε δ ≤ min ε δ + 4 * (W.real univ + 1) := by
  have ht := lt_min hε hδ
  obtain ⟨m⟩ := CircleMesh.nonempty W (bad := ∅) measure_empty ht
  have he := (half_lt_self ht).le.trans (min_le_left ε δ)
  refine ⟨m.mesh, m.fine_of_le he, m.sides, ?_, fun _ hz => m.mem_nodes_of_large (he.trans hz),
    m.count⟩
  intro z hz
  obtain ⟨i, hi, rfl⟩ := m.mem_nodes.mp hz
  exact ⟨m.grid.arc i hi, (m.cell hi).symm,
    (m.width hi).trans_lt ((half_lt_self ht).trans_le (min_le_right _ _))⟩

/-- The geometric inputs to sampling for an arbitrary finite control measure. -/
theorem exists_fine_mesh (W : Measure Circle) [IsFiniteMeasure W] {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Mesh Circle, p.Fine W ε ∧
      ∀ z ∈ p.nodes, ∀ b, MeasurableSet (p.side z b) ∧ z ∉ p.side z b := by
  obtain ⟨p, hf, hs, _⟩ := exists_fine_mesh_with_width W hε hε
  exact ⟨p, hf, hs⟩

end Sampling
end PeriodicEuler
end
end
