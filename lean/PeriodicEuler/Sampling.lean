-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Restart
public import PeriodicEuler.Waves

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace Sampling

/-! Lemma 2.6(i). Work one family at a time. μ is the sampled signed measure,
ν the original one, W a bound for the original variations (in the paper,
the sum of the three original variations). A cell runs between two successive
points of continuity used to sample the data. Its node is the intervening mᵢ.

`Mesh.Sample.of_traces` derives the local signed estimates from the Riemann
solver and the BV input `SideLimit`. `Mesh.Sample.good_arc` gives (i), and
`Mesh.Sample.arc` allows endpoints at nodes in order to apply (ii) directly. -/

variable {α : Type*} [MeasurableSpace α] {μ ν : SignedMeasure α}
  {W : Measure α} [IsFiniteMeasure W] {C ε e : ℝ} {J : Set α}

/-- The two Jordan parts have the same error as the signed and variation bounds. -/
structure Comparison (μ ν : SignedMeasure α) (J : Set α) (e : ℝ) : Prop where
  signed : |μ J - ν J| ≤ e
  variation : μ.totalVariation.real J ≤ ν.totalVariation.real J + e
  positive : μ.toJordanDecomposition.posPart.real J ≤ ν.toJordanDecomposition.posPart.real J + e
  negative : μ.toJordanDecomposition.negPart.real J ≤ ν.toJordanDecomposition.negPart.real J + e

theorem comparison (hJ : MeasurableSet J) (hs : |μ J - ν J| ≤ e)
    (hv : μ.totalVariation.real J ≤ ν.totalVariation.real J + e) : Comparison μ ν J e := by
  have signed := hs
  have variation := hv
  rw [μ.apply_eq_posPart_real_sub_negPart_real hJ,
    ν.apply_eq_posPart_real_sub_negPart_real hJ, abs_le] at hs
  rw [SignedMeasure.totalVariation, SignedMeasure.totalVariation,
    measureReal_add_apply, measureReal_add_apply] at hv
  refine ⟨signed, variation, ?_, ?_⟩
  · linarith only [hs.2, hv]
  · linarith only [hs.1, hv]

/-- The exact change in the signed mass is controlled by the variation on
the two pieces counted differently. -/
theorem change_set (ν : SignedMeasure α) {U : Set α} (hU : MeasurableSet U)
    (hJ : MeasurableSet J) :
    |ν U - ν J| ≤ ν.totalVariation.real ((U \ J) ∪ (J \ U)) ∧
    ν.totalVariation.real U ≤ ν.totalVariation.real J +
      ν.totalVariation.real ((U \ J) ∪ (J \ U)) := by
  have h₁ : ν (U ∩ J) + ν (U \ J) = ν U := by
    simpa using ν.of_add_of_sdiff (hU.inter hJ) hU inter_subset_left
  have h₂ : ν (U ∩ J) + ν (J \ U) = ν J := by
    simpa [inter_comm U J] using ν.of_add_of_sdiff (hJ.inter hU) hJ inter_subset_left
  have hd : Disjoint (U \ J) (J \ U) := disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  constructor
  · rw [← h₁, ← h₂, add_sub_add_left_eq_sub, measureReal_union hd (hJ.diff hU)]
    exact (abs_sub _ _).trans (add_le_add (ν.norm_le_totalVariation _) (ν.norm_le_totalVariation _))
  · rw [← measureReal_inter_add_sdiff (μ := ν.totalVariation) (s := U) hJ]
    exact add_le_add (measureReal_mono inter_subset_right)
      (measureReal_mono subset_union_left)

section Solver

/-! A sufficient local input for the signed cell estimate. F is one component
of the Riemann solver. On a side without the distinguished jump, the exact
mass is obtained as a limit of sums of small Riemann problems. The next
lemmas also work for finite chains, with jumps of either sign. -/

variable {Ω : Set State} {F : State × State → ℝ} {L u v w q : ℝ} {x a b y : State}

structure Solver (Ω : Set State) (F : State × State → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  convex : Convex ℝ Ω
  diagonal : ∀ a ∈ Ω, F (a, a) = 0
  diff : ∀ p ∈ Ω ×ˢ Ω, DifferentiableAt ℝ F p
  lip : ∀ p ∈ Ω ×ˢ Ω, ∀ q ∈ Ω ×ˢ Ω, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ L * ‖p - q‖

/-- Adding a small jump next to a possibly large one. The mean value theorem
on the difference of two slices gives the product of the two sizes. -/
theorem Solver.join (h : Solver Ω F L) (ha : a ∈ Ω) (hb : b ∈ Ω) (hy : y ∈ Ω) :
    |F (a, y) - (F (a, b) + F (b, y))| ≤ L * dist a b * dist b y := by
  let g (t : State) := F (a, t) - F (b, t)
  let d (t : State) := fderiv ℝ F (a, t) - fderiv ℝ F (b, t)
  let i := ContinuousLinearMap.inr ℝ State State
  have slice (z : State) (hz : z ∈ Ω) (t : State) (ht : t ∈ Ω) :
      HasFDerivAt (fun s => F (z, s)) ((fderiv ℝ F (z, t)).comp i) t :=
    (h.diff (z, t) ⟨hz, ht⟩).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have hd (t : State) (ht : t ∈ Ω) :
      HasFDerivWithinAt g ((d t).comp i) Ω t :=
    ((slice a ha t ht).sub (slice b hb t ht)).hasFDerivWithinAt
  have bound (t : State) (ht : t ∈ Ω) : ‖(d t).comp i‖ ≤ L * dist a b := by
    refine ((d t).opNorm_comp_le i).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ State State)).trans ?_)
    simpa [d, Prod.norm_def, dist_eq_norm] using h.lip (a, t) ⟨ha, ht⟩ (b, t) ⟨hb, ht⟩
  have hm := h.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd bound hb hy
  rw [Real.norm_eq_abs, ← dist_eq_norm, dist_comm y b] at hm
  unfold g at hm
  rw [h.diagonal _ hb, sub_zero, sub_sub, add_comm (F (b, y))] at hm
  exact hm

/-- A finite sequence of states in the chart. The last two arguments record
its total variation in state space and the signed sum of the Riemann strengths. -/
inductive Chain (Ω : Set State) (F : State × State → ℝ) (x : State) :
    State → ℝ → ℝ → Prop where
  | nil (hx : x ∈ Ω) : Chain Ω F x x 0 0
  | snoc {a b : State} {v q : ℝ} (prev : Chain Ω F x a v q) (hb : b ∈ Ω) :
      Chain Ω F x b (v + dist a b) (q + F (a, b))

theorem Chain.estimate (h : Chain Ω F x y v q) (f : Solver Ω F L) :
    x ∈ Ω ∧ y ∈ Ω ∧ dist x y ≤ v ∧ |F (x, y) - q| ≤ L * v ^ 2 := by
  induction h with
  | nil hx => simp [hx, f.diagonal x hx]
  | @snoc a b v q _ hb ih =>
    obtain ⟨hx, ha, hv, hq⟩ := ih
    refine ⟨hx, hb, (dist_triangle x a b).trans (add_le_add hv le_rfl), ?_⟩
    apply (abs_sub_le _ (F (x, a) + F (a, b)) _).trans
    rw [add_sub_add_right_eq_sub]
    have hL := f.nonneg
    have hv' := dist_nonneg.trans hv
    have step := (f.join hx ha hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv hL) dist_nonneg)
    linarith only [step, hq, mul_nonneg (mul_nonneg hL hv') (dist_nonneg (x := a) (y := b)),
      mul_nonneg hL (sq_nonneg (dist a b))]

/-- BV input on just one side. The bound v controls state variation, and q
is the exact wave mass there. No quantitative rate of convergence is needed. -/
def SideLimit (Ω : Set State) (F : State × State → ℝ) (x y : State) (v q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ u r : ℝ, Chain Ω F x y u r ∧ u ≤ v ∧ |r - q| ≤ δ

theorem Chain.limit (h : Chain Ω F x y u q) (hu : u ≤ v) : SideLimit Ω F x y v q :=
  fun _ hδ => ⟨u, q, h, hu, by simpa using hδ.le⟩

theorem SideLimit.estimate (h : SideLimit Ω F x y v q) (f : Solver Ω F L) :
    x ∈ Ω ∧ y ∈ Ω ∧ dist x y ≤ v ∧ |F (x, y) - q| ≤ L * v ^ 2 := by
  obtain ⟨_, _, c, hu, _⟩ := h 1 one_pos
  obtain ⟨hx, hy, hd, _⟩ := c.estimate f
  refine ⟨hx, hy, hd.trans hu, le_of_forall_pos_le_add ?_⟩
  intro δ hδ
  obtain ⟨u, r, c, hu, hr⟩ := h δ hδ
  obtain ⟨_, _, hd, he⟩ := c.estimate f
  exact (abs_sub_le _ r _).trans (add_le_add (he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (dist_nonneg.trans hd) hu 2) f.nonneg)) hr)

/-- Only the two flanks must be small. The middle jump b - a can have
the full size of the data, and no square of its size enters the error. -/
theorem Solver.cell_error (f : Solver Ω F L) {l r : ℝ}
    (left : SideLimit Ω F x a u l) (right : SideLimit Ω F b y w r)
    (middle : dist a b ≤ v) :
    |F (x, y) - (l + F (a, b) + r)| ≤ L * (u + w) * (u + v + w) := by
  obtain ⟨hx, ha, hu, h₁⟩ := left.estimate f
  obtain ⟨hb, hy, hw, h₂⟩ := right.estimate f
  have hu' := dist_nonneg.trans hu
  have hw' := dist_nonneg.trans hw
  have hv := dist_nonneg.trans middle
  have hL := f.nonneg
  have h₃ := (f.join hx ha hb).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hu hL) middle dist_nonneg (mul_nonneg hL hu'))
  have hd := (dist_triangle x a b).trans (add_le_add hu middle)
  have h₄ := (f.join hx hb hy).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hd hL) hw dist_nonneg (mul_nonneg hL (add_nonneg hu' hv)))
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁, h₂, h₃, h₄, mul_nonneg (mul_nonneg hL hu') hw']

end Solver

/-- The two sides are indexed by false (left) and true (right). A sampling
point may be assigned to either adjacent cell to make a disjoint partition. -/
structure Mesh (α : Type*) where
  nodes : Finset α
  side : α → Bool → Set α

namespace Mesh
variable {p : Mesh α}

def cell (p : Mesh α) (m : α) : Set α :=
  insert m (p.side m false ∪ p.side m true)

omit [MeasurableSpace α] in
theorem side_subset (p : Mesh α) (m : α) (b : Bool) :
    insert m (p.side m b) ⊆ p.cell m := by
  cases b
  · exact insert_subset_insert subset_union_left
  · exact insert_subset_insert subset_union_right

/-- Select whole cells by their nodes. -/
def selected (p : Mesh α) (J : Set α) : Set α :=
  ⋃ m ∈ (↑p.nodes ∩ J : Set α), p.cell m

structure Partition (p : Mesh α) : Prop where
  measurable : ∀ m ∈ p.nodes, MeasurableSet (p.cell m)
  disjoint : (p.nodes : Set α).PairwiseDisjoint p.cell
  cover : ⋃ m ∈ p.nodes, p.cell m = univ

theorem Partition.selected_univ (h : p.Partition) : p.selected univ = univ := by
  simpa [selected] using h.cover

theorem Partition.measurable_selected (h : p.Partition) (J : Set α) :
    MeasurableSet (p.selected J) :=
  MeasurableSet.biUnion (p.nodes.countable_toSet.mono inter_subset_left)
    fun m hm => h.measurable m hm.1

/-- Conservation on the selected cells, up to the sum of the local signed
defects. Each sampled atom has variation equal to the absolute value of
its signed amplitude. No separate variation or Jordan estimates are inputs. -/
theorem Partition.sum_cells [MeasurableSingletonClass α] (h : p.Partition)
    (hs : μ.totalVariation (↑p.nodes : Set α)ᶜ = 0)
    (hd : ∀ m ∈ p.nodes, |μ {m} - ν (p.cell m)| ≤ C * ε * W.real (p.cell m))
    (hJ : MeasurableSet J) :
    |μ J - ν (p.selected J)| ≤ C * ε * W.real (p.selected J) ∧
    μ.totalVariation.real J ≤ ν.totalVariation.real (p.selected J) +
      C * ε * W.real (p.selected J) := by
  classical
  let s := p.nodes.filter (· ∈ J)
  have hs' : (s : Set α) = ↑p.nodes ∩ J := Finset.coe_filter _ _
  have sub : (s : Set α) ⊆ ↑p.nodes := hs' ▸ inter_subset_left
  have subJ : (s : Set α) ⊆ J := hs' ▸ inter_subset_right
  have hz : μ.totalVariation (J \ ↑s) = 0 := by
    apply measure_mono_null _ hs
    rw [hs']
    exact fun _ hx hn => hx.2 ⟨hn, hx.1⟩
  have heq : μ J = μ (↑s : Set α) := by
    rw [← μ.of_add_of_sdiff s.measurableSet hJ subJ, μ.null_of_totalVariation_zero hz, add_zero]
  have htv : μ.totalVariation.real J = μ.totalVariation.real ↑s := by
    have hzero : μ.totalVariation.real (J \ ↑s) = 0 := by simp [measureReal_def, hz]
    have ht := measureReal_sdiff (μ := μ.totalVariation) subJ s.measurableSet
    exact sub_eq_zero.mp (ht.symm.trans hzero)
  have hu : p.selected J = ⋃ m ∈ s, p.cell m := by
    change p.selected J = ⋃ m ∈ (s : Set α), p.cell m
    rw [hs', selected]
  have hm : ∀ m ∈ s, MeasurableSet (p.cell m) := fun m hmem => h.measurable m (sub hmem)
  have hdis := h.disjoint.subset sub
  have single : (s : Set α).PairwiseDisjoint (fun m => ({m} : Set α)) :=
    fun _ _ _ _ hne => disjoint_singleton.mpr hne
  have hat : (↑s : Set α) = ⋃ m ∈ s, ({m} : Set α) := (biUnion_of_singleton (s : Set α)).symm
  rw [heq, htv, hu, hat, μ.of_biUnion_finset single (fun m _ => .singleton m),
    ν.of_biUnion_finset hdis hm, measureReal_biUnion_finset single (fun m _ => .singleton m),
    measureReal_biUnion_finset hdis hm, measureReal_biUnion_finset hdis hm,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · exact (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun m hmem => hd m (sub hmem))
  · refine Finset.sum_le_sum fun m hmem => ?_
    rw [measureReal_def, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.variation_apply_singleton, toReal_eNorm, Real.norm_eq_abs]
    have ha := ν.norm_le_totalVariation (p.cell m)
    rw [Real.norm_eq_abs] at ha
    have hb := (abs_sub_abs_le_abs_sub (μ {m}) (ν (p.cell m))).trans (hd m (sub hmem))
    linarith only [ha, hb]

theorem Partition.exists_cell (h : p.Partition) (x : α) :
    ∃ m ∈ p.nodes, x ∈ p.cell m := by
  have hx : x ∈ ⋃ m ∈ p.nodes, p.cell m := h.cover.symm ▸ mem_univ x
  simpa only [mem_iUnion, exists_prop] using hx

theorem Partition.unique (h : p.Partition) {m n x : α}
    (hm : m ∈ p.nodes) (hn : n ∈ p.nodes) (hx : x ∈ p.cell m) (hy : x ∈ p.cell n) :
    m = n := by
  by_contra hne
  exact disjoint_left.mp (h.disjoint hm hn hne) hx hy

theorem Partition.mem_selected (h : p.Partition) {m x : α} (hm : m ∈ p.nodes)
    (hx : x ∈ p.cell m) : x ∈ p.selected J ↔ m ∈ J := by
  constructor
  · intro hx'
    obtain ⟨n, hn, hn'⟩ := mem_iUnion₂.mp hx'
    exact (h.unique hm hn.1 hx hn') ▸ hn.2
  · exact fun hj => mem_iUnion₂.mpr ⟨m, ⟨hm, hj⟩, hx⟩

/-- The parts of cells that could be cut at z. At a node we allow both sides,
but still exclude the node itself when the sides omit it. -/
def cut (p : Mesh α) (z : α) : Set α :=
  {x | ∃ m ∈ p.nodes, ∃ b, z ∈ insert m (p.side m b) ∧ x ∈ p.side m b}

variable [TopologicalSpace α]

/-- Each side lies between the node and one of the two sampling points.
Connectedness is imposed after restoring the node. -/
structure Fine (p : Mesh α) (W : Measure α) (ε : ℝ) : Prop extends p.Partition where
  split : ∀ m ∈ p.nodes, Disjoint (p.side m false) (p.side m true)
  connected : ∀ m ∈ p.nodes, ∀ b, IsPreconnected (insert m (p.side m b))
  small : ∀ m ∈ p.nodes, ∀ b, W.real (p.side m b) ≤ ε

theorem Fine.cut_le (h : p.Fine W ε) (z : α) : W.real (p.cut z) ≤ 2 * ε := by
  obtain ⟨m, hm, hz⟩ := h.exists_cell z
  have sub : p.cut z ⊆ p.side m false ∪ p.side m true := by
    rintro x ⟨n, hn, b, hz', hx⟩
    obtain rfl := h.unique hm hn hz (p.side_subset n b hz')
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  rw [two_mul]
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (h.small m hm false) (h.small m hm true)))

theorem Fine.cut_le_of_good (h : p.Fine W ε) {z : α} (good : z ∉ p.nodes) :
    W.real (p.cut z) ≤ ε := by
  obtain ⟨m, hm, hz⟩ := h.exists_cell z
  have hne : z ≠ m := fun he => good (he.symm ▸ hm)
  obtain ⟨b, hb⟩ : ∃ b, z ∈ p.side m b := by
    rcases (mem_insert_iff.mp hz).resolve_left hne with hl | hr
    · exact ⟨false, hl⟩
    · exact ⟨true, hr⟩
  refine (measureReal_mono ?_).trans (h.small m hm b)
  rintro x ⟨n, hn, c, hz', hx⟩
  obtain rfl := h.unique hm hn hz (p.side_subset n c hz')
  have hc := (mem_insert_iff.mp hz').resolve_left hne
  have hd := disjoint_left.mp (h.split m hm)
  cases b <;> cases c
  · exact hx
  · exact (hd hb hc).elim
  · exact (hd hc hb).elim
  · exact hx

omit [MeasurableSpace α] in
private theorem meets_frontier {s : Set α} (hs : IsPreconnected s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hin : x ∈ J) (hout : y ∉ J) :
    ∃ z ∈ s, z ∈ frontier J := by
  by_contra! h
  have hsub : s ⊆ (frontier J)ᶜ := fun z hz => h z hz
  rw [compl_frontier_eq_union_interior] at hsub
  have hd : Disjoint (interior J) (interior Jᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hs.subset_or_subset isOpen_interior isOpen_interior hd hsub with h₁ | h₂
  · exact hout (interior_subset (h₁ hy))
  · exact (interior_subset (h₂ hx)) hin

omit [IsFiniteMeasure W] in
/-- Every point counted differently from its node is on a side cut by an
endpoint. This also covers intervals with no nodes, and both ends in one cell. -/
theorem Fine.mismatch (h : p.Fine W ε) {a b : α} (ends : frontier J ⊆ {a, b}) :
    (p.selected J \ J) ∪ (J \ p.selected J) ⊆ p.cut a ∪ p.cut b := by
  intro x hx
  obtain ⟨m, hm, hxm⟩ := h.exists_cell x
  have hs := h.mem_selected (J := J) hm hxm
  have hdiff : (m ∈ J ∧ x ∉ J) ∨ (x ∈ J ∧ m ∉ J) := by
    rcases hx with h₁ | h₂
    · exact Or.inl ⟨hs.mp h₁.1, h₁.2⟩
    · exact Or.inr ⟨h₂.1, mt hs.mpr h₂.2⟩
  have hne : x ≠ m := by
    rintro rfl
    tauto
  obtain ⟨c, hc⟩ : ∃ c, x ∈ p.side m c := by
    rcases (mem_insert_iff.mp hxm).resolve_left hne with hl | hr
    · exact ⟨false, hl⟩
    · exact ⟨true, hr⟩
  have hm' : m ∈ insert m (p.side m c) := mem_insert _ _
  have hx' : x ∈ insert m (p.side m c) := mem_insert_of_mem _ hc
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ insert m (p.side m c), z ∈ frontier J := by
    rcases hdiff with h₁ | h₂
    · exact meets_frontier (h.connected m hm c) hm' hx' h₁.1 h₁.2
    · exact meets_frontier (h.connected m hm c) hx' hm' h₂.1 h₂.2
  rcases mem_insert_iff.mp (ends hz') with rfl | hz''
  · exact Or.inl ⟨m, hm, c, hz, hc⟩
  · obtain rfl := mem_singleton_iff.mp hz''
    exact Or.inr ⟨m, hm, c, hz, hc⟩

/-- Only the signed approximation on an individual cell is an analytic
input. Its weight is the original strength of *all* families there. -/
structure Sample (p : Mesh α) (μ ν : SignedMeasure α) (W : Measure α) (C ε : ℝ) : Prop where
  fine : p.Fine W ε
  dominates : ν.totalVariation ≤ W
  supported : μ.totalVariation (↑p.nodes : Set α)ᶜ = 0
  local_error : ∀ m ∈ p.nodes, |μ {m} - ν (p.cell m)| ≤ C * ε * W.real (p.cell m)

variable [MeasurableSingletonClass α]

/-- Construct the local estimates from Riemann problems and the BV data.
Here x, y are the sampled states and a, b are the two traces at m. The constant
K converts strength into state variation. Both identities on the atoms are
exact, including at m where the original solution has no jump. -/
theorem Sample.of_traces {Ω : Set State} {F : State × State → ℝ} {L K : ℝ}
    (f : Solver Ω F L) (hf : p.Fine W ε) (hv : ν.totalVariation ≤ W)
    (hs : μ.totalVariation (↑p.nodes : Set α)ᶜ = 0)
    (sides : ∀ m ∈ p.nodes, ∀ d, MeasurableSet (p.side m d) ∧ m ∉ p.side m d)
    (traces : ∀ m ∈ p.nodes, ∃ x a b y : State,
      μ {m} = F (x, y) ∧ ν {m} = F (a, b) ∧ dist a b ≤ K * W.real {m} ∧
      SideLimit Ω F x a (K * W.real (p.side m false)) (ν (p.side m false)) ∧
      SideLimit Ω F b y (K * W.real (p.side m true)) (ν (p.side m true))) :
    p.Sample μ ν W (2 * L * K ^ 2) ε := by
  refine ⟨hf, hv, hs, ?_⟩
  intro m hm
  obtain ⟨x, a, b, y, hx, ha, hd, hl, hr⟩ := traces m hm
  obtain ⟨ml, nl⟩ := sides m hm false
  obtain ⟨mr, nr⟩ := sides m hm true
  have dis : Disjoint ({m} : Set α) (p.side m false ∪ p.side m true) :=
    disjoint_singleton_left.mpr (not_or.mpr ⟨nl, nr⟩)
  have he : p.cell m = {m} ∪ (p.side m false ∪ p.side m true) := by rw [singleton_union, cell]
  have sumν : ν (p.cell m) = ν (p.side m false) + F (a, b) + ν (p.side m true) := by
    rw [he, ν.of_union dis (.singleton m) (ml.union mr), ν.of_union (hf.split m hm) ml mr, ha]
    ring
  have sumW : W.real (p.cell m) = W.real {m} + (W.real (p.side m false) +
      W.real (p.side m true)) := by
    rw [he, measureReal_union dis (ml.union mr), measureReal_union (hf.split m hm) mr]
  rw [hx, sumν]
  refine (f.cell_error hl hr hd).trans ?_
  have hsmall : W.real (p.side m false) + W.real (p.side m true) ≤ 2 * ε := by
    rw [two_mul]
    exact add_le_add (hf.small m hm false) (hf.small m hm true)
  have hL := f.nonneg
  have hcost := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ L * K ^ 2 * W.real (p.cell m) from
      mul_nonneg (by positivity) measureReal_nonneg)
  rw [sumW] at hcost ⊢
  linarith only [hcost]

/-- On a whole period no endpoint error is needed. -/
theorem Sample.period (h : p.Sample μ ν W C ε) :
    Comparison μ ν univ (C * ε * W.real univ) := by
  have ht := h.fine.sum_cells h.supported h.local_error MeasurableSet.univ
  rw [h.fine.selected_univ] at ht
  exact comparison .univ ht.1 ht.2

theorem Sample.of_cuts (h : p.Sample μ ν W C ε) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hJ : MeasurableSet J) {a b : α} (ends : frontier J ⊆ {a, b}) {r : ℝ}
    (hc : W.real (p.cut a) + W.real (p.cut b) ≤ r * ε) :
    Comparison μ ν J ((C * W.real univ + r) * ε) := by
  have hu := h.fine.measurable_selected J
  have he := h.fine.sum_cells h.supported h.local_error hJ
  have ht := change_set ν hu hJ
  have charge : ν.totalVariation.real ((p.selected J \ J) ∪ (J \ p.selected J)) ≤ r * ε := by
    refine le_trans ?_ ((measureReal_union_le _ _).trans hc)
    exact ENNReal.toReal_mono (measure_ne_top W _)
      ((h.dominates _).trans (measure_mono (h.fine.mismatch ends)))
  have mass := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := W) (subset_univ (p.selected J))) (mul_nonneg hC hε)
  apply comparison hJ
  · refine (abs_sub_le (μ J) (ν (p.selected J)) (ν J)).trans ?_
    linarith only [he.1, ht.1, charge, mass]
  · linarith only [he.2, ht.2, charge, mass]

/-- Lemma 2.6(i) with good endpoints. Each endpoint costs at most ε. -/
theorem Sample.good (h : p.Sample μ ν W C ε) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hJ : MeasurableSet J) {a b : α} (ends : frontier J ⊆ {a, b})
    (ha : a ∉ p.nodes) (hb : b ∉ p.nodes) :
    Comparison μ ν J ((C * W.real univ + 2) * ε) := by
  apply h.of_cuts hC hε hJ ends
  rw [two_mul]
  exact add_le_add (h.fine.cut_le_of_good ha) (h.fine.cut_le_of_good hb)

/-- Including or excluding a node at an endpoint can cost two small sides
there. The atom itself is counted according to the same convention in both
measures. This uniform bound removes the need to move endpoints in (ii). -/
theorem Sample.interval (h : p.Sample μ ν W C ε) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hJ : MeasurableSet J) {a b : α} (ends : frontier J ⊆ {a, b}) :
    Comparison μ ν J ((C * W.real univ + 4) * ε) := by
  apply h.of_cuts hC hε hJ ends
  linarith only [h.fine.cut_le a, h.fine.cut_le b]

end Mesh

/-- Projecting the lift creates no extra endpoints, even at the seam.
The argument uses the open quotient map and compactness of the closed hull. -/
theorem arc_frontier (j : Arc) :
    frontier j.carrier ⊆ {(↑(sInf j.lift) : Circle), (↑(sSup j.lift) : Circle)} := by
  let q : ℝ → Circle := fun x => (x : Circle)
  have hop : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  rcases j.lift.eq_empty_or_nonempty with hempty | ⟨y, hy⟩
  · simp [Arc.carrier, hempty]
  have h : j.lift.Nonempty := ⟨y, hy⟩
  have hl : BddBelow j.lift := ⟨y - 1, fun x hx => by linarith only [j.short y hy x hx]⟩
  have hu : BddAbove j.lift := ⟨y + 1, fun x hx => by linarith only [j.short x hx y hy]⟩
  have ho : Ioo (sInf j.lift) (sSup j.lift) ⊆ j.lift := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨l, hl', hlx⟩ := exists_lt_of_csInf_lt h hx
    obtain ⟨r, hr', hxr⟩ := exists_lt_of_lt_csSup h hx'
    exact j.connected.out hl' hr' ⟨hlx.le, hxr.le⟩
  have hcl : closure j.carrier ⊆ q '' Icc (sInf j.lift) (sSup j.lift) :=
    closure_minimal (image_mono fun _ hx => ⟨csInf_le hl hx, le_csSup hu hx⟩)
      (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed
  rintro z ⟨hz, hn⟩
  obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := hcl hz
  rcases hx.eq_or_lt with he | he
  · exact Or.inl (congrArg q he.symm)
  rcases hx'.eq_or_lt with he' | he'
  · exact Or.inr (mem_singleton_iff.mpr (congrArg q he'))
  · exact (hn (interior_maximal (image_mono ho) (hop _ isOpen_Ioo)
      ⟨x, ⟨he, he'⟩, rfl⟩)).elim

section Circle
variable {p : Mesh Circle} {μ ν : SignedMeasure Circle} {W : Measure Circle} [IsFiniteMeasure W]

/-- Lemma 2.6(i) on the paper's arcs, with either endpoint convention. -/
theorem Mesh.Sample.good_arc (h : p.Sample μ ν W C ε) (hC : 0 ≤ C) (hε : 0 ≤ ε) (j : Arc)
    (ha : (↑(sInf j.lift) : Circle) ∉ p.nodes) (hb : (↑(sSup j.lift) : Circle) ∉ p.nodes) :
    Comparison μ ν j.carrier ((C * W.real univ + 2) * ε) :=
  h.good hC hε j.measurable (arc_frontier j) ha hb

theorem Mesh.Sample.arc (h : p.Sample μ ν W C ε) (hC : 0 ≤ C) (hε : 0 ≤ ε) (j : Arc) :
    Comparison μ ν j.carrier ((C * W.real univ + 4) * ε) :=
  h.interval hC hε j.measurable (arc_frontier j)

/-- The three nonnegative measures used in the concentration estimate. -/
inductive Part
  | variation
  | positive
  | negative

def Part.mass (k : Part) (ν : SignedMeasure Circle) : WaveMass :=
  match k with
  | .variation => ⟨ν.totalVariation, inferInstance⟩
  | .positive => ⟨ν.toJordanDecomposition.posPart, inferInstance⟩
  | .negative => ⟨ν.toJordanDecomposition.negPart, inferInstance⟩

theorem Comparison.part {J : Set Circle} (h : Comparison μ ν J e) (k : Part) :
    (k.mass μ : Measure Circle).real J ≤ (k.mass ν : Measure Circle).real J + e := by
  cases k
  · exact h.variation
  · exact h.positive
  · exact h.negative

/-- These are precisely the two bounds required by limsup_restart_measure_le.
The cap is independent of the mesh and mesh size. -/
theorem Mesh.Sample.restart_bounds (h : p.Sample μ ν W C ε) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1) (k : Part) :
    WaveMass.size (k.mass μ) ≤ WaveMass.size (k.mass ν) + C * W.real univ ∧
    ∀ j : Arc, WaveMass.amount (k.mass μ) j ≤ WaveMass.amount (k.mass ν) j +
      (C * W.real univ + 4) * ε := by
  refine ⟨(h.period.part k).trans (add_le_add le_rfl ?_), fun j => (h.arc hC hε j).part k⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hsmall) measureReal_nonneg

/-- Applying Lemma 2.6(ii) directly to changing nodes and arbitrary arcs. -/
theorem limsup_concentration_le {sample : ℝ → SignedMeasure Circle}
    (hC : 0 ≤ C) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ p : Mesh Circle, p.Sample (sample ε) ν W C ε)
    (k : Part) (B : ℝ) :
    limsup (fun ε => concentration (k.mass (sample ε)) B) (𝓝[>] (0 : ℝ)) ≤
      concentration (k.mass ν) (B / 2) := by
  have hW : 0 ≤ W.real univ := measureReal_nonneg
  apply limsup_restart_measure_le (I := Arc.carrier) (d := Arc.length)
    (μ := fun ε => (k.mass (sample ε) : Measure Circle)) (ν := (k.mass ν : Measure Circle))
    (C := C * W.real univ + 4) (M := WaveMass.size (k.mass ν) + C * W.real univ)
    (fun j => j.measurable) (by positivity)
  filter_upwards [h, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε he he'
  obtain ⟨p, hp⟩ := hε
  exact hp.restart_bounds hC (le_of_lt he) (le_of_lt he') k

end Circle

end Sampling
end PeriodicEuler
end
end
