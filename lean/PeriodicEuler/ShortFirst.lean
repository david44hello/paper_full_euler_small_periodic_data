-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalHistory
public import PeriodicEuler.InitialFans

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace ShortFirst

open EntropyStep (Jump)
open StripHistory (First branch live)
open RiemannSolver (jump)
open PrefixLink.CrossingGeometry (Family)

set_option autoImplicit false

/-! The initial cut in the entropy variation argument. Read both shocks
and the stationary contact at the same node before the fans separate.
The list order is the launch order. The trace uses representatives in (0,1]. -/

variable {F : RiemannSolver} {u : Profile} (p : Sampling.Plan F u) (j : ℕ)

def nodes : List Circle :=
  (List.range (p.grid j).grid.n).map (p.grid j).node

theorem mem_nodes {q : Circle} : q ∈ nodes p j ↔ q ∈ (p.grid j).mesh.nodes := by
  simp only [nodes, List.mem_map, List.mem_range, (p.grid j).mem_nodes, (p.grid j).grid.mem_I]

theorem nodes_nodup : (nodes p j).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi k hk
  exact (p.grid j).node_inj ((p.grid j).grid.mem_I.mpr (List.mem_range.mp hi))
    ((p.grid j).grid.mem_I.mpr (List.mem_range.mp hk))

/-- The signed strength and entropy change of one solver branch. -/
def label (F : RiemannSolver) (v : Profile) (w : Bool) (q : Circle) : Jump × ℝ :=
  let x := periodLift q
  let a := branch F w (Function.leftLim v x) (v x)
  (⟨x, a.2⟩, a.1)

theorem label_site (F : RiemannSolver) (v : Profile) (w : Bool) (q : Circle) :
    ((label F v w q).1.pos : Circle) = q :=
  AddCircle.coe_equivIoc (a := 0)

/-- Retain the full negative branch at each node, once per family. -/
def first (w : Bool) : First F (p.sample j) w where
  shocks := ((nodes p j).filter fun q => decide ((label F (p.sample j) w q).2 < 0)).map
    (label F (p.sample j) w)
  distinct := by
    simp only [List.map_map, Function.comp_def, label_site, List.map_id']
    exact (nodes_nodup p j).filter _
  read e he := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    refine ⟨of_decide_eq_true (List.mem_filter.mp hq).2, ?_⟩
    rw [label_site]
    rfl

theorem mem_shocks (w : Bool) (e : Jump × ℝ) :
    e ∈ (first p j w).shocks ↔ ∃ q ∈ (p.grid j).mesh.nodes,
      (label F (p.sample j) w q).2 < 0 ∧ label F (p.sample j) w q = e := by
  simp only [first, List.mem_map, List.mem_filter, mem_nodes, decide_eq_true_eq, and_assoc]

/-- Zero contacts are absent, as in the binary replacement rule. -/
def contacts : List Jump :=
  (nodes p j).flatMap fun q => live (periodLift q) (jump (p.sample j) F.k q)

theorem contacts_initialStage (ε : ℝ) :
    contacts p j = (p.initialStage j ε .contact).map fun f =>
      (⟨periodLift (f.x : Circle), f.σ⟩ : Jump) := by
  simp only [contacts, nodes, List.flatMap_map, Sampling.Plan.initialStage,
    InitialFans.launch, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  simp only [Sampling.Plan.pieces, Sampling.Plan.atom, (p.sampled j).μc_singleton,
    live, InitialFans.single, Crossings.packet]
  split <;> rfl

private theorem negative_split (ε a : ℝ) :
    ((InitialFans.split ε a).filter fun t => decide (t < 0)) =
      if a < 0 then [a] else [] := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [InitialFans.split_shock ε ha, ha]
  · simp
  · have hn : ¬ a / (⌈a / ε⌉₊ : ℝ) < 0 := not_lt.mpr (by positivity)
    simp [InitialFans.split, ha, ha.not_gt, hn]

/-- In launch order the labels are exactly the negative stage fronts,
with their strengths unchanged and their entropy changes read at the node. -/
theorem shocks_initialStage (w : Bool) (ε : ℝ) :
    (first p j w).shocks =
      ((p.initialStage j ε (if w then .fast else .slow)).filter fun f => decide (f.σ < 0)).map
        fun f => ((label F (p.sample j) w (f.x : Circle)).1, f.σ) := by
  have pieces (q : Circle) :
      p.pieces j ε (if w then .fast else .slow) q =
        InitialFans.split ε (label F (p.sample j) w q).2 := by
    cases w
    · exact congrArg (InitialFans.split ε) ((p.sampled j).μz_singleton q)
    · exact congrArg (InitialFans.split ε) ((p.sampled j).μw_singleton q)
  simp only [first, nodes, Sampling.Plan.initialStage, InitialFans.launch, pieces]
  induction List.range (p.grid j).grid.n with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, List.flatMap_cons, List.filter_append, List.map_append, ← ih]
    simp only [Crossings.packet, List.filter_map, Function.comp_def, negative_split,
      Sampling.CircleMesh.node]
    by_cases hs : (label F (p.sample j) w ((p.grid j).lift i : Circle)).2 < 0 <;>
      simp [hs, List.filter_map, Function.comp_def, Sampling.CircleMesh.node]

private theorem mem_arc {x : ℝ} (hx : x ≤ 1) (q : Circle) :
    q ∈ Acoustic.arc 0 x ↔ periodLift q ≤ x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have he : periodLift (y : Circle) = y :=
      AddCircle.equivIoc_coe_of_mem (a := 0) (by
        rw [zero_add]
        exact ⟨hy.1, hy.2.trans hx⟩)
    exact he.le.trans hy.2
  · exact fun h => ⟨periodLift q, ⟨(periodLift_mem q).1,h⟩, AddCircle.coe_equivIoc (a := 0)⟩

/-- The entropy derivative of the sample is supported on the nodes.
Restricting it to (0,x] includes the seam exactly when x = 1. -/
theorem entropy_nodes (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    entropy (p.sample j x) - entropy (p.sample j 0) =
      ((nodes p j).map fun q =>
        if periodLift q ≤ x then periodJump (entropy ∘ p.sample j) q else 0).sum := by
  classical
  let h := Acoustic.entropy_bv (p.sampled j).bv
  let μ := Acoustic.derivative h
  let s := (p.grid j).mesh.nodes.filter (fun q => periodLift q ≤ x)
  have sub : (s : Set Circle) ⊆ Acoustic.arc 0 x :=
    fun q hq => (mem_arc hx.2 q).mpr (Finset.mem_filter.mp hq).2
  have hz : μ.totalVariation (Acoustic.arc 0 x \ ↑s) = 0 := by
    apply measure_mono_null _ ((p.grid j).sampleProfile_derivative_support h)
    exact fun q hq hn => hq.2 (Finset.mem_filter.mpr ⟨hn, (mem_arc hx.2 q).mp hq.1⟩)
  have len : x - 0 ≤ 1 := by simpa using hx.2
  have eval : μ (Acoustic.arc 0 x) = μ (↑s : Set Circle) := by
    rw [← μ.of_add_of_sdiff s.measurableSet (Acoustic.measurable_arc len) sub,
      μ.null_of_totalVariation_zero hz, add_zero]
  have dis : (s : Set Circle).PairwiseDisjoint (fun q => ({q} : Set Circle)) :=
    fun _ _ _ _ hne => disjoint_singleton.mpr hne
  have eq : (↑s : Set Circle) = ⋃ q ∈ s, ({q} : Set Circle) :=
    (biUnion_of_singleton (s : Set Circle)).symm
  have hn : (nodes p j).toFinset = (p.grid j).mesh.nodes := by
    ext q
    rw [List.mem_toFinset, mem_nodes]
  refine (Acoustic.derivative_arc h hx.1 len).symm.trans (eval.trans ?_)
  rw [eq, μ.of_biUnion_finset dis (fun q _ => .singleton q),
    ← List.sum_toFinset _ (nodes_nodup p j), hn, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun q _ => h.circleDerivative_singleton q

private theorem trace_append (l r : List Jump) (x : ℝ) :
    Jump.trace (l ++ r) x = Jump.trace l x + Jump.trace r x := by simp [Jump.trace]

/-- Suppressing nonnegative strengths leaves the entropy sum unchanged. -/
theorem trace_shocks (w : Bool) (x : ℝ) :
    Jump.trace ((first p j w).shocks.map Prod.fst) x =
      ((nodes p j).map fun q =>
        if periodLift q ≤ x then (label F (p.sample j) w q).1.change else 0).sum := by
  have pos (q : Circle) : (label F (p.sample j) w q).1.pos = periodLift q := rfl
  simp only [first, Jump.trace, List.map_map, Function.comp_def, pos]
  induction nodes p j with
  | nil => rfl
  | cons q qs ih =>
    by_cases hs : (label F (p.sample j) w q).2 < 0
    · simp [hs, ih]
    · have zero : (label F (p.sample j) w q).1.change = 0 := by
        cases w
        · exact ((p.sampled j).z _ (periodLift_mem q)).rare (le_of_not_gt hs)
        · exact ((p.sampled j).w _ (periodLift_mem q)).rare (le_of_not_gt hs)
      simp [hs, zero, ih]

theorem trace_contacts (x : ℝ) :
    Jump.trace (contacts p j) x = ((nodes p j).map fun q =>
      if periodLift q ≤ x then jump (p.sample j) F.k q else 0).sum := by
  unfold contacts
  induction nodes p j with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, trace_append, ih, List.map_cons, List.sum_cons]
    by_cases hk : jump (p.sample j) F.k q = 0 <;> simp [live, hk, Jump.trace]

/-- The initial trace required by `StripHistory.Observed.start`, including
compound jumps and both endpoints of the fundamental interval. -/
theorem start (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    entropy (p.sample j x) = entropy (p.sample j 0) +
      Jump.trace ((first p j true).shocks.map Prod.fst ++
        (first p j false).shocks.map Prod.fst ++ contacts p j) x := by
  rw [← sub_eq_iff_eq_add', entropy_nodes p j x hx, trace_append, trace_append,
    trace_shocks, trace_shocks, trace_contacts, ← List.sum_map_add, ← List.sum_map_add]
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  rw [(p.sampled j).entropy_split]
  have hw : (label F (p.sample j) true q).1.change = jump (p.sample j) F.sw q := rfl
  have hz : (label F (p.sample j) false q).1.change = jump (p.sample j) F.sz q := rfl
  rw [hw, hz]
  split <;> ring

end ShortFirst
end PeriodicEuler
end
end
