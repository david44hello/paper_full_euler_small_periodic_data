-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace PeriodicEuler
open Localize
open FiniteStrips (Run Layout Short Ends)
open PrefixLink.CrossingGeometry (Family)
open LaunchSpeeds (Front)
open StripSampling (family)
set_option autoImplicit false

namespace ColumnInitial

/-- Change coordinates on the circle without interchanging the physical families. -/
def chart (w : Bool) (x : Circle) := if w then x else -x

theorem chart_eq (w : Bool) (x y : Circle) :
    chart w x = y ↔ x = chart w y := by
  cases w <;> simp [chart, neg_eq_iff_eq_neg]

/-- One signed launch occurrence, including its multiplicity in a rarefaction. -/
def piece (a : Family) (f : Front) : Multiset ℝ :=
  if f.wave.1 = a then {f.wave.2} else 0

def atNode (w : Bool) (a : Family) (x : Circle) (f : Front) : Multiset ℝ :=
  if chart w f.x = x then piece a f else 0

private theorem selected_node (row : List Front) (w : Bool) (a : Family) (x : Circle) :
    (∑ i : Fin row.length, atNode w a x (row.get i)) =
      StripSampling.selected {chart w x} (LaunchSpeeds.stage row a) := by
  have aux (l : List Front) :
      (l.map (atNode w a x)).sum =
        StripSampling.selected {chart w x} (LaunchSpeeds.stage l a) := by
    induction l with
    | nil => simp [LaunchSpeeds.stage, StripSampling.selected, PrefixLink.CrossingGeometry.roster]
    | cons f l ih =>
      by_cases ha : f.wave.1 = a <;> by_cases hx : (f.x : Circle) = chart w x <;>
        simp [LaunchSpeeds.stage, StripSampling.selected, PrefixLink.CrossingGeometry.roster,
          atNode, chart_eq, piece, ha, hx] at ih ⊢ <;> rw [ih]
      simp
  rw [← aux]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
    congrArg (fun l => (l.map (atNode w a x)).sum) (List.ofFn_get row)

/-- Isolating one node in the spatial launch recovers exactly its signed list. -/
private theorem launch_node {V : Measure Circle} {bad : Set Circle} {η : ℝ}
    (g : Sampling.CircleMesh V bad η) (f : Circle → List ℝ) {x : Circle}
    (hx : x ∈ g.mesh.nodes) :
    StripSampling.selected {x} (InitialFans.launch g f) = (f x : Multiset ℝ) := by
  let one (y : Circle) := if y = x then f y else []
  have eq (s : Set Circle) (hs : s = {x}) :
      (InitialFans.launch g f).filter (fun e => decide ((e.x : Circle) ∈ s)) =
      InitialFans.launch g one := by
    rw [InitialFans.launch, List.filter_flatMap, InitialFans.launch]
    refine List.flatMap_congr fun i _ => ?_
    by_cases h : (g.lift i : Circle) = x <;>
      simp [one, Crossings.packet, List.filter_map, Function.comp_def, Sampling.CircleMesh.node, hs, h]
  rw [StripSampling.selected, eq _ rfl, InitialFans.roster_launch, Finset.sum_eq_single_of_mem x hx]
  · simp [one]
  · intro y _ hy
    simp [one, hy]

variable {row : List Front} {w : Bool} {t : ℝ} {R : Run} {good : ℝ → Prop}
    {V : ℕ → ℝ}

/-- Both copy tests use the same lift of the occurrence. The inequalities
are weak even when one or both cuts pass through its birth site. -/
theorem location (inc : InitialBoundary.IndexedIncidence w row V R t good)
    {I : Decay.Piece} (ends : Ends good I) {i : Fin row.length}
    (keep : inc.label i ∈ R.fronts I t) :
    ∃ y ∈ Icc (R.slice I t).1 (R.slice I t).2, (y : Circle) = chart w (row.get i).x := by
  rw [← Run.fronts_withOffsets R inc.offset] at keep
  obtain ⟨k, left, right⟩ := keep
  obtain ⟨_, lo, _⟩ := inc.endpoint _ ends.1
  obtain ⟨_, hi, _⟩ := inc.endpoint _ ends.2
  rw [lo.side] at left
  rw [hi.side] at right
  let y := InitialBoundary.orient w (row.get i).x + k
  refine ⟨y, ⟨left.elim LT.lt.le (fun h => h.1.ge),
    le_of_not_gt (fun h => right (.inl h))⟩, ?_⟩
  rw [← chart_eq]
  exact (InitialBoundary.project_iff w _ y).mpr ⟨k, rfl⟩

variable {β : Type*} {K : Finset β} {q : β → Decay.Piece}

/-- The allocation tests occurrence labels before forgetting their positions.
In particular two different columns can receive pieces of a single fan. -/
def take (row : List Front) (w : Bool) (a : Family) (keep : Fin row.length → Prop)
    (x : Circle) : Multiset ℝ :=
  ∑ i : Fin row.length, if keep i then atNode w a x (row.get i) else 0

private theorem partition (K : Finset β) (P : β → Prop)
    (unique : ∀ j ∈ K, ∀ l ∈ K, P j → P l → j = l) (v : Multiset ℝ) :
    (∑ j ∈ K, if P j then v else 0) + (if ∃ j ∈ K, P j then 0 else v) = v := by
  by_cases h : ∃ j ∈ K, P j
  · rw [ite_eq_left h, add_zero]
    obtain ⟨j, hj, hP⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj, ite_eq_left hP]
    exact fun l hl ne => ite_eq_right fun hQ => ne (unique l hl j hj hQ hP)
  · rw [ite_eq_right h, Finset.sum_eq_zero, zero_add]
    exact fun j hj => ite_eq_right fun hP => h ⟨j,hj,hP⟩

/-- Allocate the entire layout together. The residual list consists of
the actual occurrences that no column selected at the node. -/
def initial (inc : InitialBoundary.IndexedIncidence w row V R t good)
    (side : ∀ i, Antitone (R.right t i)) (order : FiniteStrips.Lift (R.curve t))
    (layout : Layout (fun j : K => q j.val)) (ends : ∀ j ∈ K, Ends good (q j))
    (a : Family) {μ : SignedMeasure Circle} {nodes : Finset Circle}
    (packets : LongBudget.Packets μ nodes)
    (fan : ∀ x ∈ nodes, (∑ i : Fin row.length, atNode w a x (row.get i)) = packets.fan x) :
    LongBudget.Initial packets K (fun j => R.slice (q j) t) where
  take j := take row w a (fun i => inc.label i ∈ R.fronts (q j) t)
  allocated x hx := by
    let P := fun i j => inc.label i ∈ R.fronts (q j) t
    refine ⟨∑ i, if ∃ j ∈ K, P i j then 0 else atNode w a x (row.get i), ?_⟩
    unfold take
    rw [← fan x hx, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => partition K (P i) ?_ _
    intro j hj l hl h₁ h₂
    by_contra ne
    have apart := layout.apart (show (⟨j,hj⟩ : K) ≠ ⟨l,hl⟩ from fun e => ne (congrArg Subtype.val e))
    exact Set.disjoint_left.mp (Run.no_common side apart) h₁ h₂
  location j hj x _ hn := by
    have short : Short (R.slice (q j) t) := (layout.map order).short ⟨j,hj⟩
    rw [LongBudget.right_eq short]
    by_contra miss
    apply hn
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · rename_i kept
      unfold atNode
      apply ite_eq_right
      intro eq
      obtain ⟨y, hy, site⟩ := location inc (ends j hj) kept
      exact miss ⟨y, hy, site.trans eq⟩
    · rfl

theorem take_sum {nodes : Finset Circle}
    (covered : ∀ i : Fin row.length, chart w (row.get i).x ∈ nodes)
    (a : Family) (keep : Fin row.length → Prop) (g : ℝ → ℝ) :
    ((∑ x ∈ nodes, take row w a keep x).map g).sum =
      InitialBoundary.amount row a g keep := by
  let F : Multiset ℝ →+ ℝ :=
    ⟨⟨fun m => (m.map g).sum, by simp⟩, fun u v => by simp⟩
  change F _ = _
  unfold take
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (covered i)]
  · change (Multiset.map g _).sum = _
    by_cases h : keep i <;> by_cases ha : (row.get i).wave.1 = a <;>
      simp [InitialBoundary.term, atNode, piece, h, ha, -List.get_eq_getElem]
  · intro y _ hy
    simp [atNode, Ne.symm hy, -List.get_eq_getElem]

end ColumnInitial

namespace UnitRuns.Full.EndPoint
open SelectedFrames (launchSample)
open ColumnInitial (chart atNode)
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (z : Bool) {good : ℝ → Prop}

private theorem sample_nodes (h : Full s U t b k) (n : ℕ) (z : Bool) (x : Circle) :
    x ∈ (launchSample h n z rfl).mesh.nodes ↔ chart (!z) x ∈ (h.mesh.grid n).mesh.nodes := by
  cases z
  · exact Iff.rfl
  · exact Sampling.Mesh.mem_reflected_nodes (p := (h.mesh.grid n).mesh)

theorem columnNode (i : Fin p.row.length) :
    chart (!z) (p.row.get i).x ∈ (launchSample h n z rfl).mesh.nodes := by
  rw [sample_nodes, show ∀ x, chart (!z) (chart (!z) x) = x by cases z <;> simp [chart]]
  exact InitialBoundary.sites_subset_sampleSet p.launch.first true
    (show (p.row.get i).x ∈ InitialBoundary.sites true p.row from ⟨i, rfl⟩)

/-- Reflection changes the address of a node. Its roster is still the
physical family f of the very same launch used to construct the strips. -/
theorem columnFan (f : Bool) (x : Circle) (hx : x ∈ (launchSample h n z rfl).mesh.nodes) :
    (∑ i : Fin p.row.length, atNode (!z) (family f) x (p.row.get i)) =
      ((launchSample h n z rfl).packets f).fan x := by
  rw [ColumnInitial.selected_node, p.launch.first.stage]
  refine (ColumnInitial.launch_node (h.mesh.grid n)
    (h.mesh.pieces n (h.mesh.η n) (family f)) ((sample_nodes h n z x).mp hx)).trans ?_
  cases z <;> cases f <;> rfl

def openingIncidence (clear : ∀ x, good x → p.clear (!z) x) :
    InitialBoundary.IndexedIncidence (!z) p.row (p.division.initialCell p.ordinary.1.1).f.v
      (p.acoustic (!z) good) t good := by
  let a := (p.acousticStrips (!z) good clear).first
  have curve : (p.acoustic (!z) good).curve t = p.division.curve (!z) t t := by
    rw [a.curve, Cycle.Driver.End.Division.curve, add_sub_cancel]
    rfl
  exact p.division.initialIndexedIncidence p.ordinary.1.1 (!z) p.launch
    (fun x hx => (clear x hx).2) p.opening.injective curve a.side
    (fun I hi hg => a.observed I ⟨hi,hg⟩)

variable {β : Type*} (clear : ∀ x, good x → p.clear (!z) x)
    (K : Finset β) (q : β → Decay.Piece)
    (layout : Layout (fun j : K => q j.val)) (valid : ∀ j ∈ K, tests good (q j))

/-- The two first columns use the same assignments of opening labels. -/
def columnFirst (f : Bool) :
    LongBudget.Initial ((launchSample h n z rfl).packets f) K
      (fun j => (p.acoustic (!z) good).slice (q j) t) :=
  ColumnInitial.initial (p.openingIncidence z clear)
    (PeriodicLift.right_mono (p.division.lifted (!z)) 0 (fun _ => p.readAnchor (!z)) t)
    (p.lift (!z) t) layout (fun j hj => (valid j hj).2) (family f) _ (p.columnFan z f)

theorem columnFirst_take (f : Bool) (j : β) (x : Circle) :
    (p.columnFirst z clear K q layout valid f).take j x =
      ColumnInitial.take p.row (!z) (family f)
        (fun i => p.opening i ∈ (p.acoustic (!z) good).fronts (q j) t) x := rfl

theorem columnFirst_sum (f : Bool) (j : β) (g : ℝ → ℝ) :
    ((∑ x ∈ (launchSample h n z rfl).mesh.nodes,
      (p.columnFirst z clear K q layout valid f).take j x).map g).sum =
      InitialBoundary.amount p.row (family f) g
        (fun i => p.opening i ∈ (p.acoustic (!z) good).fronts (q j) t) :=
  ColumnInitial.take_sum (p.columnNode z) _ _ _

/-- The local w slot is the principal sound, and the local z slot is
the transverse sound. The same signed packets also give the net. -/
theorem columnFirst_readouts (j : β) (hj : j ∈ K) :
    let first := p.columnFirst z clear K q layout valid
    let W := (p.acoustic (!z) good).waves (q j) t
    W.mass .w = (first (!z)).strength j ∧
    W.mass .z = (first z).strength j ∧
    W.net = (∑ x ∈ (launchSample h n z rfl).mesh.nodes, (first (!z)).take j x).sum ∧
    W.V = ∑ f, (first f).strength j := by
  intro first W
  have read : W = InitialBoundary.readout (!z) p.row
      (fun i => p.opening i ∈ (p.acoustic (!z) good).fronts (q j) t) :=
    (p.acousticStrips (!z) good clear).first.observed (q j) (valid j hj)
  have principal : W.mass .w = (first (!z)).strength j := by
    rw [read, LongBudget.Initial.strength_eq]
    exact (p.columnFirst_sum z clear K q layout valid (!z) j abs).symm
  have transverse : W.mass .z = (first z).strength j := by
    rw [read, LongBudget.Initial.strength_eq]
    simp only [InitialBoundary.readout, Bool.not_not]
    exact (p.columnFirst_sum z clear K q layout valid z j abs).symm
  refine ⟨principal, transverse, ?_, ?_⟩
  · rw [read]
    have net := p.columnFirst_sum z clear K q layout valid (!z) j id
    rw [Multiset.map_id] at net
    exact net.symm
  · rw [FiniteStrips.Waves.V, principal, transverse, Fintype.sum_bool]
    cases z
    · rfl
    · exact add_comm _ _

/-- The first and initial fields of ForwardPartition.Columns, without
a dense run. The construction works for the empty layout as well. -/
theorem columnInitial (p : h.EndPoint n e) (z : Bool) {good : ℝ → Prop}
    (clear : ∀ x, good x → p.clear (!z) x) (K : Finset β) (q : β → Decay.Piece)
    (layout : Layout (fun j : K => q j.val)) (valid : ∀ j ∈ K, tests good (q j)) :
    let R := p.acoustic (!z) good
    ∃ first : ∀ f : Bool, LongBudget.Initial ((launchSample h n z rfl).packets f) K
        (fun j => R.slice (q j) t),
      ∀ j ∈ K, (R.waves (q j) t).V = ∑ f, (first f).strength j :=
  ⟨p.columnFirst z clear K q layout valid, fun j hj =>
    (p.columnFirst_readouts z clear K q layout valid j hj).2.2.2⟩

/-- Transport the same joint statement to the mesh equality used by
SelectedFrames.Columns.columns. -/
theorem columnInitial_of_eq (p : h.EndPoint n e) (z : Bool) {good : ℝ → Prop}
    (clear : ∀ x, good x → p.clear (!z) x) (K : Finset β) (q : β → Decay.Piece)
    (layout : Layout (fun j : K => q j.val)) (valid : ∀ j ∈ K, tests good (q j))
    {ε : ℝ} (eq : ε = h.mesh.η n) :
    let R := p.acoustic (!z) good
    ∃ first : ∀ f : Bool, LongBudget.Initial ((launchSample h n z eq).packets f) K
        (fun j => R.slice (q j) t),
      ∀ j ∈ K, (R.waves (q j) t).V = ∑ f, (first f).strength j := by
  subst ε
  exact p.columnInitial z clear K q layout valid

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
