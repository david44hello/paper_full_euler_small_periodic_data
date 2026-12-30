-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests
public import PeriodicEuler.ColumnInitial
public import PeriodicEuler.PoolOccurrence
public import PeriodicEuler.PoolSpeed

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
set_option autoImplicit false

namespace AssignedStrips
open Lift

variable {D : Run} {T : Finset ↥(terminals D)}

/-- Both limiting cuts at the initial time, in the orientation of the strip. -/
def initialPiece (D : Run) (P : ↥(terminals D)) : Decay.Piece :=
  ((left D (P.val, 0) D.length).x, (right D (P.val, 0) D.length).x)

/-- Separation on the covering line, including different copies of one terminal. -/
def TerminalApart (T : Finset ↥(terminals D)) : Prop :=
  ∀ P ∈ T, ∀ Q ∈ T, ∀ k l : ℤ, (P.val, k) ≠ (Q.val, l) →
    Apart D (P.val, k) (Q.val, l)

private theorem terminal_le (P : ↥(terminals D)) : P.val.level ≤ D.length := by
  obtain ⟨f, hf⟩ := (mem_terminals.mp P.property).1
  rw [← hf]
  exact f.i.isLt.le

theorem initialPiece_short (P : ↥(terminals D)) : FiniteStrips.Short (initialPiece D P) := by
  let a : Lift := (P.val, 0)
  have lev : a.1.level ≤ D.length := terminal_le P
  have lohi : (left D a a.1.level).Before (right D a a.1.level) := by
    rw [left_start, right_start]
    exact ⟨le_rfl, fun _ _ => trivial⟩
  have next : (right D a a.1.level).Before (left D (a.add 1) a.1.level) := by
    rw [left_add, left_start, right_start]
    simp [Backward.Cut.Before, lo, hi, shift]
  have le : (right D a D.length).Before (left D (a.add 1) D.length) :=
    carry_order le_rfl le_rfl next lev
  rw [left_add] at le
  exact ⟨(carry_order le_rfl le_rfl lohi lev).1, by
    simpa only [shift, Int.cast_one, initialPiece, a] using le.1⟩

theorem TerminalApart.disjoint (sep : TerminalApart T) {P Q : ↥(terminals D)}
    (hp : P ∈ T) (hq : Q ∈ T) (ne : P ≠ Q) : DisjointStrips D P.val Q.val :=
  fun k l => sep P hp Q hq k l fun e => ne (Subtype.ext (congrArg Prod.fst e))

theorem TerminalApart.pairwise (sep : TerminalApart T) :
    (T : Set ↥(terminals D)).Pairwise fun P Q =>
      FiniteStrips.Apart (initialPiece D P) (initialPiece D Q) := by
  intro P hp Q hq ne k
  have h : Apart D (P.val, 0) (Lift.add (Q.val, 0) k) := sep.disjoint hp hq ne _ _
  rcases h with h | h
  · have u := h (terminal_le P) (terminal_le Q)
    rw [left_add] at u
    exact .inl u.1
  have u := h (terminal_le Q) (terminal_le P)
  rw [right_add] at u
  exact .inr u.1

/-- At the bottom of the slab the different members of a fan can coincide.
Only the two weak inequalities survive there. -/
private theorem Segment.start_bounds (f : Segment D) :
    f.start ∈ Icc (left D (f.top, 0) f.foot.level).x (right D (f.top, 0) f.foot.level).x := by
  have step (p : Backward.Cut) (hx : p.x = f.f.x) :
      carry D f.top.level p f.foot.level = f.chart.slab.back p f.chart.slab.T := by
    change carry D f.i.val p (f.i.val + 1) = _
    rw [carry_step le_rfl, carry_start, f.advance_eq, Chart.move_unit _ _ (hx.symm ▸ f.unit)]
  have respect (p : Backward.Cut) := f.chart.slab.diagram.noncrossing_closed f.mem f.wave
    p (right_mem_Icc.mpr f.chart.slab.duration.le)
  rw [left, right, pos_zero, step _ rfl, step _ rfl]
  exact ⟨(respect _).1.2 (inside_point _).1, (respect _).1.1 (inside_point _).2⟩

/-- The translate is fixed by the top test and the winding of this very
segment. No uniqueness of a front at the initial node is needed. -/
theorem initialSection_location (P : ↥(terminals D)) {f : Segment D}
    (hf : f ∈ initialSection D P.val) :
    ∃ k : ℤ, f.foot.x + k ∈ Icc (initialPiece D P).1 (initialPiece D P).2 := by
  obtain ⟨first, l, cover⟩ := Finset.mem_filter.mp hf
  have lev : f.foot.level = D.length := (Finset.mem_filter.mp first).2
  have c : Covers D (P.val, 0) (f.top, -l) := by
    rw [f.inStrip_add]
    simpa only [Segment.InStrip, Lift.add, neg_neg, zero_add] using cover
  obtain ⟨low, high⟩ := c.bounds (show f.top.level ≤ f.foot.level from Nat.le_succ _)
  have pos : (f.top, -l) = Lift.add (f.top, 0) (-l) := by simp [Lift.add]
  rw [pos, left_add] at low
  rw [pos, right_add] at high
  refine ⟨⌊f.start⌋ + -l, ?_⟩
  rw [Int.cast_add, ← add_assoc, show f.foot.x + (⌊f.start⌋ : ℝ) = f.start from f.foot_pos]
  unfold initialPiece
  rw [← lev]
  exact ⟨low.1.trans (add_le_add_left f.start_bounds.1 _),
    (add_le_add_left f.start_bounds.2 _).trans high.1⟩

open ColumnInitial (chart)
open MeasureTheory

/-- Read an oriented section on a mesh with the same orientation if
`direct` is true and the opposite orientation otherwise. For physical
nodes the value of `direct` is the family Boolean itself. -/
def initialNodePiece (direct : Bool) (P : ↥(terminals D)) : Decay.Piece :=
  let I := initialPiece D P
  if direct then I else (-I.2, -I.1)

theorem initialNodePiece_short (direct : Bool) (P : ↥(terminals D)) :
    FiniteStrips.Short (initialNodePiece direct P) := by
  have h := initialPiece_short P
  cases direct
  · exact ⟨neg_le_neg h.1, by dsimp [initialNodePiece]; linarith only [h.2]⟩
  exact h

theorem TerminalApart.nodePairwise (sep : TerminalApart T) (direct : Bool) :
    (T : Set ↥(terminals D)).Pairwise fun P Q =>
      FiniteStrips.Apart (initialNodePiece direct P) (initialNodePiece direct Q) := by
  cases direct
  · intro P hp Q hq ne k
    have h := sep.pairwise hp hq ne (-k)
    rw [Int.cast_neg] at h
    dsimp [initialNodePiece]
    rcases h with h | h
    · right
      linarith only [h]
    left
    linarith only [h]
  exact sep.pairwise

theorem initialNodePiece_length (direct : Bool) (P : ↥(terminals D)) :
    (LongBudget.interiorArc (initialNodePiece direct P)).length =
      (initialPiece D P).2 - (initialPiece D P).1 := by
  rw [LongBudget.arc_length, LongBudget.right_eq (initialNodePiece_short _ _)]
  cases direct <;> simp [initialNodePiece]
  ring

theorem initialNodePiece_location (direct : Bool) (P : ↥(terminals D)) {f : Segment D}
    (hf : f ∈ initialSection D P.val) :
    ∃ y ∈ Icc (initialNodePiece direct P).1 (initialNodePiece direct P).2,
      (y : Circle) = chart direct f.foot.x := by
  obtain ⟨k, hk⟩ := initialSection_location P hf
  have proj : (↑(f.foot.x + k) : Circle) = f.foot.x :=
    (InitialBoundary.project_iff true f.foot.x _).mpr ⟨k, rfl⟩
  cases direct
  · exact ⟨-_, ⟨neg_le_neg hk.2, neg_le_neg hk.1⟩,
      (AddCircle.coe_neg (1 : ℝ)).trans (congrArg Neg.neg proj)⟩
  exact ⟨_, hk, proj⟩

/-- An occurrence contributes its signed strength once at its node. -/
def initialEntry (direct : Bool) (σ : Segment D → ℝ) (x : Circle) (f : Segment D) :
    Multiset ℝ :=
  if chart direct f.foot.x = x then {σ f} else 0

variable {μ : SignedMeasure Circle} {nodes : Finset Circle} {a : LongBudget.Packets μ nodes}
    {direct : Bool} {σ : Segment D → ℝ}

/-- Take the disjoint union of the selected segments before summing at
each node. Several strips may share a boundary node of a fan. -/
def initialAllocation (sep : TerminalApart T)
    (fan : ∀ x ∈ nodes, (∑ f ∈ initialFronts D, initialEntry direct σ x f) ≤ a.fan x) :
    LongBudget.Initial a T (initialNodePiece direct) where
  take P x := ∑ f ∈ initialSection D P.val, initialEntry direct σ x f
  allocated x hx := by
    let S := fun P : ↥(terminals D) => initialSection D P.val
    have disj : (T : Set ↥(terminals D)).PairwiseDisjoint S :=
      fun _ hp _ hq ne => (sep.disjoint hp hq ne).initial
    have sub : T.biUnion S ⊆ initialFronts D :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    have subfan := Finset.sum_le_sum_of_subset_of_nonneg (f := initialEntry direct σ x)
      sub (fun _ _ _ => Multiset.zero_le _)
    obtain ⟨rest, eq⟩ := Multiset.le_iff_exists_add.mp (subfan.trans (fan x hx))
    rw [← Finset.sum_biUnion disj]
    exact ⟨rest, eq.symm⟩
  location P _ x _ hn := by
    rw [LongBudget.right_eq (initialNodePiece_short _ _)]
    by_contra miss
    apply hn
    refine Finset.sum_eq_zero fun f hf => ite_eq_right ?_
    intro eq
    obtain ⟨y, hy, site⟩ := initialNodePiece_location direct P hf
    exact miss ⟨y, hy, site.trans eq⟩

theorem initialAllocation_strength (sep : TerminalApart T)
    (fan : ∀ x ∈ nodes, (∑ f ∈ initialFronts D, initialEntry direct σ x f) ≤ a.fan x)
    (covered : ∀ f ∈ initialFronts D, chart direct f.foot.x ∈ nodes) (P : ↥(terminals D)) :
    (initialAllocation sep fan).strength P = ∑ f ∈ initialSection D P.val, |σ f| := by
  let mass : Multiset ℝ →+ ℝ :=
    ⟨⟨UnitInteractions.mass, by simp [UnitInteractions.mass]⟩, UnitInteractions.mass_add⟩
  rw [LongBudget.Initial.strength_eq]
  change mass (∑ x ∈ nodes, ∑ f ∈ initialSection D P.val, initialEntry direct σ x f) = _
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_eq_single_of_mem _ (covered f (Finset.mem_filter.mp hf).1)]
  · change UnitInteractions.mass _ = _
    simp [initialEntry, UnitInteractions.mass]
  intro y _ ne
  exact ite_eq_right (Ne.symm ne)

end AssignedStrips

namespace Cycle.Driver.End.Division
open AssignedStrips (terminals initialFronts initialSection initialNodePiece
  initialEntry TerminalApart)
open ColumnInitial (atNode)
open StripSampling (family)

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (w : Bool) {hb : 0 < b}
    {row : List LaunchSpeeds.Front}

/-- The initial segment identified by the row label starts at the
physical launch node, including across the periodic seam. -/
theorem terminalLaunchNode (h : (q.initialCell hb).InitialRow row) {i : Fin row.length}
    {f : AssignedStrips.Segment (q.charts w)} (hf : f ∈ initialFronts (q.charts w))
    (lab : q.label w f = i.val) :
    ColumnInitial.chart w f.foot.x = (row.get i).x := by
  have lev : f.i.val + 1 = (q.charts w).length := (Finset.mem_filter.mp hf).2
  have size := lev.trans (q.length_charts w)
  have idx : q.cellIndex w f = q.initialIndex hb := by
    rw [q.cellIndex_eq_iff, Fin.val_rev]
    have zero : (q.initialIndex hb).val = 0 := rfl
    omega
  have len : f.chart.slab.T = q.grid.cut 1 := by
    rw [q.segment_chart, idx, q.chart_slab, ← q.initialLift_eq hb w,
      (q.initialLift hb w).length, sub_zero]
  obtain ⟨k, hk⟩ := (q.label_spec w f).2
  rw [idx, lab, ← q.initialCell_front hb w] at hk
  let r := (q.initialCell hb).initialOffset w i
  have loc : f.start = InitialBoundary.orient w (row.get i).x + ↑(k - r) := by
    unfold AssignedStrips.Segment.start
    rw [len, hk, ← h.front_pos]
    simp [r]
  change ColumnInitial.chart w ↑(Int.fract f.start) = _
  rw [loc, Int.fract_add_intCast, ColumnInitial.chart_eq]
  exact Cell.site_coe w _

/-- Restrict to the principal occurrences before reindexing. Neither
equal strengths nor coincident feet identify two occurrences. -/
theorem terminalLaunch (h : (q.initialCell hb).InitialRow row) :
    ∃ e : {i : Fin row.length // (row.get i).wave.1 = family w} ≃
        ↥(initialFronts (q.charts w)),
      ∀ i, ColumnInitial.chart w (e i).val.foot.x = (row.get i.val).x ∧
        q.strength w (e i).val = (row.get i.val).wave.2 := by
  obtain ⟨e, he⟩ := q.strand_start w hb row h
  refine ⟨e, fun i => ⟨?_, (he i).2.1⟩⟩
  exact q.terminalLaunchNode w h (e i).property (he i).1

/-- The nodal sum is taken over the original row labels. -/
theorem terminalEntries (h : (q.initialCell hb).InitialRow row) (x : Circle) :
    (∑ f ∈ initialFronts (q.charts w), initialEntry w (q.strength w) x f) =
      ∑ i : Fin row.length, atNode true (family w) x (row.get i) := by
  obtain ⟨e, he⟩ := q.terminalLaunch w h
  let A := fun i : Fin row.length => (row.get i).wave.1 = family w
  let F := fun i : Fin row.length => atNode true (family w) x (row.get i)
  have drop : (∑ i : Fin row.length, F i) = ∑ i : Subtype A, F i.val := by
    rw [← Finset.sum_subtype (p := A) (Finset.univ.filter A) (by simp) F,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : A i
    · exact (ite_eq_left hi).symm
    simp only [F, atNode, ColumnInitial.piece, show (row.get i).wave.1 ≠ family w from hi,
      ite_false, ite_self]
  rw [← Finset.sum_coe_sort, drop]
  symm
  apply Fintype.sum_equiv e
  intro i
  simp only [F, atNode, show ColumnInitial.chart true = id by rfl, id_eq,
    ColumnInitial.piece, i.property, initialEntry, (he i).1,
    (he i).2, ite_true]

private theorem physicalRowFan (h : (q.initialCell hb).InitialRow row)
    (x : Circle) (hx : x ∈ (p.grid j).mesh.nodes) :
    (∑ i : Fin row.length, atNode true (family w) x (row.get i)) =
      ((LongBudget.Sample.ofPlan p (p.meshFans j)).packets w).fan x := by
  let F := atNode true (family w) x
  have read (l : List LaunchSpeeds.Front) :
      (l.map F).sum = StripSampling.selected {x} (LaunchSpeeds.stage l (family w)) := by
    induction l with
    | nil => simp [LaunchSpeeds.stage, StripSampling.selected, PrefixLink.CrossingGeometry.roster]
    | cons f l ih =>
      by_cases ha : f.wave.1 = family w <;> by_cases hx : (f.x : Circle) = x <;>
        simp [F, atNode, ColumnInitial.chart, ColumnInitial.piece, LaunchSpeeds.stage,
          StripSampling.selected, PrefixLink.CrossingGeometry.roster, ha, hx] at ih ⊢ <;> rw [ih]
      simp
  have rowEq : (∑ i : Fin row.length, F (row.get i)) = (row.map F).sum := by
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
      congrArg (fun l => (l.map F).sum) (List.ofFn_get row)
  let pieces := p.pieces j (p.η j) (family w)
  let one := fun y => if y = x then pieces y else []
  have select (A : Set Circle) (ha : A = {x}) :
      ((p.initialStage j (p.η j) (family w)).filter fun f => decide ((f.x : Circle) ∈ A)) =
        InitialFans.launch (p.grid j) one := by
    rw [Sampling.Plan.initialStage, InitialFans.launch, List.filter_flatMap, InitialFans.launch]
    refine List.flatMap_congr fun i _ => ?_
    by_cases eq : ((p.grid j).lift i : Circle) = x <;>
      simp [one, pieces, Crossings.packet, List.filter_map, Function.comp_def,
        Sampling.CircleMesh.node, ha, eq]
  rw [rowEq, read, h.first.stage, StripSampling.selected, select _ rfl,
    InitialFans.roster_launch, Finset.sum_eq_single_of_mem x hx]
  · rw [show one x = pieces x from ite_eq_left rfl]
    cases w <;> rfl
  intro y _ hy
  simp [one, hy]

/-- The entire signed mass at each original sampling node is the
multiset of initial occurrences there, with the physical family fixed. -/
theorem terminalFan (hb : 0 < b) (x : Circle) (hx : x ∈ (p.grid j).mesh.nodes) :
    (∑ f ∈ initialFronts (q.charts w), initialEntry w (q.strength w) x f) =
      ((LongBudget.Sample.ofPlan p (p.meshFans j)).packets w).fan x := by
  obtain ⟨row, h⟩ := (q.initialCell hb).initial_row
  exact (q.terminalEntries w h x).trans (q.physicalRowFan w h x hx)

private theorem positive_of_segment (f : AssignedStrips.Segment (q.charts w)) : 0 < b := by
  have pos : 0 < q.grid.size := (Nat.zero_le _).trans_lt (q.segment_level w f)
  have h := q.date_strictAntiOn (Nat.zero_le _) (le_refl q.grid.size) pos
  rwa [q.date_zero, date, Nat.sub_self, q.grid.first] at h

/-- If there is no initial cell the selection is empty and the entire
packet is available as the remainder. -/
theorem terminalFan_le (x : Circle) (hx : x ∈ (p.grid j).mesh.nodes) :
    (∑ f ∈ initialFronts (q.charts w), initialEntry w (q.strength w) x f) ≤
      ((LongBudget.Sample.ofPlan p (p.meshFans j)).packets w).fan x := by
  rcases (initialFronts (q.charts w)).eq_empty_or_nonempty with he | ⟨f, _⟩
  · rw [he, Finset.sum_empty]
    exact Multiset.zero_le _
  exact (q.terminalFan w (q.positive_of_segment w f) x hx).le

theorem terminalNode :
    ∀ f ∈ initialFronts (q.charts w), ColumnInitial.chart w f.foot.x ∈ (p.grid j).mesh.nodes := by
  intro f hf
  obtain ⟨row, h⟩ := (q.initialCell (q.positive_of_segment w f)).initial_row
  obtain ⟨e, he⟩ := q.terminalLaunch w h
  obtain ⟨i, hi⟩ := e.surjective ⟨f, hf⟩
  have loc := (he i).1
  rw [hi] at loc
  rw [show ColumnInitial.chart w f.foot.x = (row.get i.val).x from loc]
  exact InitialBoundary.sites_subset_sampleSet h.first true
    (show (row.get i.val).x ∈ InitialBoundary.sites true row from ⟨i.val, rfl⟩)

variable {T : Finset ↥(terminals (q.charts w))}

/-- All the terminal strips in the family draw from the very same
physical packets, even for the negatively oriented sound. -/
def terminalInitial (sep : TerminalApart T) :
    LongBudget.Initial ((LongBudget.Sample.ofPlan p (p.meshFans j)).packets w) T
      (initialNodePiece w) :=
  AssignedStrips.initialAllocation sep (q.terminalFan_le w)

theorem terminalInitial_take (sep : TerminalApart T) (P : ↥(terminals (q.charts w)))
    (x : Circle) :
    (q.terminalInitial w sep).take P x =
      ∑ f ∈ initialSection (q.charts w) P.val, initialEntry w (q.strength w) x f := rfl

theorem terminalInitial_strength (sep : TerminalApart T)
    (P : ↥(terminals (q.charts w))) :
    (q.terminalInitial w sep).strength P =
      ∑ f ∈ initialSection (q.charts w) P.val, |q.strength w f| :=
  AssignedStrips.initialAllocation_strength sep (q.terminalFan_le w) (q.terminalNode w) P

/-- The same initial value on either sampling mesh. Reflection only
changes the coordinates of the nodes and the two cut endpoints. -/
theorem terminalInitial_sample (flip : Bool) (sep : TerminalApart T) :
    let direct := if flip then !w else w
    let sample := WindowAssembly.sample flip p (p.meshFans j)
    ∃ first : LongBudget.Initial (sample.packets w) T (initialNodePiece direct),
      ∀ P, first.strength P = ∑ f ∈ initialSection (q.charts w) P.val, |q.strength w f| := by
  cases flip
  · exact ⟨q.terminalInitial w sep, q.terminalInitial_strength w sep⟩
  let sample := (LongBudget.Sample.ofPlan p (p.meshFans j)).reflected
  have reflect (x : Circle) : ColumnInitial.chart (!w) x = -ColumnInitial.chart w x := by
    cases w <;> simp [ColumnInitial.chart]
  have fan (x : Circle) (hx : x ∈ sample.mesh.nodes) :
      (∑ f ∈ initialFronts (q.charts w), initialEntry (!w) (q.strength w) x f) ≤
        (sample.packets w).fan x := by
    refine le_trans ?_ (q.terminalFan_le w (-x) (Sampling.Mesh.mem_reflected_nodes.mp hx))
    apply le_of_eq
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [initialEntry, reflect, neg_eq_iff_eq_neg]
  refine ⟨AssignedStrips.initialAllocation sep fan,
    AssignedStrips.initialAllocation_strength sep fan ?_⟩
  intro f hf
  apply (Sampling.Mesh.mem_reflected_nodes (p := (p.grid j).mesh)).mpr
  rw [reflect, neg_neg]
  exact q.terminalNode w f hf

end Cycle.Driver.End.Division

end PeriodicEuler
end
end
