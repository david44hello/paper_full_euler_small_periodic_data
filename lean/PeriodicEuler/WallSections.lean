-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallCharge
public import PeriodicEuler.PoolShare
public import PeriodicEuler.PoolReflect

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
open AssignedStrips (initialFronts shift_inside)
open Backward (Cut)
open UnitRuns.Full.EndPoint (columnPiece columnPiece_short columnPiece_apart columnPiece_length)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool) {E F : Compete.End}

local notation "D" => a.q.charts w
local notation "M" => a.mesh w

private def launchCut (E : Compete.End) : Decay.Piece :=
  ((E.left M w 0).x, (E.right M w 0).x)

private theorem launch_short (valid : a.Valid w E) :
    FiniteStrips.Short (a.launchCut w E) := by
  obtain ⟨lo, hi⟩ := valid.good.cone w 0
  refine ⟨(valid.good.ordered w 0).1, ?_⟩
  unfold launchCut
  dsimp only
  linarith only [lo, hi]

private def launchFronts (E : Compete.End) :=
  (initialFronts D).filter fun f => a.keep w E ((a.book w).name f)

/-- The upper knot is available for every selected launch segment since
the last tip lies at a positive mesh time. -/
private theorem launch_top (valid : a.Valid w E) {f : AssignedStrips.Segment D}
    (hf : f ∈ a.launchFronts w E) :
    a.q.date f.foot.level = 0 ∧ a.q.date f.top.level ≤ E.b ∧ a.covers w E f := by
  obtain ⟨first, keep⟩ := Finset.mem_filter.mp hf
  have level : f.foot.level = (D).length := (Finset.mem_filter.mp first).2
  have zero : a.q.date f.foot.level = 0 := by
    rw [level, a.q.length_charts, Division.date, Nat.sub_self, a.q.grid.first]
  have pos := ((a.q.pool_node_iff a.start a.hb a.small w).mp valid.good.last).1.1
  obtain ⟨top, iff⟩ := a.keep_iff w valid f (zero.trans_lt pos)
  exact ⟨zero, top, iff.mp keep⟩

private theorem unshift_inside {L R : Cut} {x : ℝ} {k : ℤ} (h : Backward.Inside L R (x + k)) :
    Backward.Inside (AssignedStrips.shift L (-k)) (AssignedStrips.shift R (-k)) x := by
  simpa only [Int.cast_neg, add_neg_cancel_right] using (shift_inside L R (x + k) (-k)).mpr h

/-- Compare both tests on the same segment before projecting its foot
to a fan node, where distinct segments can coincide. -/
private theorem launch_disjoint (he : a.Valid w E) (hf : a.Valid w F)
    (sep : ∀ k r : ℤ, Compete.End.Apart M w E F k r) :
    Disjoint (a.launchFronts w E) (a.launchFronts w F) := by
  refine Finset.disjoint_left.mpr fun f h₁ h₂ => ?_
  obtain ⟨_, te, ce⟩ := a.launch_top w he h₁
  obtain ⟨_, tf, cf⟩ := a.launch_top w hf h₂
  obtain ⟨k, hk⟩ := (a.mem_site w _ _ _).mp ce
  obtain ⟨r, hr⟩ := (a.mem_site w _ _ _).mp cf
  exact (sep (-k) (-r)).exclude te tf (unshift_inside hk) (unshift_inside hr)

private theorem launch_location (valid : a.Valid w E) {f : AssignedStrips.Segment D}
    (hf : f ∈ a.launchFronts w E) :
    ∃ y ∈ Icc (columnPiece w true (a.launchCut w E)).1 (columnPiece w true (a.launchCut w E)).2,
      (y : Circle) = ColumnInitial.chart w f.foot.x := by
  obtain ⟨zero, top, cover⟩ := a.launch_top w valid hf
  obtain ⟨k, hk⟩ := a.closed w valid f top cover
  rw [zero] at hk
  have proj : (↑(f.foot.x + k) : Circle) = f.foot.x :=
    (InitialBoundary.project_iff true f.foot.x _).mpr ⟨k, rfl⟩
  cases w
  · exact ⟨-_, ⟨neg_le_neg hk.2, neg_le_neg hk.1⟩,
      (AddCircle.coe_neg (1 : ℝ)).trans (congrArg Neg.neg proj)⟩
  exact ⟨_, hk, proj⟩

variable {ι : Type}

private theorem launch_allocation (J : Finset ι) (shape : ι → Compete.End)
    (valid : ∀ i ∈ J, a.Valid w (shape i))
    (apart : ∀ i ∈ J, ∀ l ∈ J, i ≠ l → ∀ k r : ℤ,
      Compete.End.Apart M w (shape i) (shape l) k r)
    (flip : Bool) {ε : ℝ} (eq : ε = p.η j) :
    ∃ g : LongBudget.Initial
        ((eq.symm ▸ WindowAssembly.sample flip p (p.meshFans j) : LongBudget.Sample ε).packets w)
        J (fun i => columnPiece w (!flip) (a.launchCut w (shape i))),
      ∀ i, g.strength i = a.initial w (shape i) := by
  subst ε
  let I := fun i => columnPiece w true (a.launchCut w (shape i))
  let take := fun i => a.launchFronts w (shape i)
  have short : ∀ i ∈ J, FiniteStrips.Short (I i) :=
    fun i hi => columnPiece_short w true (a.launch_short w (valid i hi))
  have sep : (J : Set ι).PairwiseDisjoint take := by
    intro i hi l hl ne
    exact a.launch_disjoint w (valid i hi) (valid l hl) (apart i hi l hl ne)
  obtain ⟨g, hg⟩ := a.q.pool_share w J I take (fun _ => Finset.filter_subset _ _) sep short
    (fun i hi _ hf => a.launch_location w (valid i hi) hf)
  have read (i : ι) : g.strength i = a.initial w (shape i) :=
    (hg i).trans (a.q.pool_launch a.s w a.hb (a.keep w (shape i))).symm
  cases flip
  · exact ⟨g, read⟩
  obtain ⟨h, hh⟩ := LongBudget.Initial.reflect_all
    (LongBudget.Sample.ofPlan p (p.meshFans j)) w g short
  have rev : (fun i => columnPiece w (!true) (a.launchCut w (shape i))) =
      (fun i => (-(I i).2, -(I i).1)) := by
    funext i
    cases w <;> simp [I, columnPiece]
  rw [rev]
  exact ⟨h, fun i => (hh i).trans (read i)⟩

/-- Allocate the pooled launch roster on either sampling chart. Only the
selected indices need valid ends, separation, and the two readings. -/
theorem wallSections (v : Dense.Run ι) (eq : v.ε = p.η j) (J : Finset ι)
    (shape : ι → Compete.End) (valid : ∀ i ∈ J, a.Valid w (shape i))
    (apart : ∀ i ∈ J, ∀ l ∈ J, i ≠ l → ∀ k r : ℤ,
      Compete.End.Apart M w (shape i) (shape l) k r)
    (width : ∀ i ∈ J, v.D i = a.width w (shape i))
    (first : ∀ i ∈ J, v.V i = a.initial w (shape i)) (flip : Bool) :
    Nonempty (LongBudget.Sections v
      (eq.symm ▸ WindowAssembly.sample flip p (p.meshFans j) : LongBudget.Sample v.ε) J) := by
  obtain ⟨g, hg⟩ := a.launch_allocation w J shape valid apart flip eq
  refine ⟨⟨w, fun i => columnPiece w (!flip) (a.launchCut w (shape i)), ?_, g, ?_,
    fun i hi => (first i hi).trans (hg i).symm⟩⟩
  · intro i hi l hl ne
    have start (i) (hi : i ∈ J) := (valid i hi).good.start.trans (valid i hi).good.order
    exact columnPiece_apart w (!flip)
      (Compete.End.Apart.intervals (apart i hi l hl ne) (start i hi) (start l hl))
  intro i hi
  have h := valid i hi
  rw [LongBudget.arc_length, LongBudget.right_eq (columnPiece_short w (!flip) (a.launch_short w h)),
    columnPiece_length, width i hi]
  exact a.band_wide w h 0 (left_mem_Icc.mpr (h.good.start.trans h.good.order))

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
