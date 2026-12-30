-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.IntervalBand
public import PeriodicEuler.PoolReflect

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace UnitRuns.Full.EndPoint
open Localize
open Decay (Piece)
open FiniteStrips (Run Short Ends Apart Layout mapEnds)
open StripSampling (family)
open SelectedFrames (launchSample)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {line : LineInput G base}
    {fans : LineModels line.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool)

/-- Use the physical row indices and their original lifts at launch. The
direct side test is defined even at a transverse threshold. -/
private def launchRow : Run :=
  let side := p.division.initialSide p.ordinary.1.1 w p.row
  { p.draft w with
    right := fun _ => side
    waves := fun I _ => InitialBoundary.readout w p.row
      (fun i => PeriodicLift.keep (side i) I) }

private def launchIncidence :
    InitialBoundary.Incidence w p.row (p.division.initialCell p.ordinary.1.1).f.v
      (p.launchRow w) t (h.offFronts e w) where
  label := Fin.val
  distinct := Fin.val_injective
  endpoint x _ := by
    refine p.division.initial_endpoint p.ordinary.1.1 w p.launch ?_ (fun _ => rfl) x
    rw [Cycle.Driver.End.Division.curve, add_sub_cancel]
    rfl
  observed _ _ _ := rfl

/-- On principal occurrences the canonical anchor only reindexes the
integer copies. Thus the row test counts the actual stage-zero strands. -/
private theorem launchAmount (I : Piece) :
    InitialBoundary.amount p.row (family w) abs
      (fun i => i.val ∈ (p.launchRow w).fronts I t) = p.initialAmount w I := by
  rw [initialAmount, UnitInteractions.mass, Multiset.map_map]
  change _ = p.total w I 0 abs
  refine Eq.trans ?_ (p.division.strandFirstRead t p.ordinary w p.row p.launch abs I).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : (p.row.get i).wave.1 = family w
  · have same : i.val ∈ (p.launchRow w).fronts I t ↔
        PeriodicLift.keep (PeriodicLift.canonical (p.division.slabs w) 0
          (p.division.initialNetAnchor p.ordinary.1.1 w p.row i)) I := by
      change PeriodicLift.keep (p.division.initialSide p.ordinary.1.1 w p.row i) I ↔ _
      rw [PeriodicLift.canonical_keep]
      apply iff_of_eq
      refine congrArg (fun side => PeriodicLift.keep side I) ?_
      funext x
      change p.row[i.val].wave.1 = family w at ha
      rw [Cycle.Driver.End.Division.initialNetAnchor, Cycle.Driver.End.Division.initialSide,
        LaunchSpeeds.entry_eq i.isLt, ite_eq_left ha, ite_eq_left ha]
    simp only [InitialBoundary.term, same]
  simp only [InitialBoundary.term, ha, false_and, ite_false]

variable {ι : Type} {J : Finset ι} {I : ι → Piece}

/-- Jointly allocate the principal launch pieces in the strip's own
coordinates. A fan can contribute to multiple cuts through its node. -/
private theorem alignedShares (z : Bool) (layout : Layout (fun j : J => I j.val))
    (ends : ∀ j ∈ J, Ends (h.offFronts e (!z)) (I j)) :
    ∃ g : LongBudget.Initial ((launchSample h n z rfl).packets (!z)) J
        (fun j => mapEnds (p.curve (!z) t) (I j)),
      ∀ j, g.strength j = p.initialAmount (!z) (I j) := by
  let g := ColumnInitial.initial (p.launchIncidence (!z)).indexed
    (p.division.initialSide_antitone p.ordinary.1.1 (!z) p.row)
    (p.lift (!z) t) layout ends (family (!z)) _ (p.columnFan z (!z))
  refine ⟨g, fun j => (g.strength_eq j).trans ?_⟩
  rw [← p.launchAmount (!z)]
  exact ColumnInitial.take_sum (p.columnNode z) (family (!z))
    (fun i => i.val ∈ (p.launchRow (!z)).fronts (I j) t) abs

/-- Change the spatial chart while retaining the physical family and the
signed pieces. Going back to the unreflected sample uses the involution
on both the node set and each individual fan. -/
private theorem flipShares {cut : ι → Piece}
    (g : LongBudget.Initial ((launchSample h n (!w) rfl).packets w) J cut)
    (short : ∀ j ∈ J, Short (cut j)) :
    ∃ f : LongBudget.Initial ((launchSample h n w rfl).packets w) J
        (fun j => (-(cut j).2, -(cut j).1)),
      ∀ j, f.strength j = g.strength j := by
  cases w
  · let a := launchSample h n false rfl
    obtain ⟨f, hf⟩ := LongBudget.Initial.reflect_all a.reflected false g short
    have nodes : a.reflected.reflected.mesh.nodes = a.mesh.nodes := by
      change a.mesh.reflected.reflected.nodes = a.mesh.nodes
      ext x
      rw [Sampling.Mesh.mem_reflected_nodes, Sampling.Mesh.mem_reflected_nodes, neg_neg]
    refine ⟨⟨f.take, ?_, ?_⟩, fun j => ?_⟩
    · intro x hx
      have alloc := f.allocated x (by rw [nodes]; exact hx)
      change ∃ rest, (∑ j ∈ J, f.take j x) + rest = (a.packets false).fan (- -x) at alloc
      rw [neg_neg] at alloc
      exact alloc
    · intro j hj x hx
      exact f.location j hj x (by rw [nodes]; exact hx)
    · exact (Finset.sum_congr nodes.symm (fun _ _ => rfl)).trans (hf j)
  exact LongBudget.Initial.reflect_all (launchSample h n false rfl) true g short

/-- A simultaneous allocation on the requested sample. The physical
family stays fixed even when the two endpoints exchange places. -/
private theorem intervalAllocation (z : Bool) (layout : Layout (fun j : J => I j.val))
    (ends : ∀ j ∈ J, Ends (h.offFronts e w) (I j)) {ε : ℝ} (eq : ε = h.mesh.η n) :
    ∃ g : LongBudget.Initial ((launchSample h n z eq).packets w) J
        (fun j => columnPiece w (!z) (mapEnds (p.curve w t) (I j))),
      ∀ j, g.strength j = p.initialAmount w (I j) := by
  subst ε
  by_cases same : w = !z
  · subst w
    rw [show columnPiece (!z) (!z) = id from funext (columnPiece_self _)]
    exact p.alignedShares z layout ends
  have other : z = w := by
    cases w <;> cases z <;> first | rfl | exact (same rfl).elim
  subst z
  have aligned := p.alignedShares (!w) layout
  rw [Bool.not_not] at aligned
  obtain ⟨g, hg⟩ := aligned ends
  obtain ⟨f, hf⟩ := flipShares w (cut := fun j => mapEnds (p.curve w t) (I j)) g
    (fun j hj => (layout.map (p.lift w t)).short ⟨j,hj⟩)
  rw [show columnPiece w (!w) = (fun c => (-c.2, -c.1)) from funext fun _ => ite_eq_right same]
  exact ⟨f, fun j => (hf j).trans (hg j)⟩

/-- Initial sections of a disjoint family of interval strips, in either
sampling chart. All readings are local to J. -/
theorem intervalShares (v : Dense.Run ι) (J : Finset ι) (I : ι → Piece)
    (short : ∀ j ∈ J, Short (I j)) (ends : ∀ j ∈ J, Ends (h.offFronts e w) (I j))
    (apart : (J : Set ι).Pairwise fun i j => Apart (I i) (I j))
    (initial : ∀ j ∈ J, v.V j = p.initialAmount w (I j))
    (width : ∀ j ∈ J, v.D j = p.stripWidth w (I j))
    (z : Bool) (eq : v.ε = h.mesh.η n) :
    Nonempty (LongBudget.Sections v (launchSample h n z eq) J) := by
  have layout : Layout (fun j : J => I j.val) :=
    ⟨fun j => short j j.property, fun i j ne =>
      apart i.property j.property (fun he => ne (Subtype.ext he))⟩
  obtain ⟨g, hg⟩ := p.intervalAllocation w z layout ends eq
  have start := layout.map (p.lift w t)
  refine ⟨⟨w, fun j => columnPiece w (!z) (mapEnds (p.curve w t) (I j)), ?_, g, ?_,
    fun j hj => (initial j hj).trans (hg j).symm⟩⟩
  · intro i hi j hj ne
    exact columnPiece_apart _ _ (start.apart
      (show (⟨i,hi⟩ : J) ≠ ⟨j,hj⟩ from fun he => ne (congrArg Subtype.val he)))
  intro j hj
  rw [LongBudget.arc_length, LongBudget.right_eq (columnPiece_short _ _ (start.short ⟨j,hj⟩)),
    columnPiece_length, width j hj]
  simpa only [L, R, add_zero, mapEnds] using
    p.R_sub_L_le_stripWidth w (short j hj) (left_mem_Icc.mpr p.ordinary.1.1.le)

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
