-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandSheet

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open AssignedStrips (Run Point Joins Index)
open Cycle.SlabMoves
open StripMoves (segments)
open Strands.Book
open StripProduct (Mark stamp stamps)
open PrefixLink.CrossingGeometry
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ}

private theorem sheet_packet_list (σ : AssignedStrips.Segment D → ℝ)
    (h : Joins D) (P : Index D) (T x : ℝ) (l : List (Mark D)) :
    localSigns x ((l.filter (StripProduct.keep h P)).map (StripProduct.frame σ T)) =
      ((((l.map (stamp T)).filter (fun m => decide (m.2 = Int.fract x))).filter
        (fun m => decide (AssignedStrips.owner h m.1 = P))).map (fun m => σ m.1)) := by
  unfold localSigns
  induction l with
  | nil => rfl
  | cons f l ih =>
    have ho : decide (AssignedStrips.owner h (stamp T f).1 = P) =
        StripProduct.keep h P f := rfl
    have hs : atSite x (StripProduct.frame σ T f) =
        decide ((stamp T f).2 = Int.fract x) := rfl
    have hw : (StripProduct.frame σ T f).σ = σ (stamp T f).1 := rfl
    cases hk : StripProduct.keep h P f <;>
      cases hx : decide ((stamp T f).2 = Int.fract x) <;>
      simp only [List.filter_cons, List.map_cons, ho, hs, hw, hk, hx,
        Bool.false_eq_true, ↓reduceIte, ih]

private theorem sheet_packet_last (a : Strands.Book σ n)
    (h : Joins D) (P : Index D)
    (A : Multiset (AssignedStrips.Segment D)) (y : AssignedStrips.Segment D → ℝ) :
    ((A.map (fun f => (a.last f, y f))).filter
      (fun m => AssignedStrips.owner h m.1 = P)).map (fun m => σ m.1) =
      (StripMoves.restrict h P A).map σ := by
  unfold StripMoves.restrict
  refine Multiset.induction_on A ?_ ?_
  · rfl
  · intro f s ih
    by_cases hf : AssignedStrips.owner h f = P
    · simp only [Multiset.map_cons, Multiset.filter_cons, a.owner_last,
        ite_eq_left hf, Multiset.map_add, Multiset.map_singleton, a.strength_last, ih]
    · simp only [Multiset.map_cons, Multiset.filter_cons, a.owner_last,
        ite_eq_right hf, zero_add, ih]

/-- Reading the restricted roster from the stamps at a single site. -/
theorem StripProduct.sheet_packet (σ : AssignedStrips.Segment D → ℝ) (a : Strands.Book σ n)
    (h : Joins D) (P : Index D) (T x : ℝ) (l : List (Mark D))
    (A : Multiset (AssignedStrips.Segment D)) (y : AssignedStrips.Segment D → ℝ)
    (eq : ((stamps T l).filter (fun m => m.2 = Int.fract x)) =
      A.map (fun f => (a.last f, y f))) :
    (↑(localSigns x ((l.filter (StripProduct.keep h P)).map (StripProduct.frame σ T))) : Multiset ℝ) =
      (StripMoves.restrict h P A).map σ := by
  calc
    _ = (((stamps T l).filter (fun m => m.2 = Int.fract x)).filter
          (fun m => AssignedStrips.owner h m.1 = P)).map (fun m => σ m.1) :=
      congrArg (fun u : List ℝ => (u : Multiset ℝ)) (sheet_packet_list σ h P T x l)
    _ = _ := by
      rw [eq]
      exact sheet_packet_last a h P A y

end PeriodicEuler
end
end
