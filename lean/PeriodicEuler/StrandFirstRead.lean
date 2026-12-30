-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandAnchors
public import PeriodicEuler.StrandStart

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
set_option autoImplicit false

private theorem amount_subtype (row : List LaunchSpeeds.Front)
    (a : PrefixLink.CrossingGeometry.Family) (F : ℝ → ℝ) (keep : Fin row.length → Prop) :
    InitialBoundary.amount row a F keep =
      ∑ i : {i : Fin row.length // (row.get i).wave.1 = a},
        if keep i.val then F (row.get i.val).wave.2 else 0 := by
  let P := fun i : Fin row.length => (row.get i).wave.1 = a
  rw [InitialBoundary.amount, ← Finset.sum_subtype (p := P) (Finset.univ.filter P)
    (by simp) (fun i => if keep i then F (row.get i).wave.2 else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [InitialBoundary.term, P, ite_and]

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

/-- At stage zero the selected strands read the principal launch occurrences,
with their original signed strengths and multiplicities. -/
theorem strandFirstRead (row : List LaunchSpeeds.Front) (h : (q.initialCell hb.1.1).InitialRow row)
    (F : ℝ → ℝ) (I : Decay.Piece) :
    let a := q.strandBook s w hb
    let keep := fun j => PeriodicLift.keep (PeriodicLift.canonical (q.slabs w) 0 (a.anchor j)) I
    ∑ j ∈ (a.live 0).filter keep, F (a.strength j) =
      InitialBoundary.amount row (StripSampling.family w) F (fun i =>
        PeriodicLift.keep (PeriodicLift.canonical (q.slabs w) 0
          (q.initialNetAnchor hb.1.1 w row i)) I) := by
  let a := q.strandBook s w hb
  obtain ⟨e, he⟩ := q.strand_start w hb.1.1 row h
  have nd := (a.live 0).nodup
  rw [a.initial] at nd
  let T : Finset (AssignedStrips.Segment (q.charts w)) :=
    ⟨StripMoves.initial (q.charts w), Multiset.Nodup.of_map a.name nd⟩
  dsimp only
  rw [Finset.sum_filter, Finset.sum_eq_multiset_sum, a.initial, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum T, ← Finset.sum_coe_sort, amount_subtype]
  symm
  let matchRow : {i : Fin row.length // (row.get i).wave.1 = StripSampling.family w} ≃ ↥T := e
  apply Fintype.sum_equiv matchRow
  intro i
  obtain ⟨_, strength, link⟩ := he i
  have same := ((q.strandLink s hb w (e i).val).trans link.symm).same (q.lifted w) 0
  dsimp only [Function.comp_apply]
  rw [a.strength_name, ← strength, ← same]
  rfl

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
