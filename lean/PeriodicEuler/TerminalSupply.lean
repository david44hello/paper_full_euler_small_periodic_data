-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TerminalAccounting
public import PeriodicEuler.SlabDate

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Run Index terminals initialSection TerminalLabels)
open StripProduct (Supply)
open Cycle.SlabMoves
set_option autoImplicit false

namespace Cycle.Driver.End.Division

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)
    (C : ℝ)

abbrev restricted (t : StripProduct.Tracks (q.charts w)) (P : Index (q.charts w)) :=
  StripProduct.restrict (z.slabDiagram s b w C) t (q.joins w) (q.strength w) P

/-- Only the marked moving list is restricted. All incidences are
tested on the explicit segment fibers at the physical ticket. -/
structure Routes (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool) (C : ℝ) where
  tracks : StripProduct.Tracks (q.charts w)
  mark : StripProduct.Marking (z.slabDiagram s b w C) ((z.physicalRun s).stage (s+b)).val (q.strength w) tracks
  carries : ∀ k, q.Carries s hb w k tracks
  first : ∀ P, PrefixLink.CrossingGeometry.roster ((q.restricted s w C tracks P).stage 0 .fast) =
    StripMoves.firstTrace (q.joins w) (q.strength w) P
  inOut : ∀ P, ∀ i : z.PrefixIndex s b, i.val < q.stop s w P →
    let X := q.point w (z.edit i)
    let D := q.restricted s w C tracks P
    D.input i .fast = (StripMoves.restrict (q.joins w) P (incoming (q.charts w) X)).map
      (q.strength w) ∧
    D.output i .fast = (StripMoves.restrict (q.joins w) P (outgoing (q.charts w) X)).map
      (q.strength w)

def terminalMass (P : AssignedStrips.Point) :=
  (∑ f ∈ initialSection (q.charts w) P, |q.strength w f|) +
    (q.portion s hb w P).source ((z.physicalRun s).stage (s+b)).val

namespace Routes
variable {q s hb w C} (r : Routes q s hb w C)

theorem supply (P : Index (q.charts w))
    (lay : (z.slabDiagram s b w C).Layout ((z.physicalRun s).stage (s+b)).val) :
    Supply (q.restricted s w C r.tracks P) (q.stop s w P) (q.terminalMass s hb w P.val) := by
  refine Supply.of_packets (q.portion s hb w P.val) (r.mark.layout lay (q.joins w) P)
    (q.stop_le s w P) ?_ ?_
  · intro i hi
    let a : z.PrefixIndex s b := ⟨i,hi.trans_le (q.stop_le s w P)⟩
    have earlier : (z.edit a).time < q.date P.val.level :=
      (q.stamp s hb w a).symm.trans_lt ((q.before_stop s w P a).mp hi)
    have ne : q.point w (z.edit a) ≠ P.val := by
      intro eq
      have same := q.date_edit s hb w a
      rw [eq] at same
      exact earlier.ne same.symm
    rw [q.vertex s hb w a,q.cut_chosen s hb w a _ ne,
      TerminalCharge.Site.inputs _ P (q.joins w),TerminalCharge.Site.outputs _ P (q.joins w)]
    exact r.inOut P a hi
  rw [terminalMass,← PrefixLink.CrossingGeometry.mass_roster,r.first]
  have eq := StripLoad.first (q.joins w) P (q.strength w)
  rw [← eq]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (q.stop_le s w P)) (fun i _ _ => Charge.Strip.q_nonneg _ _))

end Routes
end Cycle.Driver.End.Division

end PeriodicEuler
end
end
