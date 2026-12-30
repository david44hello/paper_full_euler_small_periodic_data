-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassagePool
public import PeriodicEuler.PoolSuffix
public import PeriodicEuler.PoolFollow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Cycle.Driver.End
open InitialBoundary (orient)
open Backward (Cut Inside)
open AssignedStrips (lo hi)
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (small : m.J * b < 1 / 2)

open Cycle.Driver.End.Division
/-- Point-strip transport on a survey, with both clips made on the physical mesh. -/
theorem Cycle.Driver.End.Division.pool_point_local
    {ι : Type} {v : Dense.Run ι} {J : Finset ι} {c : ℝ}
    (family : ι → Bool) (shape : ι → Compete.End)
    (a : SourceSplit.Survey z.drawing ((z.physicalRun s).stage (s+b)).val c v J)
    (tag : ι) (A K C H : ℝ) (r : ι) (fam : family r = w)
    (good : (shape r).Good ((q.asPool start hb small).mesh w) 0)
    (pt : (shape r).a = (shape r).b) :
    (q.surveyScene s hb (q.asPool start hb small).mesh family shape a tag A K C H
      (fun _ => rfl)).Local r w := by
  refine Compete.Scene.Local.point_of_links
    (d := q.surveyScene s hb (q.asPool start hb small).mesh family shape a tag A K C H
      (fun _ => rfl)) (j := r) (f := w) fam good pt ?_
  intro x hx hlt hin g hout
  let i : z.PrefixIndex s b := ⟨x, hx⟩
  obtain ⟨clock, site⟩ := edit_stamp s a i
  obtain ⟨hl, hdate, _⟩ := q.pool_ds_node start hb small w good.last
  change a.r.time i < (shape r).b at hlt
  change ((q.packetBook s hb w).live i.val \
    (q.packetBook s hb w).live (i.val + 1)).Nonempty at hin
  change g ∈ (q.packetBook s hb w).live (i.val + 1) \
    (q.packetBook s hb w).live i.val at hout
  rw [q.packet_live s hb w] at hin hout
  have lt : (z.edit i).time < q.date (q.level (shape r).b) := by
    rw [hdate, ← clock]
    exact hlt
  change PeriodicLift.Link
    (((q.asPool start hb small).mesh w).ds (shape r).b)
    (Compete.Scene.anchor w (shape r).b
      (min (shape r).b (q.occTop s (family r) hb g),
        q.occPosition s (family r) hb g
          (min (shape r).b (q.occTop s (family r) hb g))))
    (Compete.Scene.anchor w (shape r).b
      (a.r.time i, Int.fract (z.drawing.site i)))
  rw [fam, clock, site, ← hdate, q.pool_ds_date start hb small w hl]
  exact q.occ_point_links s w hb (q.level (shape r).b) i lt hin g hout

end PeriodicEuler
end
end
