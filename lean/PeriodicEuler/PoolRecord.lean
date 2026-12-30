-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Cycle.Driver.End
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ}

open Crossings PrefixLink.CrossingGeometry

private theorem pool_family_iff (w : Bool) (f : Family) :
    (if w then f else f.mirror) = .fast ↔ f = StripSampling.family w := by
  cases w <;> cases f <;> simp [Family.mirror, StripSampling.family]

private theorem pool_moving (w : Bool) :
    StripSampling.family w = .fast ∨ StripSampling.family w = .slow := by
  cases w <;> simp [StripSampling.family]

private theorem pool_stage_le (z : d.End) (s b : ℝ) :
    ((z.physicalRun s).stage (s+b)).val ≤ z.data.size :=
  Nat.le_of_lt_succ ((z.physicalRun s).stage (s+b)).isLt

private theorem pool_labels (z : d.End) (i : ℕ) (hi : i < z.data.size) :
    z.drawing.Labels i := by
  have recd := z.tracks.log.record i hi
  have mesh := z.tracks.log.mesh
  change z.tracks.diagram.Labels i
  exact recd.labels mesh

private theorem pool_output (z : d.End) (i : ℕ) (hi : i < z.data.size) :
    z.drawing.output i (z.drawing.primary i) =
      UnitInteractions.front (z.drawing.event i).u ∧
    z.drawing.output i (z.drawing.secondary i) =
      InitialFans.outgoing d.A.ε |(z.drawing.event i).z| (z.drawing.event i).v := by
  have recd := z.tracks.log.record i hi
  exact ⟨recd.primary, recd.secondary⟩

private theorem pool_io (z : d.End) (s b : ℝ) (w : Bool) (i : ℕ)
    (_hi : i < ((z.physicalRun s).stage (s+b)).val) :
    (z.slabDiagram s b w 0).input i .fast =
      z.drawing.input i (StripSampling.family w) ∧
    (z.slabDiagram s b w 0).output i .fast =
      z.drawing.output i (StripSampling.family w) := by
  cases w <;> simp only [slabDiagram,Bool.false_eq_true,ite_false,ite_true,
    Diagram.mirror_input,Diagram.mirror_output,Diagram.truncate_input,Diagram.truncate_output,
    Family.mirror,StripSampling.family,and_self]

private theorem pool_packets (q : z.Division 0 b) (s : ℝ)
    (w : Bool) (hb : z.OrdinaryTime b) (i : ℕ)
    (hi : i < ((z.physicalRun s).stage (s+b)).val) :
    let a := q.strandBook s w hb
    ((a.live i \ a.live (i+1)).val.map a.strength) =
      z.drawing.input i (StripSampling.family w) ∧
    ((a.live (i+1) \ a.live i).val.map a.strength) =
      z.drawing.output i (StripSampling.family w) := by
  have packets := q.strandPackets s hb w 0 ⟨i,hi⟩
  have io := pool_io z s b w i hi
  exact ⟨packets.1.trans io.1, packets.2.trans io.2⟩

private theorem pool_record_oriented (q : z.Division 0 b) (s : ℝ)
    (w : Bool) (hb : z.OrdinaryTime b) :
    let a := q.strandBook s w hb
    ∃ book : StripIncidence.Record z.drawing ((z.physicalRun s).stage (s+b)).val,
      (if w then book.family else book.family.mirror) = .fast ∧
      book.live = a.live ∧ book.σ = a.strength ∧
      book.side = (fun j => PeriodicLift.canonical (q.slabs w) 0 (a.anchor j)) := by
  let a := q.strandBook s w hb
  have last := pool_stage_le z s b
  have moving := pool_moving w
  have positive : 0 < d.A.ε := z.tracks.log.mesh
  have labels (i : ℕ) (hi : i < ((z.physicalRun s).stage (s+b)).val) :=
    pool_labels z i (hi.trans_le last)
  have output (i : ℕ) (hi : i < ((z.physicalRun s).stage (s+b)).val) :=
    pool_output z i (hi.trans_le last)
  have arrives (i : ℕ) (hi : i < ((z.physicalRun s).stage (s+b)).val) :=
    (pool_packets q s w hb i hi).1
  have leaves (i : ℕ) (hi : i < ((z.physicalRun s).stage (s+b)).val) :=
    (pool_packets q s w hb i hi).2
  refine ⟨PeriodicLift.record (q.lifted w) (q.strandSites s hb w)
    0 (StripSampling.family w) moving d.A.ε positive labels output
    a.strength arrives leaves, ?_⟩
  exact ⟨(pool_family_iff w _).mpr rfl, rfl, rfl, rfl⟩

/-- A record in the original physical diagram with the chosen family. -/
theorem Cycle.Driver.End.Division.pool_record (q : z.Division 0 b) (s : ℝ)
    (w : Bool) (hb : z.OrdinaryTime b) :
    let a := q.strandBook s w hb
    ∃ book : StripIncidence.Record z.drawing ((z.physicalRun s).stage (s+b)).val,
      book.family = StripSampling.family w ∧ book.live = a.live ∧ book.σ = a.strength ∧
      book.side = (fun j => PeriodicLift.canonical (q.slabs w) 0 (a.anchor j)) := by
  obtain ⟨book, hf, hl, hσ, hs⟩ := pool_record_oriented q s w hb
  exact ⟨book, (pool_family_iff w book.family).mp hf, hl, hσ, hs⟩

end PeriodicEuler
end
end
