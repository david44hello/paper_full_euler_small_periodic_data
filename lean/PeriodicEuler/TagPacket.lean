-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagRows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle PeriodicEuler.Cycle.TagRows FreeFlight PrefixLink.CrossingGeometry
open Finiteness TransverseGeneration Crossings
open scoped Classical

theorem Cycle.TagRows.packet_eq (l : List Lane) (x T : ℝ) :
    TagRows.packet x (sample T l) = BornTags.History.packetAt x T l ∧
    TagRows.measure (sample T l) = BornTags.History.signedRow l := by
  constructor
  · simp only [TagRows.packet, TagRows.measure, TagRows.sample,
      BornTags.History.packetAt, BornTags.History.signedRow,
      List.filter_map, List.map_map, Function.comp_def,
      atSite, Front.rep, snapshot, Int.fract_fract]
    rfl
  · simp only [TagRows.measure, TagRows.sample, BornTags.History.signedRow,
      List.map_map, Function.comp_def, Front.rep, snapshot]

end PeriodicEuler
end
end
