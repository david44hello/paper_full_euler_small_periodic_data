-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSegments
public import PeriodicEuler.InitialLaunch
public import PeriodicEuler.CycleMass
public import PeriodicEuler.StripMoves

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open PrefixLink.CrossingGeometry (roster)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b : ℝ} (q : Division z a b) (w : Bool)

/-- Every segment reads a physical edge of the departure row. -/
theorem strength_ne (s : AssignedStrips.Segment (q.charts w)) : q.strength w s ≠ 0 := by
  have run := (q.cell (q.cellIndex w s)).f.depart.forget
  have row := Clock.tight run (d.script.safe d.scale run)
  exact LaunchSpeeds.strength_ne (row.edge (q.label_spec w s).1 (q.label_kind w s))

/-- The last backward level enumerates the live family labels of the first
forward cell. Counting labels first preserves repeated signed strengths. -/
private theorem initial_family (i : Fin q.grid.size) (hi : i.val = 0) :
    (StripMoves.initial (q.charts w)).map (q.strength w) =
      familyRoster (q.cell i).f.F (q.cell i).f.x.entries (PassageWindow.family w) := by
  have level (s : AssignedStrips.Segment (q.charts w)) :
      s ∈ StripMoves.initial (q.charts w) ↔ s.i.val = i.rev.val := by
    rw [StripMoves.initial, Multiset.mem_filter, and_iff_right (StripMoves.mem_segments s)]
    change s.i.val + 1 = (q.charts w).length ↔ _
    rw [Fin.val_rev]
    have len := q.length_charts w
    have pos := i.isLt
    omega
  have nd : (StripMoves.initial (q.charts w)).Nodup := by
    let _ := Fintype.ofFinite (AssignedStrips.Segment (q.charts w))
    exact Multiset.Nodup.filter _ Finset.univ.nodup
  have unique : ((StripMoves.initial (q.charts w)).map (q.label w)).Nodup := by
    refine Multiset.Nodup.map_on ?_ nd
    intro s hs t ht eq
    exact q.segment_ext w s (((level s).mp hs).trans ((level t).mp ht).symm) eq
  have labels : (StripMoves.initial (q.charts w)).map (q.label w) =
      ((q.cell i).f.F.labels.filter fun n =>
        ∃ σ, ((q.cell i).f.x.entries n).kind = some (PassageWindow.family w, σ)).val := by
    apply (Multiset.Nodup.ext unique (Finset.nodup _)).mpr
    intro n
    rw [Multiset.mem_map, Finset.mem_val, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have idx := (q.cellIndex_eq_iff w s i).mpr ((level s).mp hs)
      have live := (q.label_spec w s).1
      have kind := q.label_kind w s
      rw [idx] at live kind
      exact ⟨live, _, kind⟩
    rintro ⟨live, kind⟩
    obtain ⟨s, idx, lab, _⟩ := q.exists_segment w i live kind
    exact ⟨s, (level s).mpr idx, lab⟩
  have run := (q.cell i).f.depart.forget
  have row := Clock.tight run (d.script.safe d.scale run)
  rw [row.familyRoster_eq, ← labels, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro s hs
  exact q.strength_eq w s ((q.cellIndex_eq_iff w s i).mpr ((level s).mp hs)) rfl

/-- The signed initial strip multiset is the actual stage-zero roster
of the drawing in either orientation. -/
theorem initial_roster (q : Division z 0 b) (w : Bool) (hb : 0 < b) :
    (StripMoves.initial (q.charts w)).map (q.strength w) =
      roster (z.drawing.stage 0 (PassageWindow.family w)) := by
  obtain ⟨i, _, _⟩ := q.uppermost hb
  let first : Fin q.grid.size := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have start {l r : ℝ} (c : Cell z l r) (hl : l = 0) :
      familyRoster c.f.F c.f.x.entries (PassageWindow.family w) =
        roster (z.drawing.stage 0 (PassageWindow.family w)) := by
    subst l
    rw [c.initial_scene, c.initial_entries, show z.drawing.stage 0 = _ from z.tracks.start]
    exact Clock.initial_roster d.launched _
  exact (q.initial_family w first rfl).trans (start (q.cell first) q.grid.first)

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
