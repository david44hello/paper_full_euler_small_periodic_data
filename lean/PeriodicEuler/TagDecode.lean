-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagPlan
public import PeriodicEuler.TagPacket
public import PeriodicEuler.TagAlign

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open PrefixLink.CrossingGeometry Crossings BornTags.History

namespace TagRows

private theorem project_sample (q : Marking) (i : ℕ) (k : Family) (T : ℝ) :
    project (sample T (q.row i)) q.family k =
      ((q.paths i k).map (snapshot T)).map Front.rep := by
  simp only [project, sample, Marking.paths, List.filter_map, List.map_map, Function.comp_def]

/-- Inserting the marked paths leaves the event list unchanged. The allocator
uses only the initial roster, and generation then uses the same parents. -/
private theorem decode_sites {d : Diagram} {q : Marking} {ε : ℝ} {n : ℕ}
    (first : signedRow (q.row 0) = firstRow d)
    (sites : ∀ i < n, onSite d q ε i) :
    (sequential {d with paths := q.paths} ε (fun i => signedRow (q.row i)) q.parents).Sites
      q.row n := by
  let D := {d with paths := q.paths}
  let h := sequential D ε (fun i => signedRow (q.row i)) q.parents
  let old := sequential d ε (fun _ => firstRow d) q.parents
  have count (i : ℕ) : pointer D ε (signedRow (q.row 0)) i = pointer d ε (firstRow d) i := by
    rw [first]
    induction i with
    | zero => rfl
    | succ i ih => rw [pointer, pointer, ih]
  have labels (i : ℕ) : h.tags i = old.tags i := by
    simp only [h, old, sequential, count]
  have generations (i : ℕ) : h.gen i = old.gen i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [BornTags.History.gen, BornTags.History.gen, labels, ih]
      rfl
  refine ⟨fun _ _ => rfl, fun i hi => aligned (sites i hi).1, ?_, ?_⟩
  · intro i hi
    change packetAt (d.site i) (d.dt i) (q.row i) = (h.tags i).incoming (d.event i)
    rw [← (packet_eq _ _ _).1, labels]
    exact (sites i hi).2.1
  · intro i hi
    change packetAt (d.site i) 0 (q.row (i+1)) = (h.tags i).outgoing (h.gen i) ε (d.event i)
    rw [← (packet_eq _ _ _).1, labels, generations]
    exact (sites i hi).2.2

private theorem Band.relative_bounds (b : Band) {c C : ℝ}
    (low : b.J + b.v ≤ c) (high : c + b.J ≤ C) (k : Family) :
    b.v ≤ c - b.hi k ∧ c - b.lo k ≤ C := by
  cases k <;> simp only [Band.lo, Band.hi] <;> constructor <;>
    linarith only [low, high, b.pos, b.cap]

private theorem row_motion {q : Marking} {d : Diagram} {i N : ℕ} {b : Band} {C : ℝ}
    (paths : d.paths = q.paths) (bound : Bound b q.family N (d.dt i) (q.row i))
    (cap : b.J + b.J ≤ C) : d.Motion b.v C i := by
  have moves (k : Family) (f : Track) (hf : f ∈ d.paths i k) :
      Diagram.Moves (b.lo k) (b.hi k) (d.dt i) f := by
    rw [paths, Marking.paths] at hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    obtain ⟨mem, fam⟩ := List.mem_filter.mp ha
    rw [← of_decide_eq_true fam]
    exact bound.moves a mem
  have nonneg := b.pos.le.trans b.cap
  refine Diagram.Motion.of_velocities b.pos.le nonneg nonneg cap (moves .fast) ?_ (moves .slow)
  intro f hf s hs
  rcases hs.1.eq_or_lt with h | h
  · rw [h]
  have fixed : Diagram.Moves 0 0 (d.dt i) f := moves .contact f hf
  have eq := fixed.speed 0 s le_rfl h hs.2
  linarith only [eq]

namespace Scheme
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {A : Clock m} {z : Memory} {plan : Sampling.Plan m.F u} {j : ℕ} {D Δ t : ℝ}
    {g : Scheme A z} {q : Marking}

/-- Decode the completed tables on the same reel, including mixed encounters
in its last, possibly partial, flight. -/
theorem Tables.reads (h : g.Tables q z t) (init : g.init = plan.initialStage j A.ε)
    (w : Allowance A plan j D Δ) (low : g.band.J + g.band.v ≤ A.c)
    (high : A.c + g.band.J ≤ w.C) : q.Reads g.reel w t := by
  have first : signedRow (q.row 0) = firstRow g.d :=
    (packet_eq (q.row 0) 0 0).2.symm.trans h.initial
  constructor
  · rw [← init]
    constructor
    · intro i hi k
      have launch := h.launch i hi.le k
      rw [project_sample] at launch
      exact launch
    · intro i hi k
      have arrive := h.arrive i hi hi k
      rw [project_sample] at arrive
      exact arrive
  · rw [Marking.diagram, ← init]
    exact first
  · rw [Marking.diagram, ← init]
    exact decode_sites first h.sites
  · intro i hi _
    have bound := h.bound i hi.le
    rw [TurnCount.span, ite_eq_right hi.ne] at bound
    refine ⟨g.band.v, g.band.pos, row_motion (q := q) rfl bound ?_⟩
    linarith only [low, high, g.band.pos]
  · refine ⟨g.band.v, g.band.pos, ?_⟩
    intro i hi a ha
    have limits := g.band.relative_bounds low high (q.family a.1)
    exact TurnCount.relative_of_moves ((h.bound i hi).moves a ha) limits.1 limits.2
  · intro i hi
    dsimp only
    rw [Ticket.stamp_eq _ hi]
    obtain ⟨a, ha, partner, site, kind⟩ := h.mixed i hi
    obtain ⟨⟨n, f⟩, mem, rfl⟩ := List.mem_map.mp ha
    change n = q.partner i at partner
    subst n
    exact ⟨f, mem, site, kind⟩

end Scheme
end TagRows
end Cycle

end PeriodicEuler
end
end
