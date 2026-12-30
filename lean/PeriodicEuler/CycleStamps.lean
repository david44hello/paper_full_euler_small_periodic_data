-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRay
public import PeriodicEuler.CycleProjection

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry TransverseGeneration Ticket

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {x : Memory} {F : Scene ℕ} {s : Pending} {t v C : ℝ} {i n : ℕ}
    {st : ℕ → Family → List Crossings.Front} {tr : ℕ → Family → List Crossings.Track}
    {b : Finiteness.Book} {marks : Marks}

/-- Index the mixed subsequence in processing order. Only indices in this
subsequence are used, including in the last, possibly incomplete, flight. -/
def Ticket.stamp (x : Memory) (D : Diagram) (i : ℕ) : TurnCount.Stamp :=
  if hi : i < (mixed x).length then rayStamp x (mixed x)[i] D else ⟨0,0⟩

theorem Ticket.stamp_eq (D : Diagram) (hi : i < (mixed x).length) :
    stamp x D i = rayStamp x (mixed x)[i] D := by
  rw [stamp, dite_eq_left hi]

namespace Clock

variable (p : A.tracker.Prefix 1 n t x F s)
local notation "D" => Tape.diagram (tape p) st tr

/-- The prefix clock is a valid end time even with no physical edits. -/
theorem mixed_horizon (hi : i ≤ x.size) : (D).time i ≤ t := by
  cases i with
  | zero => exact (p.clock zero_le_one).1
  | succ j =>
    have hj : j < x.size := hi
    rw [(tape p).time hj]
    exact (prefix_history p).past _ (List.mem_filter.mp (List.getElem_mem hj)).1

variable (init : A.NoResidual) (hm : b.m = (mixed x).length)
    (tags : ∀ i, ∀ hi : i < (mixed x).length, (b.mixed i).1 = mixedTag x (mixed x)[i])

include init hm tags

/-- The indexed observation lies on the uniquely inherited ray. Its point
is the ticket's own spacetime point, also for zero offsets. -/
theorem mixed_stamp (hi : i < b.m) :
    let z := stamp x D i
    (b.mixed i).1 < z.row ∧ z.row ≤ x.size ∧ z.fits (TurnCount.span D x.size t) ∧
      TurnCount.mixedPoint D A.c (b.mixed i).1 z = ((mixed x)[i]'(hi.trans_le hm.le)).point ∧
      MixedLoad.Clear D A.c (b.mixed i).1 z := by
  have h := hi.trans_le hm.le
  rw [stamp_eq D h, tags i h]
  exact mixed_ray p init (List.getElem_mem h) st tr

theorem mixed_clear (i : ℕ) (hi : i < b.m) :
    MixedLoad.Clear D A.c (b.mixed i).1 (stamp x D i) :=
  (mixed_stamp p init hm tags hi (st := st) (tr := tr)).2.2.2.2

/-- Different mixed tickets can have the same time, but the filtered
history still separates their spacetime points. -/
theorem mixed_distinct (i : ℕ) (hi : i < b.m) (j : ℕ) (hj : j < b.m)
    (same : TurnCount.mixedPoint D A.c (b.mixed i).1 (stamp x D i) =
      TurnCount.mixedPoint D A.c (b.mixed j).1 (stamp x D j)) : i = j := by
  rw [(mixed_stamp p init hm tags hi).2.2.2.1, (mixed_stamp p init hm tags hj).2.2.2.1] at same
  have ord : (mixed x).Pairwise Ordered := (prefix_history p).order.filter _
  have ordered := List.pairwise_iff_getElem.mp ord
  exact le_antisymm
    (le_of_not_gt fun h => (ordered j i (hj.trans_le hm.le) (hi.trans_le hm.le) h).2 same.symm)
    (le_of_not_gt fun h => (ordered i j (hi.trans_le hm.le) (hj.trans_le hm.le) h).2 same)

/-- A marked partner at the local offset and individual relative motion
suffice for mixed counting up to the actual time of this prefix. -/
theorem mixed_stamps (hn : b.n = x.size)
    (partner : ∀ i, ∀ hi : i < (mixed x).length,
      let e := (mixed x)[i]
      let z := stamp x D i
      ∃ u, ((b.mixed i).2,u) ∈ marks.row z.row ∧
        e.before.site e.pair.2 0 = Int.fract (u.x z.offset))
    (motion : ∀ k ≤ b.n, ∀ z ∈ marks.row k,
      Crossings.Relative v C (TurnCount.span D b.n t k) (fun a => z.2.x a - A.c * a)) :
    TurnCount.Mixed D b marks (stamp x D) t A.c v C := by
  have obs (i : ℕ) (hi : i < b.m) := mixed_stamp p init hm tags hi (st := st) (tr := tr)
  refine ⟨(p.clock zero_le_one).2, fun i hi => (obs i hi).1, ?_, ?_, ?_,
    mixed_distinct p init hm tags, motion⟩
  · intro i hi
    rw [hn]
    exact (obs i hi).2.1
  · intro i hi
    rw [hn]
    exact (obs i hi).2.2.1
  intro i hi
  have h := hi.trans_le hm.le
  obtain ⟨u, label, pos⟩ := partner i h
  have mem := List.getElem_mem h
  rw [tags i h]
  apply (mixed_origin p init mem).hit (tape p) mem _ label pos
  rw [stamp_eq D h]
  exact rayStamp_time _ _ _

variable {q : PhysicalEvents.Box m} {a : SimpleFront.Box q} {c : MixedFront.Box a}
    {w : MixedFront.Track c} {f : ℕ}
    (index : ℕ → ℕ) (valid : ∀ j < w.last, index j < b.m)
    (birth : ∀ j < w.last, (b.mixed (index j)).1 = f)
    (wave : ∀ j < w.last, w.wave j =
      (marks.family (b.mixed (index j)).2,
       (TurnCount.track marks (b.mixed (index j)).2
         (stamp x ((tape p).diagram st tr) (index j)).row).σ))
    (once : ∀ j < w.last, ∀ k < w.last, index j = index k → j = k)

/-- Keep the assigned indices and waves. Clearance follows at each visit
by reading the birth index of its ticket. -/
def mixedVisits : MixedLoad.Visits D b marks (stamp x D) A.c f w where
  index := index
  valid := valid
  birth := birth
  wave := wave
  once := once
  clear j hj := by
    rw [← birth j hj]
    exact mixed_clear p init hm tags _ (valid j hj)

include valid birth wave once in
theorem mixed_visits :
    ∃ visits : MixedLoad.Visits D b marks (stamp x D) A.c f w, visits.index = index :=
  ⟨mixedVisits p init hm tags index valid birth wave once, rfl⟩

end Clock
end Cycle
end PeriodicEuler
end
end
