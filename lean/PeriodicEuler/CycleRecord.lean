-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleSlice

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry

variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {x : Memory} {F : Scene ℕ} {n i j : ℕ} {t : ℝ} {s : Pending}

/-- The two lists and every collision time are fixed by the log, including
at a prefix ending in the middle of a simultaneous group. -/
structure Tape (A : Clock m) (x : Memory) : Prop where
  valid : ∀ e ∈ x.log, e.Valid A
  order : x.log.Pairwise Ticket.Ordered

theorem Clock.tape (p : A.tracker.Prefix 1 n t x F s) : Tape A x :=
  ⟨(prefix_history p).valid,(prefix_history p).order⟩

abbrev Memory.size (x : Memory) := (Ticket.steps x).length
abbrev Memory.atStep (x : Memory) (i : ℕ) (hi : i < x.size) :=
  (Ticket.steps x).get ⟨i,hi⟩

namespace Tape

variable (h : Tape A x)
include h

theorem valid_at (hi : i < x.size) : (x.atStep i hi).Valid A ∧ (x.atStep i hi).physical := by
  have mem := List.mem_filter.mp (List.get_mem (Ticket.steps x) ⟨i,hi⟩)
  exact ⟨h.valid _ mem.1,mem.2⟩

theorem ordered (hi : i < x.size) (hj : j < x.size) (lt : i < j) :
    Ticket.Ordered (x.atStep i hi) (x.atStep j hj) :=
  List.pairwise_iff_getElem.mp (h.order.filter Ticket.physical) i j hi hj lt

def meeting (i : ℕ) (hi : i < x.size) :=
  ((h.valid_at hi).1.pair (h.valid_at hi).2).choose

theorem pair (hi : i < x.size) : Ticket.PairRead A (x.atStep i hi) (h.meeting i hi) :=
  ((h.valid_at hi).1.pair (h.valid_at hi).2).choose_spec

/-- Only the paths and stages are supplied. They do not determine the
site, time, threshold test, type or output strengths of an encounter. -/
def diagram (st : ℕ → Family → List Crossings.Front) (tr : ℕ → Family → List Crossings.Track) :
    Diagram where
  time
    | 0 => 0
    | i+1 => if hi : i < x.size then (x.atStep i hi).time else 1
  site i := if hi : i < x.size then
    (x.atStep i hi).before.x (x.atStep i hi).pair.1 else 0
  stage := st
  paths := tr
  event i := if hi : i < x.size then (h.meeting i hi).choose A.θ else ⟨0,0,0,0,0,0,0⟩
  primaryFast i := if hi : i < x.size then (h.meeting i hi).fast else false

variable {st : ℕ → Family → List Crossings.Front} {tr : ℕ → Family → List Crossings.Track}

theorem time (hi : i < x.size) : (h.diagram st tr).time (i+1) = (x.atStep i hi).time := by
  simp only [diagram,dite_eq_left hi]

theorem site (hi : i < x.size) : (h.diagram st tr).site i =
    (x.atStep i hi).before.x (x.atStep i hi).pair.1 := by
  simp only [diagram,dite_eq_left hi]

theorem point (hi : i < x.size) : (h.diagram st tr).point i = (x.atStep i hi).point := by
  rw [Diagram.point,h.time hi,h.site hi,Ticket.point,Ticket.site,Scene.site_zero]

theorem event (hi : i < x.size) : (h.diagram st tr).event i = (h.meeting i hi).choose A.θ := by
  simp only [diagram,dite_eq_left hi]

theorem primary (hi : i < x.size) : (h.diagram st tr).primaryFast i = (h.meeting i hi).fast := by
  simp only [diagram,dite_eq_left hi]

theorem layout
    (start : ∀ i < x.size, ∀ p, PrefixLink.CrossingGeometry.Cyclic
      (st i p) ((h.diagram st tr).start i p))
    (keep : ∀ i < x.size, ∀ p, PrefixLink.CrossingGeometry.Cyclic
      (away ((h.diagram st tr).site i) ((h.diagram st tr).finish i p))
      (away ((h.diagram st tr).site i) (st (i+1) p))) :
    (h.diagram st tr).Layout x.size := by
  refine ⟨rfl,?_,?_,?_,?_,start,keep⟩
  · intro i hi
    rw [h.time hi]
    cases i with
    | zero => exact (h.valid_at hi).1.time.1.le
    | succ i =>
      have lt : i < x.size := Nat.lt_of_succ_lt hi
      rw [h.time lt]
      exact (h.ordered lt hi (Nat.lt_succ_self i)).1
  · intro pos
    rw [h.time pos]
    exact (h.valid_at pos).1.time.1
  · suffices ∀ j ≤ x.size, (h.diagram st tr).time j ≤ 1 from this _ le_rfl
    rintro (_|j) hj
    · exact zero_le_one
    rw [h.time hj]
    exact (h.valid_at hj).1.time.2
  intro i hi j hj eq
  rw [h.point hi,h.point hj] at eq
  exact le_antisymm (le_of_not_gt fun lt => (h.ordered hj hi lt).2 eq.symm)
    (le_of_not_gt fun lt => (h.ordered hi hj lt).2 eq)

/-- Read the fixed solver log at each site from the lists of arrivals and
departures. No pointwise comparison theorem is required. -/
def log
    (pre : ∀ i, ∀ hi : i < x.size, ∀ f, (h.diagram st tr).input i f =
      MeetingRule.input (h.meeting i hi).first (h.meeting i hi).next f)
    (post : ∀ i, ∀ hi : i < x.size, ∀ f, (h.diagram st tr).output i f =
      ↑(Physical.family (x.atStep i hi).packet (x.atStep i hi).names f)) :
    BinaryChoice.Log A.D.p (h.diagram st tr) x.size where
  simplified := A.D.u
  physical := A.D.q
  ε := A.ε
  θ := A.θ
  mesh := A.pos
  threshold := A.threshold
  meeting := h.meeting
  record i hi := FirstStep.Pair.recorded _ (h.event hi) (h.primary hi) (pre i hi) fun f =>
    (post i hi f).trans (congrArg (fun l : List ℝ => (l : Multiset ℝ))
      ((h.pair hi).result.roster.family_eq f))

end Tape
end Cycle

namespace PrefixLink.CrossingGeometry.Diagram
variable {d : Diagram} {n i : ℕ}

/-- Observe the row after the entire group at time t, including a
possible group at the exact end of the unit interval. -/
def observe (d : Diagram) (n : ℕ) (s t : ℝ) : Fin (n+1) :=
  ⟨((Finset.range n).filter fun i => s + d.time (i+1) ≤ t).card,
    Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (Finset.card_range n))⟩

theorem Layout.observe (h : d.Layout n) (s t : ℝ) (hi : i < n) :
    i < (d.observe n s t).val ↔ s + d.time (i+1) ≤ t := by
  simp only [Diagram.observe]
  constructor
  · intro lt
    by_contra gt
    apply (not_le.mpr lt)
    refine (Finset.card_le_card ?_).trans_eq (Finset.card_range i)
    intro j hj
    obtain ⟨hj,le⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_range.mpr (lt_of_not_ge fun ij =>
      gt ((add_le_add_right (h.time_le (Nat.succ_le_succ ij) (Finset.mem_range.mp hj)) s).trans le))
  intro le
  change i + 1 ≤ _
  apply (Finset.card_range (i+1)).symm.trans_le
  apply Finset.card_le_card
  intro j hj
  have ji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ji.trans_lt hi),
    (add_le_add_right (h.time_le (Nat.succ_le_succ ji) hi) s).trans le⟩

def runAt (d : Diagram) (n : ℕ) (s : ℝ) (U : Flow) :=
  d.toRun n (d.observe n s) U

end PrefixLink.CrossingGeometry.Diagram

end PeriodicEuler
end
end
