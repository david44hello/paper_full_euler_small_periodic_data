-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSupply
public import PeriodicEuler.SlabEvent

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open AssignedStrips (Event Item Point)
open SlabEvent
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ}

abbrev PrefixIndex (z : d.End) (s b : ℝ) :=
  Fin ((z.physicalRun s).stage (s+b)).val

def toIndex {s : ℝ} (i : z.PrefixIndex s b) : Fin z.encounters.length :=
  ⟨i.val,i.isLt.trans_le (z.stage_le_encounters s (s+b))⟩

def edit {s : ℝ} (i : z.PrefixIndex s b) := z.encounters.get (z.toIndex i)

theorem edit_mem {s : ℝ} (i : z.PrefixIndex s b) : z.edit i ∈ z.data.log :=
  (List.mem_filter.mp (List.get_mem z.encounters (z.toIndex i))).1

namespace Division

variable (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b)

abbrev Action := Event (q.charts true) (q.charts false)

structure At (i : z.PrefixIndex s b) (a : q.Action) : Prop where
  correct : Realizes (fun w => q.point w (z.edit i)) q.strength
    (z.pair (z.toIndex i)).first (z.pair (z.toIndex i)).next (z.drawing.event i) a
  labels : ∀ w, Labels w (q.label w) (z.edit i).pair.1 (z.edit i).pair.2 (items q.strength a w)

include hb in
theorem action (i : z.PrefixIndex s b) : ∃ a, q.At s i a := by
  have time := (z.encounter_time s hb i.isLt).1
  obtain ⟨a,correct,lab⟩ := exists_labeled_event
    (D := q.charts) (point := fun w => q.point w (z.edit i)) (strength := q.strength)
    (z.valid (z.toIndex i)).1 (z.read (z.toIndex i)) q.label
    (fun w => q.supply_label w (z.edit_mem i) time)
  refine ⟨a,?_,lab⟩
  rw [show z.drawing.event i = (z.pair (z.toIndex i)).choose d.A.θ from
    (z.tracks.clock (z.toIndex i).isLt).2.1]
  exact correct

/-- The list is indexed by physical events even when several events
occur at one time. Mixed edits contribute to the intervening chains. -/
def actions (hb : z.OrdinaryTime b) : List q.Action :=
  List.ofFn fun i : z.PrefixIndex s b => (q.action s hb i).choose

theorem count : (q.actions s hb).length = ((z.physicalRun s).stage (s+b)).val :=
  List.length_ofFn

theorem at_index (i : ℕ) (hi : i < (q.actions s hb).length) :
    q.At s ⟨i,hi.trans_eq (q.count s hb)⟩ (q.actions s hb)[i] := by
  simp only [actions,List.getElem_ofFn]
  exact (q.action s hb _).choose_spec

theorem same (i : ℕ) (hi : i < (q.actions s hb).length) :
    StripHistory.Matches (z.drawing.event i)
      ((q.actions s hb)[i].interaction (q.strength true) (q.strength false)) :=
  (q.at_index s hb i hi).correct.matchIn

def posts (hb : z.OrdinaryTime b) (w : Bool) :=
  (q.actions s hb).flatMap (fun a => items q.strength a w)

variable {s}

include hb in
theorem ordered (w : Bool) {i k : z.PrefixIndex s b} (lt : i < k) :
    (q.point w (z.edit k)).level ≤ (q.point w (z.edit i)).level ∧
    q.point w (z.edit i) ≠ q.point w (z.edit k) := by
  obtain ⟨ti,mi⟩ := z.encounter_time s hb i.isLt
  obtain ⟨tk,_⟩ := z.encounter_time s hb k.isLt
  have ord : Ticket.Ordered (z.edit i) (z.edit k) :=
    z.reel.tape.ordered (z.toIndex i).isLt (z.toIndex k).isLt lt
  refine ⟨?_,fun eq => ord.2 (q.point_inj w (z.edit_mem i) (z.edit_mem k) ti tk eq)⟩
  change q.level (z.edit k).time ≤ q.level (z.edit i).time
  rcases ord.1.eq_or_lt with eq|h
  · rw [eq]
  exact (q.level_lt ti mi tk h).le

/-- Both assignments refer to the very same terminal and starting cuts
as the chronological list. -/
def loads (f : z.FlightAt b) {ι : Type} {k : EntropyStep.Factors} {r : Dense.Run ι}
    (work : ∀ w, StripLoad.Family (q.joins w) (q.strength w) (q.posts s f.ordinary w) k r) :
    Loads f s k r where
  D := q.charts true
  E := q.charts false
  hw := q.joins true
  hz := q.joins false
  σ := q.strength true
  τ := q.strength false
  list := q.actions s f.ordinary
  count := q.count s f.ordinary
  same := q.same s f.ordinary
  w := work true
  zload := work false
  wlast := q.incidence true f.ordinary.1.1 f
  zlast := q.incidence false f.ordinary.1.1 f

end Division
end Cycle.Driver.End

end PeriodicEuler
end
end
