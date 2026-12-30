-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabLog

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open AssignedStrips (Run Item Point)
open SlabEvent
set_option autoImplicit false

def location {D : Run} : Item D → Point
  | .contact f _ | .opposite f _ | .same f _ _ => f.top

namespace SlabEvent.Posts
variable {D : Run} {v : List (Item D)} {w : Bool} {p : Point}
    {σ : AssignedStrips.Segment D → ℝ} {a c : PrefixLink.CrossingGeometry.Family × ℝ}
    {e : UnitInteractions.Event} (h : Posts w p σ a c e v)
include h

theorem loc : ∀ u ∈ v, location u = p := by
  cases h <;> simp_all [location]

theorem single (R : Item D → Item D → Prop) : v.Pairwise R := by
  cases h <;> simp

end SlabEvent.Posts

namespace Driver.End
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ}

/-- The observer includes every physical ticket strictly before b. -/
theorem index_of_edit (s : ℝ) (e : Ticket) (hm : e ∈ z.data.log) (hp : e.physical)
    (ht : e.time < b) : ∃ i : z.PrefixIndex s b, z.edit i = e := by
  have mem : e ∈ z.encounters := List.mem_filter.mpr ⟨hm,hp⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  have clock : z.drawing.time (i.val+1) = (z.encounters.get i).time :=
    congrArg Prod.fst (z.tracks.clock i.isLt).1
  have bound : i.val < ((z.physicalRun s).stage (s+b)).val :=
    (z.tracks.layout.observe s (s+b) i.isLt).mpr (add_le_add_right (clock.le.trans ht.le) _)
  exact ⟨⟨i.val,bound⟩,rfl⟩

namespace Division

variable (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

def atEvent (hb : z.OrdinaryTime b) (w : Bool) (i : z.PrefixIndex s b) :=
  items q.strength (q.action s hb i).choose w

theorem atEvent_spec (i : z.PrefixIndex s b) :
    Posts w (q.point w (z.edit i)) (q.strength w)
      (z.pair (z.toIndex i)).first (z.pair (z.toIndex i)).next
      (z.drawing.event i) (q.atEvent s hb w i) :=
  (q.action s hb i).choose_spec.correct.posts w

theorem posts_eq : q.posts s hb w =
    (List.finRange ((z.physicalRun s).stage (s+b)).val).flatMap (q.atEvent s hb w) := by
  rw [posts,actions,List.ofFn_eq_map,List.flatMap_map]
  rfl

theorem posts_order : (q.posts s hb w).Pairwise (fun u v =>
    (location v).level ≤ (location u).level ∧ location u ≠ location v) := by
  rw [q.posts_eq,List.pairwise_flatMap]
  refine ⟨fun i _ => (q.atEvent_spec s hb w i).single _,
    (List.pairwise_lt_finRange _).imp ?_⟩
  intro i l lt f hf g hg
  rw [(q.atEvent_spec s hb w i).loc _ hf,(q.atEvent_spec s hb w l).loc _ hg]
  exact q.ordered hb w lt

theorem edit_level (e : Ticket) (hm : e ∈ z.data.log) (ht : e.time ∈ Ioo 0 b) :
    0 < (q.point w e).level ∧ (q.point w e).level < (q.charts w).length := by
  obtain ⟨i,k,next,cut,_⟩ := q.seek_ticket ht (z.mem_ticketTimes.mpr ⟨_,hm,rfl⟩)
  rw [point, q.level_eq cut, q.length_charts]
  exact ⟨by simp only [Fin.val_rev]; omega,i.rev.isLt⟩

theorem posts_inside (v : Item (q.charts w)) (hv : v ∈ q.posts s hb w) :
    0 < (location v).level ∧ (location v).level < (q.charts w).length := by
  rw [q.posts_eq] at hv
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  rw [(q.atEvent_spec s hb w i).loc v hi]
  exact q.edit_level w _ (z.edit_mem i) (z.encounter_time s hb i.isLt).1

theorem posts_away (P : Point)
    (away : ∀ i : z.PrefixIndex s b, q.point w (z.edit i) ≠ P) :
    (q.posts s hb w).filter (fun v => decide (location v = P)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u hu
  rw [q.posts_eq] at hu
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hu
  simp [(q.atEvent_spec s hb w i).loc u hi,away i]

theorem posts_at (i : z.PrefixIndex s b) :
    (q.posts s hb w).filter (fun v => decide (location v = q.point w (z.edit i))) =
      q.atEvent s hb w i := by
  let r := q.atEvent s hb w
  let test := fun v : Item (q.charts w) => decide (location v = q.point w (z.edit i))
  have other (l : z.PrefixIndex s b) (hl : l ≠ i) :
      q.point w (z.edit l) ≠ q.point w (z.edit i) := by
    rcases hl.lt_or_gt with hi|hi
    · exact (q.ordered hb w hi).2
    exact (q.ordered hb w hi).2.symm
  have cut (l : List (z.PrefixIndex s b)) (hl : i ∉ l) :
      (l.flatMap r).filter test = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro f hf
    obtain ⟨j,hj,hf⟩ := List.mem_flatMap.mp hf
    have ne := other j (by rintro rfl; exact hl hj)
    simp [test,(q.atEvent_spec s hb w j).loc _ hf,ne]
  have eq : (r i).filter test = r i :=
    List.filter_eq_self.mpr (fun _ hv => decide_eq_true ((q.atEvent_spec s hb w i).loc _ hv))
  rw [q.posts_eq]
  change ((List.finRange _).flatMap r).filter test = r i
  obtain ⟨l,t,split⟩ := List.append_of_mem (List.mem_finRange i)
  have nd := List.nodup_finRange ((z.physicalRun s).stage (s+b)).val
  rw [split,List.nodup_append,List.nodup_cons] at nd
  rw [split,List.flatMap_append,List.flatMap_cons,List.filter_append,List.filter_append,
    cut l (fun hi => nd.2.2 i hi i List.mem_cons_self rfl),cut t nd.2.1.1,
    eq,List.nil_append,List.append_nil]

end Division
end Driver.End
end Cycle

end PeriodicEuler
end
end
