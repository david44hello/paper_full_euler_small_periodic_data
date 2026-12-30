-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRay
public import PeriodicEuler.CycleProjection

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight

variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {x : Memory} {F : Scene ℕ} {n i : ℕ} {t : ℝ} {s : Pending}
    {e : Ticket} {l r : List Ticket}

namespace Ticket

/-- At the first edit of a time slice all the coincident pairs have
just arrived. Later edits remove exactly their own pairs. -/
def updateQueue (t : ℝ) (q : Option Pending) (e : Ticket) : Option Pending :=
  if e.time = t then some ((q.getD (e.before.arrivals 0)).erase e.pair) else q

def queue (l : List Ticket) (F : Scene ℕ) (t : ℝ) : Pending :=
  (l.foldl (updateQueue t) none).getD (F.arrivals 0)

theorem earlier (past : ∀ e ∈ l, e.time < t) : queue l F t = F.arrivals 0 := by
  have eq (u : List Ticket) (p : ∀ e ∈ u, e.time < t) :
      u.foldl (updateQueue t) none = none := by
    induction u with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons,updateQueue,ite_eq_right (p a List.mem_cons_self).ne]
      exact ih (fun e he => p e (List.mem_cons_of_mem _ he))
  rw [queue,eq _ past]
  rfl

theorem queue_edit (l : List Ticket) (e : Ticket) (F : Scene ℕ) :
    queue (l ++ [e]) F e.time = (queue l e.before e.time).erase e.pair := by
  simp [queue,List.foldl_append,updateQueue]

def pendingAt (x : Memory) (e : Ticket) := queue (prior x e) e.before e.time

end Ticket

namespace Clock
open Ticket

theorem pending_eq (p : A.tracker.Prefix 1 n t x F s) (ne : s.Nonempty) :
    queue x.log F t = s := by
  induction p with
  | start => exact (Finset.not_nonempty_empty ne).elim
  | @fly n t δ x F v prev _ first _ _ =>
    rw [earlier (fun a ha => ((prefix_history prev).past a ha).trans_lt
      (lt_add_of_pos_right _ first.pos))]
    ext ⟨i,j⟩
    simp only [Scene.mem_arrivals,Scene.move_site_zero]
    rfl
  | @replace n t x y F H s pair prev hp rule _ ih =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    let e : Ticket := ⟨t,F,pair,x.entries,g,new⟩
    exact (queue_edit x.log e _).trans (congrArg (fun s => Finset.erase s pair) (ih ⟨_,hp⟩))

theorem prefix_cut (p : A.tracker.Prefix 1 n t x F s) (he : e ∈ x.log) :
    ∃ c : Ticket.Cut A e, c.pending = pendingAt x e := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem he
  have h : x.log = l ++ e :: r := by simpa only [List.append_assoc] using eq
  obtain ⟨_,q,prev,member⟩ := prefix_at_ticket p h
  obtain ⟨_,row⟩ := (invariant prev).2.2
  obtain ⟨v,rest,order,_,chain⟩ := row.cyclic.cut prev.pending member
  refine ⟨⟨rest,v,q,prev.pending,member,order,chain⟩,?_⟩
  rw [pendingAt,prior_eq (prefix_history p) h]
  exact (pending_eq prev ⟨_,member⟩).symm

/-- A cut on a physical ticket has exactly the pending pairs recovered
from its earlier entries. There is no choice as to whether a second
coincident pair on the same slice has already been processed. -/
def record (p : A.tracker.Prefix 1 n t x F s) : Reel A x where
  tape := tape p
  cut i hi := (prefix_cut p (e := x.atStep i hi)
    (List.mem_filter.mp (List.get_mem (Ticket.steps x) ⟨i,hi⟩)).1).choose

theorem record_pending (p : A.tracker.Prefix 1 n t x F s) (hi : i < x.size) :
    ((record p).cut i hi).pending = pendingAt x (x.atStep i hi) :=
  (prefix_cut p (e := x.atStep i hi)
    (List.mem_filter.mp (List.get_mem (Ticket.steps x) ⟨i,hi⟩)).1).choose_spec

end Clock
end Cycle

end PeriodicEuler
end
end
