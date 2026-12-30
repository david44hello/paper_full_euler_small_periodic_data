-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleDriver

@[expose] public section
noncomputable section
open Set Filter Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight

variable {G : Gas} {base : State} {m : GasSolver G base}
  {A : Clock m} {γ t : ℝ} {F : Scene ℕ} {n : ℕ} {x : Memory} {s : Pending}

namespace Ticket

def site (e : Ticket) := e.before.site e.pair.1 0

def point (e : Ticket) := (e.time,e.site)

def after (A : Clock m) (e : Ticket) := result G A.c e.before e.pair e.packet e.names

def next (e : Ticket) := splice e.trace e.packet e.names

def physical (e : Ticket) := (e.trace e.pair.1).kind.isSome

structure Valid (A : Clock m) (e : Ticket) : Prop where
  time : e.time ∈ Ioc 0 1
  incoming : e.before.Incoming e.pair
  solver : A.Solves e.before e.trace e.pair e.packet e.names
  localStep : e.before.Local (e.after A) e.site

/-- Chronology broken only by independent edits on the same slice. -/
def Ordered (a b : Ticket) := a.time ≤ b.time ∧ a.point ≠ b.point

def steps (x : Memory) := x.log.filter physical
def mixed (x : Memory) := x.log.filter (fun e => !e.physical)

theorem counts (x : Memory) : (steps x).length + (mixed x).length = x.log.length := by
  unfold steps mixed
  induction x.log with
  | nil => simp
  | cons a l ih => cases h : a.physical <;> simp [h] <;> omega

end Ticket

/-- The pending list remembers exactly which sites are still free for
processing at the current clock value. Thus two edits of one group
can never charge the same point of the circle. -/
structure History (A : Clock m) (t : ℝ) (x : Memory) (F : Scene ℕ) (s : Pending) : Prop where
  valid : ∀ e ∈ x.log, e.Valid A
  order : x.log.Pairwise Ticket.Ordered
  past : ∀ e ∈ x.log, e.time ≤ t
  started : s.Nonempty → 0 < t
  available : ∀ p ∈ s, ∀ e ∈ x.log, e.point ≠ (t,F.site p.1 0)

theorem Clock.prefix_history (h : A.tracker.Prefix 1 n t x F s) : History A t x F s := by
  induction h with
  | start =>
    change History A 0 ⟨A.entries,[]⟩ A.scene ∅
    constructor <;> simp
  | @fly n t d x F v prev _ first _ ih =>
    have step := lt_add_of_pos_right t first.pos
    refine ⟨ih.valid,ih.order,fun e he => (ih.past e he).trans step.le,
      fun _ => (prev.clock zero_le_one).1.trans_lt step,?_⟩
    intro p _ e he eq
    exact (ih.past e he).not_gt ((congrArg Prod.fst eq).trans_gt step)
  | @replace n t x y F H s p prev hp rule loc ih =>
    obtain ⟨g,new,sol,rfl,rfl⟩ := rule
    let a : Ticket := ⟨t,F,p,x.entries,g,new⟩
    have pending := prev.pending
    have live : a.Valid A :=
      ⟨⟨ih.started ⟨p,hp⟩,(prev.clock zero_le_one).2⟩,pending.incoming _ hp,sol,loc⟩
    change History A t ⟨splice x.entries g new,x.log ++ [a]⟩ _ _
    refine ⟨?_,?_,?_,fun _ => ih.started ⟨p,hp⟩,?_⟩
    · intro e he
      rcases List.mem_append.mp he with old|single
      · exact ih.valid e old
      rwa [List.mem_singleton.mp single]
    · exact List.pairwise_append.mpr ⟨ih.order,by simp,fun e he f hf => by
        rw [List.mem_singleton.mp hf]; exact ⟨ih.past e he,ih.available p hp e he⟩⟩
    · intro e he
      rcases List.mem_append.mp he with old|single
      · exact ih.past e old
      rw [List.mem_singleton.mp single]
    intro q hq e he
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have apart : F.site q.1 0 ≠ F.site p.1 0 := fun eq => ne (pending.distinct mem hp eq)
    have pos := (loc.keep _ (pending.incoming _ mem).left apart).2.1
    rw [pos]
    rcases List.mem_append.mp he with old|single
    · exact ih.available q mem e old
    rw [List.mem_singleton.mp single]
    exact fun eq => apart (congrArg Prod.snd eq).symm

theorem Clock.Chosen.history (h : A.Chosen γ n t x F s) : History A t x F s :=
  Clock.prefix_history h.forget

theorem Clock.Chosen.count (h : A.Chosen γ n t x F s) :
    (Ticket.steps x).length + (Ticket.mixed x).length = n :=
  (Ticket.counts x).trans (Clock.invariant h.forget).1

theorem Clock.Chosen.unique (h : A.Chosen γ n t x F s) :
    (x.log.map Ticket.point).Nodup :=
  List.pairwise_map.mpr (h.history.order.imp fun hel => hel.2)

theorem Clock.Chosen.steps (h : A.Chosen γ n t x F s) :
    (Ticket.steps x).Pairwise Ticket.Ordered :=
  h.history.order.filter _

theorem Clock.Chosen.mixed (h : A.Chosen γ n t x F s) :
    (Ticket.mixed x).Pairwise Ticket.Ordered :=
  h.history.order.filter _

namespace Ticket

variable {e : Ticket}

structure PairRead (A : Clock m) (e : Ticket) (a : FirstStep.Pair A.D A.ε) : Prop where
  left : e.trace e.pair.1 = ⟨a.left,a.middle,some a.first⟩
  right : e.trace e.pair.2 = ⟨a.middle,a.right,some a.next⟩
  result : Physical.Replacement a A.θ A.c (Physical.tolerance a A.θ)
    e.before e.trace e.pair e.packet e.names

theorem Valid.pair (h : e.Valid A) (hp : e.physical) :
    ∃ a, PairRead A e a := by
  obtain ⟨t,F,p,f,g,new⟩ := e
  have sol := h.solver
  change A.Solves F f p g new at sol
  cases sol with
  | binary a left right out => exact ⟨a,left,right,out⟩
  | mixed y jump => simp [physical,jump] at hp

theorem Valid.extra (h : e.Valid A) (hp : e.physical = false) :
    ∃ y, (e.trace e.pair.1).kind = none ∧ (e.trace e.pair.2).kind = some y ∧
      e.names = Mixed.names e.before ∧
      e.packet = Mixed.output A.D e.before e.trace e.pair y ∧
      Mixed.Replacement A.D A.B A.c A.ε e.before e.trace e.pair y := by
  obtain ⟨t,F,p,f,g,new⟩ := e
  have sol := h.solver
  change A.Solves F f p g new at sol
  cases sol with
  | binary a left => simp [physical,left] at hp
  | mixed y jump wave out => exact ⟨y,jump,wave,rfl,rfl,out⟩

end Ticket

variable {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}

namespace Driver.End
variable (z : d.End)

def encounters := Ticket.steps z.data

theorem valid (i : Fin z.encounters.length) :
    (z.encounters.get i).Valid d.A ∧ (z.encounters.get i).physical := by
  have mem := List.mem_filter.mp (List.get_mem z.encounters i)
  exact ⟨z.history.history.valid _ mem.1,mem.2⟩

def pair (i : Fin z.encounters.length) :=
  ((z.valid i).1.pair (z.valid i).2).choose

theorem read (i : Fin z.encounters.length) :
    Ticket.PairRead d.A (z.encounters.get i) (z.pair i) :=
  ((z.valid i).1.pair (z.valid i).2).choose_spec

theorem residual (i : Fin z.encounters.length) :
    let e := z.encounters.get i
    Physical.extraStrength e.packet e.names ≤
      if d.A.θ ≤ (z.pair i).product then 0 else d.A.D.u.K * (z.pair i).product :=
  (z.read i).result.roster.extra_le

/-- Clock and label data identifying the physical rows of the recorded
prefix with the actual physical subsequence of the complete history. -/
structure Agrees : Prop where
  length : z.physical.n = z.encounters.length
  point : ∀ i, ∀ hi : i < z.encounters.length,
    z.physical.d.point i = (z.encounters.get ⟨i,hi⟩).point
  event : ∀ i, ∀ hi : i < z.encounters.length,
    z.physical.d.event i = (z.pair ⟨i,hi⟩).choose d.A.θ
  primary : ∀ i, ∀ hi : i < z.encounters.length,
    z.physical.d.primaryFast i = (z.pair ⟨i,hi⟩).fast
  packets : ∀ i, ∀ hi : i < z.encounters.length, ∀ f,
    let e := z.encounters.get ⟨i,hi⟩
    z.physical.d.output i f = ↑(Physical.family e.packet e.names f)

theorem Agrees.mixedCount (eq : z.Agrees) :
    (z.physical.book z.extras).m = (Ticket.mixed z.data).length := by
  have h := d.events z
  rw [eq.length] at h
  exact Nat.add_left_cancel (h.trans z.history.count.symm)

end Driver.End

end Cycle
end PeriodicEuler
end
end
