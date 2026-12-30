-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CyclePassFly
public import PeriodicEuler.CyclePassJoin
public import PeriodicEuler.CyclePassLand
public import PeriodicEuler.CycleSeen
public import PeriodicEuler.SliceInitial

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings

variable {G : Gas} {base : State} {m : GasSolver G base}
  {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}

namespace Driver.End
variable (z : d.End)

theorem Passes.flight {δ : ℝ} {v : Speed} {z : d.End} {k : Family}
    {n : ℕ} {t : ℝ} {x : Memory} {F : Scene ℕ}
    (p : d.A.Chosen d.γ n t x F ∅) (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (pos : 0 < δ) (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (l : List ℕ) (nd : l.Nodup) (labels : l.toFinset = F.labels) :
    z.Passes k t (t+δ) (display F x.entries l k)
      (display ((F.withSpeeds v).move δ) x.entries l k) := by
  refine Passes.fly p tune pos land l (fun i hi => by rwa [← labels,List.mem_toFinset]) ?_
  intro a ha
  rcases ha.2.eq_or_lt with rfl|lt
  · exact Lands.observed_end p tune pos land l nd labels k
  exact land.observed_open p tune nd labels ⟨ha.1,lt⟩

/-- Absolute time of a physical stage, with no reference to any paths. -/
def clockAt (i : ℕ) := (z.reel.d (plan.initialStage j d.A.ε) (fun _ _ => [])).time i

theorem clockStep (i : ℕ) (hi : i < z.data.size) :
    z.clockAt (i+1) = (z.data.atStep i hi).time := z.reel.tape.time hi

/-- The last physical stage connects to the present scene, even if some
mixed collisions have happened since then. All preceding stages have
already been joined, including intervals of duration zero. -/
structure Linked (x : Memory) (F : Scene ℕ) (s : Pending) (t : ℝ) : Prop where
  past : ∀ i, ∀ hi : i < z.data.size, i < x.size → ∀ k,
    z.Passes k (z.clockAt i) (z.clockAt (i+1)) (z.stage i k) ((z.reel.cut i hi).inputs k)
  current : ∀ {y l}, Order F (nominal G d.A.c x.entries) s y l → ∀ k,
    z.Passes k (z.clockAt x.size) t (z.stage x.size k) (display F x.entries l k)

variable {z} {n i : ℕ} {t : ℝ} {x : Memory} {F : Scene ℕ} {s : Pending} {e : Ticket}

theorem initial (z : d.End) : z.Linked d.A.tracker.data d.A.scene ∅ 0 := by
  refine ⟨fun i _ h => (Nat.not_lt_zero i h).elim,?_⟩
  intro y l ord k
  obtain ⟨row,h,scene,entries⟩ := d.launched
  change Order d.A.scene (nominal G d.A.c d.A.entries) ∅ y l at ord
  change z.Passes k 0 0 (plan.initialStage j d.A.ε k) (display d.A.scene d.A.entries l k)
  rw [scene,entries] at ord ⊢
  rw [d.mesh,← initial_display h]
  exact Passes.of_orders (initial_order h d.A.c) ord
    (show (LaunchSpeeds.scene G row).Pending ∅ from ⟨by simp,by simp⟩)

theorem at_index (split : ∃ l, z.data.log = x.log ++ e :: l) (hp : e.physical) :
    ∃ hi : x.size < z.data.size, z.data.atStep x.size hi = e := by
  obtain ⟨l,eq⟩ := split
  have hs : Ticket.steps z.data = Ticket.steps x ++ e :: l.filter Ticket.physical := by
    simp [Ticket.steps,eq,List.filter_append,hp]
  have hi : x.size < z.data.size := by simp [Memory.size,hs]
  refine ⟨hi,?_⟩
  simp [Memory.atStep,Memory.size,hs]

theorem cut_matches (hi : x.size < z.data.size)
    (split : ∃ l, z.data.log = x.log ++ e :: l) (eq : z.data.atStep x.size hi = e)
    (h : s = Ticket.queue x.log e.before e.time) :
    ∃ c : Ticket.Cut d.A e, c.pending = s ∧ c.inputs = (z.reel.cut x.size hi).inputs ∧
      c.outputs = z.stage (x.size+1) ∧ z.clockAt (x.size+1) = e.time := by
  subst e
  obtain ⟨l,split⟩ := split
  refine ⟨z.reel.cut x.size hi,?_,rfl,?_,z.clockStep _ hi⟩
  · rw [reel,Clock.record_pending,Ticket.pendingAt,Ticket.prior_eq z.history.history split,h]
  rw [stage,Reel.stages,dite_eq_left hi]

namespace Linked

theorem fly {δ : ℝ} {v : Speed} (h : z.Linked x F ∅ t)
    (prev : d.A.Chosen d.γ n t x F ∅)
    (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (first : (F.withSpeeds v).First δ)
    (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ)) :
    z.Linked x ((F.withSpeeds v).move δ) ((F.withSpeeds v).arrivals δ) (t+δ) := by
  refine ⟨h.past,?_⟩
  intro y l ord k
  obtain ⟨_,row⟩ := (Clock.invariant prev.forget).2.2
  obtain ⟨_,r,_,order,_⟩ := row.cyclic
  have travel := Passes.flight (k := k) prev tune first.pos land r order.unique order.labels
  exact ((h.current order k).trans travel).trans
    (Passes.of_orders (order.fly tune.adjustment first) ord
      (tune.adjustment.regular.binary.pending first.pos))

theorem edit (h : z.Linked x F s t) {p : ℕ × ℕ} {g : Data} {new : List ℕ}
    (prev : d.A.Chosen d.γ n t x F s) (hp : p ∈ s)
    (split : ∃ l, z.data.log = x.log ++ (⟨t,F,p,x.entries,g,new⟩ : Ticket) :: l) :
    z.Linked (x.append t F p g new) (result G d.A.c F p g new) (s.erase p) t := by
  let e : Ticket := ⟨t,F,p,x.entries,g,new⟩
  have subs : ∃ l, z.data.log = x.log ++ e :: l := split
  have valid : e.Valid d.A := by
    obtain ⟨l,eq⟩ := subs
    exact z.history.history.valid e (by rw [eq]; simp)
  have queue : s = Ticket.queue x.log e.before e.time :=
    (Clock.pending_eq prev.forget ⟨p,hp⟩).symm
  have after (c : Ticket.Cut d.A e) (pending : c.pending = s)
      {y l} (order : Order (e.after d.A) (nominal G d.A.c e.next) (s.erase e.pair) y l)
      (k : Family) : z.Passes k t t (c.outputs k) (display (e.after d.A) e.next l k) := by
    rw [← pending] at order
    exact Passes.of_orders (c.order_after valid) order (c.live.erase c.member valid.localStep)
  have before (c : Ticket.Cut d.A e) (pending : c.pending = s) (k : Family) :
      z.Passes k (z.clockAt x.size) t (z.stage x.size k) (c.inputs k) := by
    have cut := c.order
    rw [pending] at cut
    exact h.current cut k
  change z.Linked ⟨e.next,x.log ++ [e]⟩ (e.after d.A) (s.erase e.pair) t
  by_cases phys : e.physical
  · have count : (⟨e.next,x.log ++ [e]⟩ : Memory).size = x.size + 1 := by
      simp [Memory.size,Ticket.steps,phys]
    obtain ⟨hi,atStep⟩ := at_index subs phys
    obtain ⟨c,pend,inp,out,time⟩ := cut_matches hi subs atStep queue
    refine ⟨?_,?_⟩
    · intro i hi' lt k
      rw [count] at lt
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|lt'
      · rw [time,← inp]
        exact before c pend k
      exact h.past i hi' lt' k
    intro y l order k
    rw [count,time,← out]
    exact after c pend order k
  have count : (⟨e.next,x.log ++ [e]⟩ : Memory).size = x.size := by
    simp [Memory.size,Ticket.steps,phys]
  obtain ⟨_,row⟩ := (Clock.invariant prev.forget).2.2
  obtain ⟨y,l,ord,_,chain⟩ := row.cyclic.cut prev.forget.pending hp
  let c : Ticket.Cut d.A e := ⟨l,y,s,prev.forget.pending,hp,ord,chain⟩
  refine ⟨fun i hi lt => h.past i hi (lt.trans_eq count),?_⟩
  intro v w order k
  rw [count]
  exact ((before c rfl k).trans (Passes.of_cyclic (c.mixed valid (by simpa using phys) k))).trans
    (after c rfl order k)

end Linked

theorem linked (p : d.A.Chosen d.γ n t x F s) (sub : x.log <+: z.data.log)
    (land : s.Nonempty → z.Lands x F t) : z.Linked x F s t := by
  induction p with
  | start => exact z.initial
  | fly prev tune first _ ih =>
    exact (ih sub (by simp)).fly prev tune first (land first.hit)
  | @replace n t x y F H s p prev hp rule _ ih =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    obtain ⟨l,eq⟩ := sub
    let e : Ticket := ⟨t,F,p,x.entries,g,new⟩
    change (x.log ++ [e]) ++ l = _ at eq
    rw [List.append_assoc,List.singleton_append] at eq
    have earlier := ih ⟨_,eq⟩ (fun _ => .inl ⟨e,l,eq.symm,rfl,rfl,rfl⟩)
    exact earlier.edit prev hp ⟨l,eq.symm⟩

end Driver.End
end Cycle

end PeriodicEuler
end
end
