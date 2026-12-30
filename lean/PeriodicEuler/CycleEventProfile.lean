-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleProfile
public import PeriodicEuler.CycleSpecial

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight

set_option autoImplicit false

variable {F H : Scene ℕ} {v y : Speed} {s : Pending} {f : Data}
    {l : List ℕ} {a b : State} {G : Gas} {base : State}
    {m : GasSolver G base} {A : Clock m} {e : Ticket} {p : ℕ × ℕ}

theorem Cyclic.exists_profile (cyc : Cyclic F v s f) (a : State) :
    ∃ U : Profile, ∃ y l b, Order F v s y l ∧ Chain f b l b ∧
      (l = [] → b = a) ∧ U = chainProfile y l f b := by
  obtain ⟨y,l,b,ord,path⟩ := cyc
  cases l with
  | nil => exact ⟨_,y,[],a,ord,.nil _,fun _ => rfl,rfl⟩
  | cons i l => exact ⟨_,y,i::l,b,ord,path,by simp,rfl⟩

/-- Read the entire circular word, including tied sites. A cyclic scene
uses the supplied state only when there are no labels. -/
def fullProfile (F : Scene ℕ) (v : Speed) (s : Pending) (f : Data) (a : State) : Profile :=
  if cyc : Cyclic F v s f then (Cyclic.exists_profile cyc a).choose else fun _ => a

theorem Cyclic.fullProfile_spec (cyc : Cyclic F v s f) (a : State) :
    ∃ y l b, Order F v s y l ∧ Chain f b l b ∧ (l = [] → b = a) ∧
      fullProfile F v s f a = chainProfile y l f b := by
  rw [fullProfile, dite_eq_left cyc]
  exact (Cyclic.exists_profile cyc a).choose_spec

/-- Any compatible cut reads the intrinsic profile, even through a packet. -/
theorem Order.fullProfile_eq (ord : Order F v s y l) (hs : F.Pending s)
    (path : Chain f b l b) (empty : l = [] → b = a) :
    fullProfile F v s f a = chainProfile y l f b := by
  have cyc : Cyclic F v s f := ⟨y,l,b,ord,path⟩
  obtain ⟨_,_,_,other,chain,nil,eq⟩ := cyc.fullProfile_spec a
  rw [eq]
  refine other.chainProfile_agree hs chain ord path fun h => ?_
  exact (nil (by simpa [h] using other.labels.trans ord.labels.symm)).trans (empty h).symm

theorem fullProfile_empty (empty : F.labels = ∅) (v : Speed) (s : Pending) (f : Data)
    (a : State) : fullProfile F v s f a = fun _ => a := by
  have ord : Order F v s F.x [] := ⟨by simp,by simp [empty],by simp,by simp⟩
  obtain ⟨_,word,_,cut,_,nil,eq⟩ :=
    (show Cyclic F v s f from ⟨_,_,a,ord,.nil _⟩).fullProfile_spec a
  have hn : word = [] := by simpa using cut.labels.trans empty
  rw [eq, hn, nil hn]
  rfl

theorem Cyclic.fullProfile_mem {Ω : Set State} (cyc : Cyclic F v s f)
    (inside : Inside Ω F f) (ha : a ∈ Ω) (u : ℝ) : fullProfile F v s f a u ∈ Ω := by
  rcases F.labels.eq_empty_or_nonempty with empty | ne
  · rw [fullProfile_empty empty]
    exact ha
  obtain ⟨_,_,b,ord,_,_,eq⟩ := cyc.fullProfile_spec a
  obtain ⟨i,_,prev,read⟩ := ord.chainProfile_prev ne f b u
  rw [eq,read]
  exact (inside i prev.mem).2

/-- The cut just before the incoming pair has the surviving exterior
state at its ends. The output may have no labels at all. -/
theorem Ticket.Valid.fullProfile_splice (valid : e.Valid A) (live : e.before.Pending s)
    (hp : e.pair ∈ s) (cyc : Cyclic e.before (nominal G A.c e.trace) s e.trace)
    (empty : (e.after A).labels = ∅ → a = (e.trace e.pair.1).left) :
    fullProfile (e.after A) (nominal G A.c e.next) (s.erase e.pair) e.next a =
      fullProfile e.before (nominal G A.c e.trace) s e.trace a := by
  obtain ⟨_,_,pack⟩ := valid.solver.packet
  obtain ⟨_,rest,ord,tie,path⟩ := cyc.cut live hp
  have out := pack.spliceOrder ord live valid.incoming
  have nil : e.names ++ rest = [] → (e.trace e.pair.1).left = a := by
    intro h
    exact (empty (by rw [Ticket.after, ← out.labels, h]; rfl)).symm
  exact (out.fullProfile_eq (live.erase hp valid.localStep) (pack.spliceChain ord path) nil).trans
    ((pack.chainProfile_splice live hp ord tie path).trans
      (ord.fullProfile_eq live path (by simp)).symm)

variable {u : Profile} {plan : Sampling.Plan m.F u} {j n : ℕ} {d : Driver m plan j}
    {t : ℝ} {x k : Memory} {prior rest : List Ticket}

/-- A log occurrence determines both the incoming cut and its pending set. -/
theorem Clock.fullProfile_ticket (prev : A.tracker.Prefix 1 n t x F s) (he : e ∈ x.log)
    (empty : (e.after A).labels = ∅ → a = (e.trace e.pair.1).left) :
    fullProfile (e.after A) (nominal G A.c e.next) ((Ticket.pendingAt x e).erase e.pair) e.next a =
      fullProfile e.before (nominal G A.c e.trace) (Ticket.pendingAt x e) e.trace a := by
  obtain ⟨cut,eq⟩ := Clock.prefix_cut prev he
  rw [← eq]
  exact ((Clock.prefix_history prev).valid e he).fullProfile_splice cut.live cut.member
    ⟨_,_,_,cut.order,cut.chain⟩ empty

namespace Driver.End
variable (z : d.End)

/-- Use the initial cut state unless the final edit leaves no fronts.
In that case the last ticket remembers the surviving exterior state. -/
def fallback : State :=
  if z.last.labels = ∅ then z.data.emptyState (u ((plan.grid j).grid.cut 0))
  else u ((plan.grid j).grid.cut 0)

/-- Neither a further edit of the same group nor a later flight can
provide incoming labels once the entire circle has been consumed. -/
theorem annihilation_last (split : z.data.log = prior ++ e :: rest)
    (empty : (e.after d.A).labels = ∅) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons b tail =>
    have mem := (z.history.history.valid b (by simp [split])).incoming.left
    have labels : b.before.labels = (e.after d.A).labels := by
      rcases (z.history.consecutive split).scene with same | ⟨_,_,flight⟩
      · rw [same.2]
      rw [flight.moved]
      rfl
    rw [labels,empty] at mem
    exact (Finset.notMem_empty _ mem).elim

theorem fallback_of_empty (he : e ∈ z.data.log) (empty : (e.after d.A).labels = ∅) :
    z.fallback = (e.trace e.pair.1).left := by
  obtain ⟨prior,rest,eq⟩ := List.append_of_mem he
  have split : z.data.log = prior ++ e :: rest := by simpa only [List.append_assoc] using eq
  rw [z.annihilation_last split empty] at split
  have scene := (z.history.links.closed.2 e (by simp [split])).2.2
  rw [fallback,scene,ite_eq_left empty,Memory.emptyState,split,List.getLast?_concat]

theorem fallback_of_no_annihilation
    (live : ∀ e ∈ z.data.log, (e.after d.A).labels ≠ ∅) :
    z.fallback = u ((plan.grid j).grid.cut 0) := by
  by_cases nil : z.data.log = []
  · simp [fallback,Memory.emptyState,nil]
  have scene := (z.history.links.closed.2 (z.data.log.getLast nil)
    (by rw [List.getLast?_eq_some_getLast nil]; rfl)).2.2
  rw [fallback,scene,ite_eq_right (live _ (List.getLast_mem nil))]

theorem fallback_initial (empty : d.A.scene.labels = ∅) :
    z.fallback = u ((plan.grid j).grid.cut 0) := by
  apply z.fallback_of_no_annihilation
  cases eq : z.data.log with
  | nil => simp
  | cons b tail =>
    have mem := (z.history.history.valid b (by simp [eq])).incoming.left
    obtain ⟨_,_,_,flight⟩ := z.history.links.initial b (by simp [eq])
    rw [flight.moved] at mem
    change b.pair.1 ∈ d.A.scene.labels at mem
    rw [empty] at mem
    exact (Finset.notMem_empty _ mem).elim

/-- On every empty prefix the local convention in `Clock.Endpoint`
reads the one constant chosen for this complete trajectory. -/
theorem fallback_prefix (prev : d.A.Chosen d.γ n t x F s) (sub : x.log <+: z.data.log)
    (empty : F.labels = ∅) :
    z.fallback = x.emptyState (u ((plan.grid j).grid.cut 0)) := by
  cases prev with
  | start => exact z.fallback_initial empty
  | @fly _ _ _ _ _ _ prev tune first within =>
    obtain ⟨p,hp⟩ := first.hit
    have mem := ((prev.fly tune first within).forget.pending.incoming p hp).left
    rw [empty] at mem
    exact (Finset.notMem_empty _ mem).elim
  | @replace _ t x _ F _ _ p _ _ rule _ =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    rw [Memory.emptyState_append]
    exact z.fallback_of_empty (e := ⟨t,F,p,x.entries,g,new⟩)
      (sub.subset (by simp [Memory.append])) empty

/-- The incoming exterior trace belongs to the same protected ball as
every live label. Only the initial cut needs a separate hypothesis. -/
theorem fallback_mem {Ω : Set State} (initial : u ((plan.grid j).grid.cut 0) ∈ Ω)
    (sub : closedBall base d.R ⊆ Ω) : z.fallback ∈ Ω := by
  by_cases live : ∀ e ∈ z.data.log, (e.after d.A).labels ≠ ∅
  · rw [z.fallback_of_no_annihilation live]
    exact initial
  push Not at live
  obtain ⟨e,he,empty⟩ := live
  rw [z.fallback_of_empty he empty]
  obtain ⟨l,r,eq⟩ := List.append_of_mem he
  have split : z.data.log = l ++ e :: r := by simpa only [List.append_assoc] using eq
  obtain ⟨_,_,before,hp⟩ := Clock.prefix_at_ticket z.history.forget split
  have safe := ((d.script.conclusion d.scale).prefixes before).2.1
  obtain ⟨_,_,_,_,_,cur⟩ := d.script.project before safe
  exact sub (closedBall_subset_closedBall safe.1 (cur.states _ (before.pending.incoming _ hp).left).1)

theorem fallback_ball (initial : u ((plan.grid j).grid.cut 0) ∈ closedBall base d.R) :
    z.fallback ∈ closedBall base d.R := z.fallback_mem initial (Subset.refl _)

theorem fallback_domain (initial : u ((plan.grid j).grid.cut 0) ∈ d.A.domain) :
    z.fallback ∈ d.A.domain :=
  z.fallback_mem initial (closedBall_subset_closedBall d.script.limit)

/-- A single profile convention at all stages of the chosen run. -/
def eventProfile (F : Scene ℕ) (s : Pending) (f : Data) : Profile :=
  fullProfile F (nominal G d.A.c f) s f z.fallback

theorem eventProfile_domain (prev : d.A.Chosen d.γ n t x F s)
    (initial : u ((plan.grid j).grid.cut 0) ∈ d.A.domain) (w : ℝ) :
    z.eventProfile F s x.entries w ∈ d.A.domain := by
  have safe := d.script.safe d.scale prev.forget
  exact (Clock.tight prev.forget safe).cyclic.fullProfile_mem safe.1 (z.fallback_domain initial) w

theorem eventProfile_endpoint (prev : d.A.Chosen d.γ n t x F s) (sub : x.log <+: z.data.log)
    (cut : d.A.Endpoint (u ((plan.grid j).grid.cut 0)) x F s) :
    z.eventProfile F s x.entries = cut.profile := by
  refine cut.order.fullProfile_eq prev.forget.pending cut.chain fun nil => ?_
  exact (cut.empty nil).trans (z.fallback_prefix prev sub (by rw [← cut.order.labels,nil]; rfl)).symm

/-- A departing cut can also use the global constant throughout its flight. -/
theorem gapFlow_endpoint (prev : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log)
    (cut : d.A.Endpoint (u ((plan.grid j).grid.cut 0)) x F ∅) (v : Speed) :
    gapFlow (F.withSpeeds v) x.entries z.fallback = gapFlow (F.withSpeeds v) x.entries cut.cut := by
  rcases F.labels.eq_empty_or_nonempty with empty | ne
  · rw [z.fallback_prefix prev sub empty,cut.empty (by simpa using cut.order.labels.trans empty)]
  funext h w
  have live : ((F.withSpeeds v).move h).labels.Nonempty := ne
  simp only [gapFlow,gapProfile,dite_eq_left live]

theorem eventProfile_start (ord : Order d.A.scene (nominal G d.A.c d.A.entries) ∅ y l)
    (path : Chain d.A.entries (u ((plan.grid j).grid.cut 0)) l (u ((plan.grid j).grid.cut 0))) :
    z.eventProfile d.A.scene ∅ d.A.entries =
      chainProfile y l d.A.entries (u ((plan.grid j).grid.cut 0)) :=
  ord.fullProfile_eq ⟨by simp,by simp⟩ path fun nil =>
    (z.fallback_initial (by rw [← ord.labels,nil]; rfl)).symm

/-- A final clear flight preserves the label set, including an empty one. -/
theorem eventProfile_terminal (cut : d.A.Endpoint (u ((plan.grid j).grid.cut 0)) z.data z.final ∅) :
    z.eventProfile z.final ∅ z.data.entries = cut.profile := by
  have labels : z.final.labels = z.last.labels := by
    rcases z.endTime with same | ⟨_,_,_,_,flight⟩
    · rw [same.2]
    rw [flight]
    rfl
  refine cut.order.fullProfile_eq ⟨by simp,by simp⟩ cut.chain fun nil => ?_
  exact (cut.empty nil).trans (z.fallback_prefix z.history List.prefix_rfl
    (by rw [← labels,← cut.order.labels,nil]; rfl)).symm

/-- The post-edit log must be a prefix of the actual run. This fixes the
solver output as well as the order of independent edits at the same time. -/
theorem eventProfile_replace (prev : d.A.Chosen d.γ n t x F s) (hp : p ∈ s)
    (rule : d.A.tracker.solve t x F p k H) (sub : k.log <+: z.data.log) :
    z.eventProfile H (s.erase p) k.entries = z.eventProfile F s x.entries := by
  have step : x.log <+: k.log ∧ F.Local H (F.site p.1 0) := by
    obtain ⟨g,new,sol,rfl,rfl⟩ := rule
    obtain ⟨_,_,pack⟩ := sol.packet
    exact ⟨⟨_,rfl⟩,pack.local_result (prev.forget.pending.incoming _ hp)⟩
  have next := prev.replace hp rule step.2
  rw [z.eventProfile_endpoint next sub (next.endpoint _),
    z.eventProfile_endpoint prev (step.1.trans sub) (prev.endpoint _)]
  exact prev.profile_replace hp rule _ _

/-- Read either side of a ticket directly from its occurrence in the log,
with the unresolved pairs reconstructed from the preceding tickets. -/
theorem eventProfile_ticket (he : e ∈ z.data.log) :
    z.eventProfile (e.after d.A) ((Ticket.pendingAt z.data e).erase e.pair) e.next =
      z.eventProfile e.before (Ticket.pendingAt z.data e) e.trace :=
  Clock.fullProfile_ticket z.history.forget he (z.fallback_of_empty he)

/-- From the first arrival through any prefix of its simultaneous group,
the intrinsic profile agrees pointwise with the landing word. -/
theorem eventProfile_group (run : d.A.Chosen d.γ n t x F s) (sub : x.log <+: z.data.log)
    (split : x.log = prior ++ e :: rest) (time : e.time = t)
    (past : ∀ b ∈ prior, b.time < e.time)
    (ord : Order e.before (nominal G d.A.c e.trace) (e.before.arrivals 0) y l)
    (path : Chain e.trace a l a) :
    z.eventProfile F s x.entries = chainProfile y l e.trace a := by
  rw [z.eventProfile_endpoint run sub (run.endpoint _)]
  exact run.profile_group split time past ord path _

end Driver.End
end Cycle
end PeriodicEuler
end
end
