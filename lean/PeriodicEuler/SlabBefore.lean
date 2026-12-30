-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabPropagation

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle
open FreeFlight
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {γ t : ℝ} {n : ℕ} {h : Memory} {F : Scene ℕ} {s : Pending} {a e : Ticket}

private def ReadsEntry (F : Scene ℕ) (f : Data) (x : ℝ) (i : ℕ) (v : Entry) : Prop :=
  i ∈ F.labels ∧ F.site i 0 = x ∧ f i = v

/-- At another site even the two side states survive the splice. -/
private theorem entry_away (valid : e.Valid A) {x : ℝ} (away : x ≠ e.site)
    (i : ℕ) (v : Entry) :
    ReadsEntry (e.after A) e.next x i v ↔ ReadsEntry e.before e.trace x i v := by
  obtain ⟨_,_,pack⟩ := valid.solver.packet
  constructor
  · rintro ⟨live,site,entry⟩
    obtain ⟨old,eq⟩ := valid.localStep.away i live (site ▸ away)
    rw [Ticket.next,splice,ite_eq_right (pack.old old)] at entry
    exact ⟨old,eq.symm.trans site,entry⟩
  rintro ⟨old,site,entry⟩
  obtain ⟨live,eq,_⟩ := valid.localStep.keep i old (site ▸ away)
  refine ⟨live,eq.trans site,?_⟩
  rwa [Ticket.next,splice,ite_eq_right (pack.old old)]

/-- Compare both ends of a sequence of simultaneous edits with each individual
edit. Sites still waiting for their edit agree with the initial scene. -/
private structure GroupEntries (A : Clock m) (a : Ticket) (l : List Ticket)
    (F : Scene ℕ) (f : Data) : Prop where
  event : ∀ e ∈ l, ∀ i v,
    (ReadsEntry a.before a.trace e.site i v ↔ ReadsEntry e.before e.trace e.site i v) ∧
    (ReadsEntry F f e.site i v ↔ ReadsEntry (e.after A) e.next e.site i v)
  away : ∀ x, (∀ e ∈ l, e.site ≠ x) → ∀ i v,
    ReadsEntry a.before a.trace x i v ↔ ReadsEntry F f x i v

private theorem GroupEntries.step {l : List Ticket}
    (prev : GroupEntries A a l e.before e.trace) (valid : e.Valid A)
    (fresh : ∀ b ∈ l, b.site ≠ e.site) :
    GroupEntries A a (l ++ [e]) (e.after A) e.next := by
  constructor
  · intro b hb i v
    rcases List.mem_append.mp hb with old | last
    · obtain ⟨before,after⟩ := prev.event b old i v
      exact ⟨before,(entry_away valid (fresh b old) i v).trans after⟩
    rw [List.mem_singleton.mp last]
    exact ⟨prev.away e.site fresh i v,Iff.rfl⟩
  intro x away i v
  exact (prev.away x (fun b hb => away b (List.mem_append_left _ hb)) i v).trans
    (entry_away valid (away e (by simp)).symm i v).symm

/-- The suffix starting at any ticket of the current group has distinct
sites, since the last pending pair is still available before its edit. -/
private theorem group_entries {prior rest : List Ticket}
    (run : A.Chosen γ n t h F s) (split : h.log = prior ++ a :: rest)
    (time : a.time = t) : GroupEntries A a (a :: rest) F h.entries := by
  induction run generalizing rest with
  | start => simp [Clock.tracker] at split
  | @fly _ t δ h _ _ prev _ first _ _ =>
    have le := prev.history.past a (by rw [split]; simp)
    exact ((le.trans_lt (lt_add_of_pos_right t first.pos)).ne time).elim
  | @replace _ t h _ F _ s p prev hp rule loc ih =>
    obtain ⟨g,new,solver,rfl,rfl⟩ := rule
    let last : Ticket := ⟨t,F,p,h.entries,g,new⟩
    have valid : last.Valid A :=
      ⟨⟨prev.history.started ⟨_,hp⟩,(prev.forget.clock zero_le_one).2⟩,
        prev.forget.pending.incoming _ hp,solver,loc⟩
    change h.log ++ [last] = prior ++ a :: rest at split
    cases rest using List.reverseRecOn with
    | nil =>
      have eq : last = a ∧ h.log = prior := by simpa using congrArg List.reverse split
      obtain ⟨rfl,_⟩ := eq
      have empty : GroupEntries A last [] last.before last.trace :=
        ⟨by simp,fun _ _ _ _ => Iff.rfl⟩
      exact empty.step valid (by simp)
    | append_singleton rest b =>
      rw [← List.cons_append,← List.append_assoc] at split
      have eq : last = b ∧ h.log = prior ++ a :: rest := by
        simpa using congrArg List.reverse split
      obtain ⟨rfl,cut⟩ := eq
      refine (ih cut time).step valid ?_
      intro e he same
      have mem : e ∈ h.log := by rw [cut]; exact List.mem_append_right _ he
      have le : a.time ≤ e.time := by
        rcases List.mem_cons.mp he with rfl | tail
        · exact le_rfl
        have ord := prev.history.order
        rw [cut,List.pairwise_append,List.pairwise_cons] at ord
        exact (ord.2.1.1 e tail).1
      exact prev.history.available p hp e mem
        (Prod.ext (le_antisymm (prev.history.past e mem) (time.symm.trans_le le)) same)

namespace Driver.End.FlightAt
variable {initial : Profile} {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {u τ x : ℝ} (f : z.FlightAt t) (g : z.FlightAt u)

/-- Read the untouched input of any ticket directly at the incoming landing. -/
theorem slab_before (he : e ∈ z.data.log) (hf : e.time ∈ Ioc f.u (f.u + f.Δ))
    (i : ℕ) (v : Entry) :
    i ∈ ((f.F.withSpeeds f.v).move f.Δ).labels ∧
      ((f.F.withSpeeds f.v).move f.Δ).site i 0 = e.site ∧ f.x.entries i = v ↔
    i ∈ e.before.labels ∧ e.before.site i 0 = e.site ∧ e.trace i = v := by
  have ticket := z.mem_ticketTimes.mpr ⟨e,he,rfl⟩
  obtain ⟨_,a,_,split,time,before,trace⟩ := f.landing_ticket ticket hf
  obtain ⟨_,y,_,rest,run,sub,cut⟩ := z.closed_at_split split
  have mem : e ∈ y.log := by rw [← group_log run sub,time]; simp [he]
  rw [cut] at mem
  have here := (List.mem_append.mp mem).resolve_left fun old =>
    hf.1.not_ge (f.depart.history.past e old)
  have read := ((group_entries run cut rfl).event e here i v).1
  rw [before,trace] at read
  exact read

/-- Later simultaneous edits preserve the output at this ticket's site. -/
theorem slab_after (he : e ∈ z.data.log) (hg : e.time ∈ Ico g.u (g.u + g.Δ))
    (i : ℕ) (v : Entry) :
    i ∈ g.F.labels ∧ g.F.site i 0 = e.site ∧ g.x.entries i = v ↔
    i ∈ (e.after d.A).labels ∧ (e.after d.A).site i 0 = e.site ∧ e.next i = v := by
  have ticket := z.mem_ticketTimes.mpr ⟨e,he,rfl⟩
  have time := le_antisymm ((g.ticket_outside ticket).resolve_right hg.2.not_ge) hg.1
  have mem : e ∈ g.x.log := by
    rw [← group_log g.depart g.land.prefix,← time]
    simp [he]
  obtain ⟨prior,rest,eq⟩ := List.append_of_mem mem
  have cut : g.x.log = prior ++ e :: rest := by simpa only [List.append_assoc] using eq
  exact ((group_entries g.depart cut time).event e List.mem_cons_self i v).2

/-- A site with no ticket in the group has the same live entries on both flights. -/
theorem slab_away (ticket : τ ∈ z.ticketTimes) (hf : τ ∈ Ioc f.u (f.u + f.Δ))
    (hg : τ ∈ Ico g.u (g.u + g.Δ)) (away : ∀ e ∈ z.data.log, e.time = τ → e.site ≠ x)
    (i : ℕ) (v : Entry) :
    i ∈ ((f.F.withSpeeds f.v).move f.Δ).labels ∧
      ((f.F.withSpeeds f.v).move f.Δ).site i 0 = x ∧ f.x.entries i = v ↔
    i ∈ g.F.labels ∧ g.F.site i 0 = x ∧ g.x.entries i = v := by
  obtain ⟨_,start,a,rest,split,time,before,trace,times⟩ := f.slab_landing g ticket hf hg
  have free (e : Ticket) (he : e ∈ a :: rest) : e.site ≠ x := by
    apply away e (g.land.prefix.subset (by rw [split]; exact List.mem_append_right _ he))
    rcases List.mem_cons.mp he with rfl | tail
    · exact time
    exact times e tail
  have read := (group_entries g.depart split (time.trans start.symm)).away x free i v
  rw [before,trace] at read
  exact read

end Driver.End.FlightAt
end Cycle
end PeriodicEuler
end
end
