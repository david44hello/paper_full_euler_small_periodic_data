-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabLanding
public import PeriodicEuler.SlabPacket

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {x t γ : ℝ} {i n : ℕ} {F : Scene ℕ} {s : Pending} {k : Family}
    {e : Ticket} {h : Memory}

/-- At a pending site, the particular incoming wave is still present.
At a processed site, at most one wave of its family survives. -/
structure Through (F : Scene ℕ) (f : Data) (s : Pending) (k : Family) (x : ℝ) (i : ℕ) : Prop where
  waiting : ∀ p ∈ s, F.site p.1 0 = x → AtSound F f k x i
  doneAt : (∀ p ∈ s, F.site p.1 0 ≠ x) →
    ∀ j l, AtSound F f k x j → AtSound F f k x l → j = l

theorem Through.step (h : Through e.before e.trace s k x i)
    (live : e.before.Pending s) (hp : e.pair ∈ s) (valid : e.Valid A)
    (hk : k = .fast ∨ k = .slow) :
    Through (e.after A) e.next (s.erase e.pair) k x i := by
  have rest (p : ℕ × ℕ) (mem : p ∈ s.erase e.pair) :
      (e.after A).site p.1 0 = e.before.site p.1 0 ∧ e.before.site p.1 0 ≠ e.site := by
    obtain ⟨ne,hp'⟩ := Finset.mem_erase.mp mem
    have other : e.before.site p.1 0 ≠ e.site := fun eq => ne (live.distinct hp' hp eq)
    exact ⟨((live.incoming p hp').keep valid.localStep other).2,other⟩
  constructor
  · intro p mem eq
    have site := (rest p mem).1.symm.trans eq
    exact (valid.bystander_iff (site ▸ (rest p mem).2 : x ≠ e.site)).mpr
      (h.waiting p (Finset.mem_of_mem_erase mem) site)
  intro done j l hj hl
  by_cases eq : x = e.site
  · subst x
    exact valid.at_most_one hk (h.waiting e.pair hp rfl) hj hl
  refine h.doneAt ?_ j l ((valid.bystander_iff eq).mp hj) ((valid.bystander_iff eq).mp hl)
  intro p mem he
  have kept := Finset.mem_erase.mpr ⟨show p ≠ e.pair from by
    rintro rfl
    exact eq he.symm,mem⟩
  exact done p kept ((rest p kept).1.trans he)

/-- Induct through the actual group, including mixed splices. A tie
at a different point cannot disconnect a sound label from its site. -/
theorem Clock.Chosen.through {prior rest : List Ticket}
    (run : A.Chosen γ n t h F s) (split : h.log = prior ++ e :: rest)
    (time : e.time = t) (past : ∀ a ∈ prior, a.time < e.time)
    (hk : k = .fast ∨ k = .slow)
    (initial : Through e.before e.trace (e.before.arrivals 0) k x i) :
    Through F h.entries s k x i := by
  induction run generalizing rest with
  | start => simp [tracker] at split
  | @fly _ t δ h _ _ prev _ first _ _ =>
    have le := prev.history.past e (by rw [split]; simp)
    exact ((le.trans_lt (lt_add_of_pos_right t first.pos)).ne time).elim
  | @replace _ t h _ F _ s p prev hp rule loc ih =>
    obtain ⟨g,new,solver,rfl,rfl⟩ := rule
    let last : Ticket := ⟨t,F,p,h.entries,g,new⟩
    have valid : last.Valid A :=
      ⟨⟨prev.history.started ⟨_,hp⟩,(prev.forget.clock zero_le_one).2⟩,
        prev.forget.pending.incoming _ hp,solver,loc⟩
    change h.log ++ [last] = prior ++ e :: rest at split
    refine Through.step (e := last) ?_ prev.forget.pending hp valid hk
    cases rest using List.reverseRecOn with
    | nil =>
      have eq : last = e ∧ h.log = prior := by simpa using congrArg List.reverse split
      obtain ⟨rfl,rfl⟩ := eq
      have e₀ : F.arrivals 0 = s :=
        (Ticket.earlier (F := F) past).symm.trans (Clock.pending_eq prev.forget ⟨_,hp⟩)
      change Through F h.entries s k x i
      rw [← e₀]
      exact initial
    | append_singleton rest b =>
      rw [← List.cons_append, ← List.append_assoc] at split
      have prevSplit : h.log = prior ++ e :: rest := by
        simpa only [List.dropLast_concat] using congrArg List.dropLast split
      exact ih prevSplit time

namespace Driver.End.FlightAt
variable {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {a b τ : ℝ} (f : z.FlightAt a) (g : z.FlightAt b)

theorem one_at (ticket : τ ∈ z.ticketTimes)
    (hf : τ ∈ Ioc f.u (f.u + f.Δ)) (hg : τ ∈ Ico g.u (g.u + g.Δ))
    (hk : k = .fast ∨ k = .slow)
    (arrival : AtSound ((f.F.withSpeeds f.v).move f.Δ) f.x.entries k x i) :
    ∀ j l, AtSound g.F g.x.entries k x j → AtSound g.F g.x.entries k x l → j = l := by
  obtain ⟨_,right,e,rest,split,tm,before,trace,_⟩ := f.slab_landing g ticket hf hg
  have past (p : Ticket) (hp : p ∈ f.x.log) : p.time < e.time :=
    (f.depart.history.past p hp).trans_lt (hf.1.trans_eq tm.symm)
  have initial : Through e.before e.trace (e.before.arrivals 0) k x i := by
    rw [before,trace]
    exact ⟨fun _ _ _ => arrival,
      fun clear j l hj hl => f.landing_unique clear j hj.1 hj.2.1 l hl.1 hl.2.1⟩
  exact (g.depart.through split (tm.trans right.symm) past hk initial).doneAt (by simp)

end Driver.End.FlightAt
end Cycle

end PeriodicEuler
end
end
