-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTrace

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle
open FreeFlight

variable {G : Gas} {base : State} {m : GasSolver G base}
  {A : Clock m} {γ t d : ℝ} {F H : Scene ℕ} {f : Data}
  {n : ℕ} {x : Memory} {s : Pending} {a b : Ticket}

/-- One flight to the first collision group. The destination scene records
the actual speed function used for the whole flight. -/
structure Clock.Flight (A : Clock m) (γ : ℝ) (F : Scene ℕ) (f : Data)
    (d : ℝ) (H : Scene ℕ) (s : Pending) : Prop where
  tune : SafeAdjustment G A.c γ A.ε F f H.speed
  first : (F.withSpeeds H.speed).First d
  moved : H = (F.withSpeeds H.speed).move d
  pending : s = (F.withSpeeds H.speed).arrivals d

theorem Clock.Flight.nonempty (h : A.Flight γ F f d H s) : s.Nonempty :=
  h.pending.symm ▸ h.first.hit

/-- The second ticket reads the entire splice, including the side states of
every bystander. Only the first edit of a new group requires a flight. -/
structure Ticket.Linked (A : Clock m) (γ : ℝ) (a b : Ticket) : Prop where
  trace : b.trace = a.next
  scene : (b.time = a.time ∧ b.before = a.after A) ∨
    ∃ s, b.pair ∈ s ∧ A.Flight γ (a.after A) a.next (b.time - a.time) b.before s

theorem Ticket.Linked.same (h : Ticket.Linked A γ a b) (eq : a.time = b.time) :
    b.before = a.after A := by
  rcases h.scene with same | ⟨_,_,flight⟩
  · exact same.2
  exact ((sub_pos.mp flight.first.pos).ne eq).elim

theorem Ticket.Linked.later (h : Ticket.Linked A γ a b) (lt : a.time < b.time) :
    ∃ s, b.pair ∈ s ∧ A.Flight γ (a.after A) a.next (b.time - a.time) b.before s :=
  h.scene.resolve_left fun same => lt.ne same.1.symm

/-- The log includes both physical and mixed replacements. A prefix may
stop just after flying, while all arrivals still await processing. -/
structure Links (A : Clock m) (γ t : ℝ) (x : Memory) (F : Scene ℕ) (s : Pending) : Prop where
  initial : ∀ e ∈ x.log.head?, e.trace = A.entries ∧
    ∃ r, e.pair ∈ r ∧ A.Flight γ A.scene A.entries e.time e.before r
  chain : x.log.IsChain (Ticket.Linked A γ)
  middle : ∀ e ∈ x.log, (e.trace e.pair.1).right = (e.trace e.pair.2).left
  empty : x.log = [] → x.entries = A.entries ∧
    ((t = 0 ∧ F = A.scene ∧ s = ∅) ∨ A.Flight γ A.scene A.entries t F s)
  terminal : ∀ e ∈ x.log.getLast?, x.entries = e.next ∧
    ((t = e.time ∧ F = e.after A) ∨ A.Flight γ (e.after A) e.next (t - e.time) F s)

/-- With no arrivals pending, the prefix ends exactly at the last edit
(or at launch if there has been no edit). -/
theorem Links.closed (h : Links A γ t x F ∅) :
    (x.log = [] → x.entries = A.entries ∧ t = 0 ∧ F = A.scene) ∧
    ∀ e ∈ x.log.getLast?, x.entries = e.next ∧ t = e.time ∧ F = e.after A := by
  constructor
  · intro nil
    obtain ⟨data,⟨time,scene,_⟩|flight⟩ := h.empty nil
    · exact ⟨data,time,scene⟩
    exact (Finset.not_nonempty_empty flight.nonempty).elim
  intro e he
  obtain ⟨data,same|flight⟩ := h.terminal e he
  · exact ⟨data,same⟩
  exact (Finset.not_nonempty_empty flight.nonempty).elim

theorem Clock.Chosen.links (h : A.Chosen γ n t x F s) : Links A γ t x F s := by
  induction h with
  | start =>
    change Links A γ 0 ⟨A.entries,[]⟩ A.scene ∅
    constructor <;> simp
  | @fly n t d x F v prev tune first _ ih =>
    have flight : A.Flight γ F x.entries d ((F.withSpeeds v).move d)
        ((F.withSpeeds v).arrivals d) := ⟨tune,first,rfl,rfl⟩
    refine ⟨ih.initial,ih.chain,ih.middle,?_,?_⟩
    · intro nil
      obtain ⟨data,time,scene⟩ := ih.closed.1 nil
      refine ⟨data,.inr ?_⟩
      rwa [time,zero_add,← scene,← data]
    intro e he
    obtain ⟨data,time,scene⟩ := ih.closed.2 e he
    refine ⟨data,.inr ?_⟩
    rwa [← time,add_sub_cancel_left,← scene,← data]
  | @replace n t x y F H s p prev hp rule _ ih =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    let e : Ticket := ⟨t,F,p,x.entries,g,new⟩
    change Links A γ t ⟨e.next,x.log ++ [e]⟩ (e.after A) (s.erase p)
    refine ⟨?_,ih.chain.append (.singleton e) ?_,?_,?_,?_⟩
    · intro a ha
      by_cases nil : x.log = []
      · change a ∈ (x.log ++ [e]).head? at ha
        rw [nil,List.nil_append,List.head?_cons,Option.mem_some_iff] at ha
        subst a
        obtain ⟨data,⟨_,_,rfl⟩|flight⟩ := ih.empty nil
        · exact (Finset.notMem_empty _ hp).elim
        exact ⟨data,s,hp,flight⟩
      exact ih.initial a (by rwa [List.head?_append_of_ne_nil _ nil] at ha)
    · intro a ha b hb
      obtain rfl := Option.mem_some_iff.mp (show b ∈ some e from hb)
      obtain ⟨data,same|flight⟩ := ih.terminal a ha
      · exact ⟨data,.inl same⟩
      exact ⟨data,.inr ⟨s,hp,flight⟩⟩
    · intro a ha
      rcases List.mem_append.mp ha with old|single
      · exact ih.middle a old
      rw [List.mem_singleton.mp single]
      obtain ⟨_,row⟩ := (Clock.invariant prev.forget).2.2
      exact row.cyclic.middle prev.forget.pending hp
    · simp
    intro a ha
    change a ∈ (x.log ++ [e]).getLast? at ha
    simp only [List.getLast?_concat,Option.mem_some_iff] at ha
    subst a
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩

theorem Clock.Chosen.consecutive (h : A.Chosen γ n t x F s)
    {l r : List Ticket} (split : x.log = l ++ a :: b :: r) :
    Ticket.Linked A γ a b :=
  List.isChain_iff_forall_rel_of_append_cons_cons.mp h.links.chain split

theorem Clock.Chosen.link_getElem (h : A.Chosen γ n t x F s)
    (i : ℕ) (hi : i + 1 < x.log.length) :
    Ticket.Linked A γ x.log[i] x.log[i+1] :=
  List.isChain_iff_getElem.mp h.links.chain i hi

/-- The last flight of a completed run has no arrivals, even at its right endpoint. -/
structure Clock.ClearFlight (A : Clock m) (γ : ℝ) (F : Scene ℕ) (f : Data)
    (d : ℝ) (H : Scene ℕ) : Prop where
  positive : 0 < d
  tune : SafeAdjustment G A.c γ A.ε F f H.speed
  clear : (F.withSpeeds H.speed).Clear d
  moved : H = (F.withSpeeds H.speed).move d

/-- The final scene comes directly from the last splice, or from launch
if the entire run is free of encounters. -/
theorem Clock.Ends.terminal (h : A.Ends γ n x H) :
    (x.log = [] → x.entries = A.entries ∧ A.ClearFlight γ A.scene A.entries 1 H) ∧
    ∀ e ∈ x.log.getLast?, x.entries = e.next ∧
      ((e.time = 1 ∧ H = e.after A) ∨ A.ClearFlight γ (e.after A) e.next (1 - e.time) H) := by
  obtain ⟨t,F,run,finish⟩ := h
  have final : (t = 1 ∧ H = F) ∨ A.ClearFlight γ F x.entries (1 - t) H := by
    rcases finish with same | ⟨lt,v,tune,clear,rfl⟩
    · exact .inl same
    exact .inr ⟨sub_pos.mpr lt,tune,clear,rfl⟩
  obtain ⟨empty,last⟩ := run.links.closed
  constructor
  · intro nil
    obtain ⟨data,time,scene⟩ := empty nil
    rw [time,scene,data,sub_zero] at final
    exact ⟨data,final.resolve_left fun bad => zero_ne_one bad.1⟩
  intro e he
  obtain ⟨data,time,scene⟩ := last e he
  rw [time,scene,data] at final
  exact ⟨data,final⟩

end Cycle
end PeriodicEuler
end
end
