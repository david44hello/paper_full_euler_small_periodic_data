-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTrace

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle

open FreeFlight BornTags.History
set_option autoImplicit false

variable {G : Gas} {b : State} {m : GasSolver G b} {A : Clock m}
  {γ t η : ℝ} {F : Scene ℕ} {n : ℕ} {x : Memory} {s : Pending}

/-- Filter the live labels before forgetting them. Equal signed strengths
on distinct physical labels are counted separately. -/
def signedRoster (F : Scene ℕ) (f : Data) : Multiset ℝ :=
  (F.labels.filter fun i => (f i).kind.isSome).val.map F.σ

theorem signedRoster_launch (G : Gas) (l : List LaunchSpeeds.Front) :
    signedRoster (LaunchSpeeds.scene G l) (launchData l) =
      Finiteness.Roster.values (launchRoster G l) := by
  simp [signedRoster,launchData,Finiteness.Roster.values,launchRoster]

private def occurrence (e : Entry) (σ : ℝ) : Multiset ℝ :=
  if e.kind.isSome then {σ} else 0

private theorem signedRoster_sum (F : Scene ℕ) (f : Data) :
    signedRoster F f = ∑ i ∈ F.labels, occurrence (f i) (F.σ i) := by
  unfold occurrence signedRoster
  rw [← Finset.sum_filter,Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton _).symm.trans (by rw [Multiset.map_map]; rfl)

private theorem packet_sum (g : Data) {new : List ℕ} (nd : new.Nodup) :
    (∑ i ∈ new.toFinset, occurrence (g i) (g i).strength) =
      ↑((Physical.waves g new).map Prod.snd) := by
  induction new with
  | nil => simp [Physical.waves]
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ne),ih nd]
    cases h : (g i).kind <;> simp [occurrence,Entry.strength,Physical.waves,h]

namespace Ticket
variable {e : Ticket} {a : FirstStep.Pair A.D A.ε}

/-- Erase the two distinct incoming names. Freshness ensures the same
remaining occurrences survive the splice on the outgoing side. -/
private theorem Valid.split_rosters (h : e.Valid A) :
    ∃ w : Multiset ℝ,
      signedRoster e.before e.trace =
        occurrence (e.trace e.pair.1) (e.before.σ e.pair.1) +
        occurrence (e.trace e.pair.2) (e.before.σ e.pair.2) + w ∧
      signedRoster (e.after A) e.next =
        ↑((Physical.waves e.packet e.names).map Prod.snd) + w := by
  obtain ⟨_,_,packet⟩ := h.solver.packet
  let rest := (e.before.labels.erase e.pair.1).erase e.pair.2
  have old {i : ℕ} (hi : i ∈ rest) : i ∉ e.names :=
    packet.old (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have apart : Disjoint rest e.names.toFinset :=
    Finset.disjoint_left.mpr fun _ hi hj => old hi (List.mem_toFinset.mp hj)
  refine ⟨∑ i ∈ rest, occurrence (e.trace i) (e.before.σ i),?_,?_⟩
  · have second : e.pair.2 ∈ e.before.labels.erase e.pair.1 :=
      Finset.mem_erase.mpr ⟨fun eq => h.incoming.faster.ne (congrArg e.before.speed eq),
        h.incoming.right⟩
    rw [signedRoster_sum,← Finset.add_sum_erase _ _ h.incoming.left,
      ← Finset.add_sum_erase _ _ second,add_assoc]
  · rw [signedRoster_sum]
    change (∑ i ∈ rest ∪ e.names.toFinset, occurrence (e.next i) ((e.after A).σ i)) = _
    rw [Finset.sum_union apart,add_comm,← packet_sum e.packet packet.unique]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun i hi => by
        simp only [after,result,replace,next,splice,ite_eq_left (List.mem_toFinset.mp hi)]
    · exact Finset.sum_congr rfl fun i hi => by
        simp only [after,result,replace,next,splice,ite_eq_right (old hi)]

/-- A mixed crossing transmits just the second incoming strength. -/
theorem Valid.signed_mixed (h : e.Valid A) (hp : e.physical = false) :
    signedRoster (e.after A) e.next = signedRoster e.before e.trace := by
  obtain ⟨w,pre,post⟩ := h.split_rosters
  obtain ⟨y,jump,wave,names,packet,out⟩ := h.extra hp
  have strength : y.2 = e.before.σ e.pair.2 := by
    simpa only [Mixed.output,Mixed.physical,Entry.strength] using out.signed
  rw [post,pre,names,packet]
  simp [Physical.waves,Mixed.names,Mixed.output,occurrence,jump,wave,strength]

/-- The incoming row can use the provisional legality tolerance. The
signed replacement always uses the clock's original splitting mesh. -/
theorem Valid.signed (h : e.Valid A) (row : StateRow G b A.c η e.before s e.trace)
    (read : PairRead A e a) :
    SignedStep A.ε (a.choose A.θ) (signedRoster e.before e.trace)
      (signedRoster (e.after A) e.next) := by
  obtain ⟨w,pre,post⟩ := h.split_rosters
  rw [pre,post,row.strength _ h.incoming.left,row.strength _ h.incoming.right]
  simpa only [occurrence,read.left,read.right,Option.isSome_some,ite_true] using
    read.result.signed w

theorem Valid.signed_binary (h : e.Valid A) (row : StateRow G b A.c η e.before s e.trace)
    (hp : e.physical) :
    ∃ a, PairRead A e a ∧ SignedStep A.ε (a.choose A.θ) (signedRoster e.before e.trace)
      (signedRoster (e.after A) e.next) := by
  obtain ⟨a,read⟩ := h.pair hp
  exact ⟨a,read,h.signed row read⟩

/-- Row zero is the launch. Each subsequent row is read from the
outgoing scene of the corresponding physical ticket. -/
def signedRows (A : Clock m) (es : List Ticket) : ℕ → Multiset ℝ
  | 0 => signedRoster A.scene A.entries
  | i+1 => if hi : i < es.length then signedRoster (es[i].after A) es[i].next else 0

theorem signedRows_zero (A : Clock m) (es : List Ticket) :
    signedRows A es 0 = signedRoster A.scene A.entries := rfl

variable {es : List Ticket} {i : ℕ}

theorem signedRows_succ (A : Clock m) (hi : i < es.length) :
    signedRows A es (i+1) = signedRoster (es[i].after A) es[i].next := by
  rw [signedRows,dite_eq_left hi]

private theorem signedRows_append (A : Clock m) (e : Ticket) (hi : i ≤ es.length) :
    signedRows A (es ++ [e]) i = signedRows A es i := by
  cases i with
  | zero => rfl
  | succ i =>
    have lt : i < es.length := hi
    rw [signedRows_succ A (by simp; omega),List.getElem_append_left lt,signedRows_succ A lt]

/-- Even across intervening flights and mixed crossings, the next input
equals the preceding output. The signed edit works for any reading of
the actual pair, including the one selected by the caller. -/
structure SignedPath (A : Clock m) (es : List Ticket) (finish : Multiset ℝ) : Prop where
  last : signedRows A es es.length = finish
  step : ∀ i (hi : i < es.length),
    signedRows A es i = signedRoster es[i].before es[i].trace ∧
    ∀ a, PairRead A es[i] a → SignedStep A.ε (a.choose A.θ)
      (signedRows A es i) (signedRows A es (i+1))

private theorem SignedPath.append (path : SignedPath A es (signedRoster e.before e.trace))
    (h : e.Valid A) (row : StateRow G b A.c η e.before s e.trace) :
    SignedPath A (es ++ [e]) (signedRoster (e.after A) e.next) := by
  have last : signedRows A (es ++ [e]) (es.length + 1) = signedRoster (e.after A) e.next := by
    rw [signedRows_succ A (by simp)]
    simp
  refine ⟨by simpa using last,?_⟩
  intro i hi
  simp only [List.length_append,List.length_singleton,Nat.lt_succ_iff] at hi
  rw [signedRows_append A e hi]
  rcases hi.eq_or_lt with rfl | lt
  · rw [path.last,last,List.getElem_append_right le_rfl]
    simp only [Nat.sub_self,List.getElem_cons_zero,true_and]
    exact fun _ read => h.signed row read
  · rw [List.getElem_append_left lt,signedRows_append A e lt]
    exact path.step i lt

end Ticket

/-- Project the entire tracker prefix to its physical subsequence. The
terminal row includes any final mixed edits or flight. -/
theorem Clock.prefix_signed_path (h : A.tracker.Prefix 1 n t x F s) :
    Ticket.SignedPath A (Ticket.steps x) (signedRoster F x.entries) := by
  induction h with
  | start =>
    change Ticket.SignedPath A [] (signedRoster A.scene A.entries)
    exact ⟨rfl,by simp⟩
  | fly _ _ _ _ ih => exact ih
  | @replace n t x y F H s p prev hp rule loc ih =>
    obtain ⟨g,new,sol,rfl,rfl⟩ := rule
    let e : Ticket := ⟨t,F,p,x.entries,g,new⟩
    have live : e.Valid A :=
      ⟨⟨(prefix_history prev).started ⟨p,hp⟩,(prev.clock zero_le_one).2⟩,
        prev.pending.incoming p hp,sol,loc⟩
    change Ticket.SignedPath A ((x.log ++ [e]).filter Ticket.physical)
      (signedRoster (e.after A) e.next)
    rw [List.filter_append]
    cases phys : e.physical with
    | false =>
      rw [live.signed_mixed phys]
      simpa [phys,Ticket.steps] using ih
    | true =>
      obtain ⟨η,row⟩ := (invariant prev).2.2
      simpa [phys,Ticket.steps] using Ticket.SignedPath.append ih live row

theorem Clock.Chosen.signed_path (h : A.Chosen γ n t x F s) :
    Ticket.SignedPath A (Ticket.steps x) (signedRoster F x.entries) :=
  prefix_signed_path h.forget

theorem Clock.Chosen.signed_step (h : A.Chosen γ n t x F s)
    {i : ℕ} (hi : i < (Ticket.steps x).length) :
    ∃ a, Ticket.PairRead A (Ticket.steps x)[i] a ∧
      SignedStep A.ε (a.choose A.θ) (Ticket.signedRows A (Ticket.steps x) i)
        (Ticket.signedRows A (Ticket.steps x) (i+1)) := by
  have mem := List.mem_filter.mp (List.getElem_mem hi)
  obtain ⟨a,read⟩ := (h.history.valid _ mem.1).pair mem.2
  exact ⟨a,read,(h.signed_path.step i hi).2 a read⟩

end Cycle
end PeriodicEuler
end
end
