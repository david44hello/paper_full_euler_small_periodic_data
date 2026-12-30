-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTrace

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle
open PrefixLink.CrossingGeometry
set_option autoImplicit false

/-- A live label at the given site with a signed wave of family k. -/
def AtSound (F : FreeFlight.Scene ℕ) (f : Cycle.Data) (k : PrefixLink.CrossingGeometry.Family)
    (x : ℝ) (i : ℕ) : Prop :=
  i ∈ F.labels ∧ F.site i 0 = x ∧ ∃ a : ℝ, (f i).kind = some (k,a)

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m} {e : Ticket}

/-- A splice leaves each label and its family unchanged away from the meeting. -/
theorem Ticket.Valid.bystander_iff (h : e.Valid A) {k : Family} {x : ℝ} {i : ℕ}
    (hx : x ≠ e.site) :
    AtSound (e.after A) e.next k x i ↔ AtSound e.before e.trace k x i := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  constructor
  · rintro ⟨hi,site,kind⟩
    obtain ⟨old,eq⟩ := h.localStep.away i hi (site ▸ hx)
    rw [Ticket.next,splice,ite_eq_right (pack.old old)] at kind
    exact ⟨old,eq.symm.trans site,kind⟩
  rintro ⟨hi,site,kind⟩
  obtain ⟨live,eq,_⟩ := h.localStep.keep i hi (site ▸ hx)
  refine ⟨live,eq.trans site,?_⟩
  rwa [Ticket.next,splice,ite_eq_right (pack.old hi)]

private theorem packet_member (h : e.Valid A) {k : Family} {i : ℕ}
    (hi : AtSound (e.after A) e.next k e.site i) :
    i ∈ e.names ∧ ∃ a : ℝ, (e.packet i).kind = some (k,a) := by
  obtain ⟨live,site,kind⟩ := hi
  have mem : i ∈ e.names := by
    rcases Finset.mem_union.mp live with old | fresh
    · obtain ⟨two,rest⟩ := Finset.mem_erase.mp old
      obtain ⟨one,orig⟩ := Finset.mem_erase.mp rest
      obtain ⟨_,_,pack⟩ := h.solver.packet
      have eq : e.before.site i 0 = e.site := by
        simpa [Ticket.after,result,replace,pack.old orig] using site
      exact ((h.incoming.only i orig eq).elim one two).elim
    exact List.mem_toFinset.mp fresh
  rw [Ticket.next,splice,ite_eq_left mem] at kind
  exact ⟨mem,kind⟩

private theorem family_length (h : e.Valid A) {k : Family} (hk : k ≠ .contact) {i : ℕ}
    (hi : AtSound e.before e.trace k e.site i) :
    (Physical.family e.packet e.names k).length ≤ 1 := by
  cases hp : e.physical with
  | false =>
    obtain ⟨y,_,_,names,output,_⟩ := h.extra hp
    by_cases same : y.1 = k <;>
      simp [Physical.family,Physical.waves,names,output,Mixed.names,Mixed.output,same]
  | true =>
    obtain ⟨a,p⟩ := h.pair hp
    obtain ⟨live,site,b,kind⟩ := hi
    have present : ¬ (a.first.1 ≠ k ∧ a.next.1 ≠ k) := by
      rintro ⟨one,two⟩
      rcases h.incoming.only i live site with rfl | rfl
      · rw [p.left] at kind
        exact one (congrArg Prod.fst (Option.some.inj kind))
      rw [p.right] at kind
      exact two (congrArg Prod.fst (Option.some.inj kind))
    rw [p.result.roster.family_eq,a.split_rule _ hk,ite_eq_right present,InitialFans.single]
    split <;> simp

private theorem eq_of_short_list {s : List ℕ} {j l : ℕ} (len : s.length ≤ 1)
    (hj : j ∈ s) (hl : l ∈ s) : j = l := by
  have pos : 0 < s.length := List.length_pos_iff_exists_mem.mpr ⟨j,hj⟩
  obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp (le_antisymm len pos)
  exact (List.mem_singleton.mp hj).trans (List.mem_singleton.mp hl).symm

/-- A sound family already present at the meeting cannot split there. -/
theorem Ticket.Valid.at_most_one (h : e.Valid A) {k : Family} (hk : k = .fast ∨ k = .slow)
    {i j l : ℕ} (hi : AtSound e.before e.trace k e.site i)
    (hj : AtSound (e.after A) e.next k e.site j)
    (hl : AtSound (e.after A) e.next k e.site l) : j = l := by
  have len := family_length h (by rcases hk with rfl | rfl <;> simp) hi
  -- Count the contributing labels before forgetting their names in the roster.
  rw [Physical.family,Physical.waves,List.filterMap_map,List.filterMap_filterMap,
    List.length_filterMap_eq_countP,List.countP_eq_length_filter] at len
  obtain ⟨mj,_,kj⟩ := packet_member h hj
  obtain ⟨ml,_,kl⟩ := packet_member h hl
  exact eq_of_short_list len (List.mem_filter.mpr ⟨mj,by simp [kj]⟩)
    (List.mem_filter.mpr ⟨ml,by simp [kl]⟩)

end Cycle
end PeriodicEuler
end
end
