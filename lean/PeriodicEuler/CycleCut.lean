-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRecord
public import PeriodicEuler.SlicePackets
public import PeriodicEuler.SliceSigns
public import PeriodicEuler.SliceMember

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry
variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {x : Memory} {F : Scene ℕ} {n i j : ℕ} {t : ℝ} {s : Pending}
    {e : Ticket}

namespace Ticket

def heads (e : Ticket) : List ℕ := [e.pair.1,e.pair.2]

/-- Cut immediately before the two incoming fronts. The same list of
bystanders closes the two circles, without a second copy of the site. -/
structure Cut (A : Clock m) (e : Ticket) where
  rest : List ℕ
  positions : Speed
  pending : Pending
  live : e.before.Pending pending
  member : e.pair ∈ pending
  order : Order e.before (nominal G A.c e.trace) pending positions (e.heads ++ rest)
  chain : Chain e.trace (e.trace e.pair.1).left (e.heads ++ rest) (e.trace e.pair.1).left

namespace Cut

variable (c : Cut A e)

def inputs (p : Family) := display e.before e.trace (e.heads ++ c.rest) p
def outputs (p : Family) := display (e.after A) e.next (e.names ++ c.rest) p

theorem order_after (h : e.Valid A) :
    Order (e.after A) (nominal G A.c e.next) (c.pending.erase e.pair)
      (insertAt c.positions e.pair e.names) (e.names ++ c.rest) := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  exact pack.spliceOrder c.order c.live h.incoming

theorem chain_after (h : e.Valid A) :
    Chain e.next (e.trace e.pair.1).left (e.names ++ c.rest) (e.trace e.pair.1).left := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  exact pack.spliceChain c.order c.chain

theorem away_rest (h : e.Valid A) (hi : i ∈ c.rest) :
    i ∈ e.before.labels ∧ i ∉ e.names ∧ e.before.site i 0 ≠ e.site := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  obtain ⟨mem,one,two⟩ := Packet.remainder c.order hi
  exact ⟨mem,pack.old mem,fun eq => (h.incoming.only _ mem eq).elim one two⟩

theorem unchanged (h : e.Valid A) (p : Family) :
    away (e.before.x e.pair.1) (c.inputs p) = away (e.before.x e.pair.1) (c.outputs p) := by
  let z := e.before.x e.pair.1
  have skip (H : Scene ℕ) (f : Data) (l : List ℕ) (all : ∀ i ∈ l, H.site i 0 = e.site) :
      away z (display H f (l ++ c.rest) p) = away z (display H f c.rest p) := by
    have eq : away z (display H f l p) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨mem,away⟩ := List.mem_filter.mp ha
      obtain ⟨i,hi,_,ex⟩ := display_member.mp mem
      have yes : atSite z a = true := by
        apply decide_eq_true
        rw [ex]
        simpa only [Scene.site_zero,site,z] using all i hi
      simp [yes] at away
    simp only [away,display,List.filterMap_append,List.filter_append] at eq ⊢
    rw [eq,List.nil_append]
  unfold inputs outputs
  rw [skip _ _ _ (by simp [heads,site]; simpa using h.incoming.same),
    skip _ _ _ (by intro i hi; simp [after,site,result,replace,hi])]
  have eq (l : List ℕ) (sub : ∀ i ∈ l, i ∈ c.rest) :
      display e.before e.trace l p = display (e.after A) e.next l p := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have old := (c.away_rest h (sub a List.mem_cons_self)).2.1
      have same := ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
      simp only [display,List.filterMap_cons,after,next,splice,result,replace,ite_eq_right old] at same ⊢
      rw [same]
  rw [eq _ (fun _ => id)]

private theorem family_perm {f : Data} {l r : List ℕ} (rot : l.Perm r) (p : Family) :
    (↑(Physical.family f l p) : Multiset ℝ) = ↑(Physical.family f r p) :=
  Multiset.coe_eq_coe.mpr (((rot.map f).filterMap _).filterMap _)

theorem packets (h : e.Valid A) {a : FirstStep.Pair A.D A.ε} (pair : PairRead A e a)
    (p : Family) :
    (↑(localSigns (e.before.x e.pair.1) (c.inputs p)) : Multiset ℝ) =
      MeetingRule.input a.first a.next p ∧
    (↑(localSigns (e.before.x e.pair.1) (c.outputs p)) : Multiset ℝ) =
      ↑(Physical.family e.packet e.names p) := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  have post := c.order_after h
  obtain ⟨inList,outList⟩ := site_packets pack h.incoming c.order.unique post.unique
    c.order.labels post.labels
  rw [Scene.site_zero e.before e.pair.1] at inList outList
  refine ⟨?_,?_⟩
  · rw [inputs,slice_signs c.order.unique c.order.labels,family_perm inList]
    by_cases a₁ : a.first.1 = p <;> by_cases a₂ : a.next.1 = p <;>
      simp [Physical.family,Physical.waves,pair.left,pair.right,MeetingRule.input,a₁,a₂]
    rfl
  rw [outputs,slice_signs post.unique post.labels,after,family_perm outList]
  have eq : e.names.map e.next = e.names.map e.packet :=
    List.map_congr_left fun _ hi => ite_eq_left hi
  rw [Physical.family,Physical.waves,eq]
  rfl

end Cut
end Ticket

theorem Clock.cuts (p : A.tracker.Prefix 1 n t x F s) :
    ∀ e ∈ x.log, Nonempty (Ticket.Cut A e) := by
  induction p with
  | start => simp [tracker]
  | fly _ _ _ _ ih => exact ih
  | @replace n t x y F H s p prev hp rule _ ih =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    intro e he
    rcases List.mem_append.mp he with old|single
    · exact ih e old
    rw [List.mem_singleton.mp single]
    obtain ⟨_,row⟩ := (invariant prev).2.2
    obtain ⟨x',l,order,_,chain⟩ := row.cyclic.cut prev.pending hp
    exact ⟨⟨l,x',s,prev.pending,hp,order,chain⟩⟩

end Cycle

end PeriodicEuler
end
end
