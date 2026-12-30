-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagEdge
public import PeriodicEuler.TagSplice
public import PeriodicEuler.TagAdvance

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.TagRows.Scheme
open FreeFlight PrefixLink.CrossingGeometry Crossings

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {x z y : Memory} {t τ : ℝ} {F H : Scene ℕ} {s p : Pending} {n i N : ℕ}
    {e : Ticket} {g : Scheme A z} {q : Marking}

/-- Select the cut already assigned to this physical event, even when
a group of further independent events is still waiting. -/
theorem cut_at (g : Scheme A z) (hi : x.size < z.size) (index : z.atStep x.size hi = e)
    (pending : (g.reel.cut x.size hi).pending = s) :
    ∃ c : Ticket.Cut A e, c.pending = s ∧
      (g.reel.cut x.size hi).inputs = c.inputs ∧
      g.d.stage (x.size+1) = c.outputs ∧ g.d.time (x.size+1) = e.time ∧
      g.d.site x.size = e.before.x e.pair.1 := by
  subst e
  exact ⟨_,pending,rfl,g.reel.post _ _ hi,g.reel.tape.time hi,g.reel.tape.site hi⟩

/-- Use the label on the smaller generation at a merger, the old
family labels at a crossing and a consecutive block for all births. -/
theorem StateAt.binary (h : g.StateAt x e.before s e.time)
    (trace : e.trace = x.entries) (next : y.entries = e.next)
    (valid : e.Valid A) (hi : x.size < z.size) (index : z.atStep x.size hi = e)
    (pend : (g.reel.cut x.size hi).pending = s)
    (count : y.size = x.size + 1) (mixed : Ticket.mixed y = Ticket.mixed x)
    (earlier : ∀ b ∈ Ticket.mixed x, Ticket.mixedRow z b ≤ x.size) :
    Nonempty (g.StateAt y (e.after A) (s.erase e.pair) e.time) := by
  obtain ⟨fam,parents,fresh,agree,packets,live,small⟩ := g.edge h trace hi index
  obtain ⟨c,pending,inEq,outEq,clock,site⟩ := g.cut_at hi index pend
  let ids := exchange h.label fresh e
  let L := showRow e.before e.trace (e.heads ++ c.rest) h.label
  let J := showRow (e.after A) e.next (e.names ++ c.rest) ids
  let out := Static J
  let nextQ := push h.q x.size fam parents out
  have ord := c.order
  rw [pending,trace] at ord
  have post := c.order_after valid
  have arrived : Rot (sample (g.d.dt x.size) (h.q.row x.size)) L := by
    unfold L
    rw [Diagram.dt,clock,trace]
    exact h.row ord
  have sent (a : ℝ) : sample a out = J := Static.sample_eq _ _ _ _ _
  have loc : Located e.trace (e.heads ++ c.rest) h.label h.q.family := by
    rw [trace]
    exact h.live.located ord.labels
  have depart (k : Family) :
      List.IsRotated ((g.d.stage (x.size+1) k).map Front.rep)
        (project (sample 0 out) fam k) := by
    rw [outEq,sent]
    exact (read_project (F := e.after A) (live.located post.labels) k).symm ▸
      List.IsRotated.refl _
  have arrive (k : Family) :
      List.IsRotated (project (sample (g.d.dt x.size) (h.q.row x.size)) h.q.family k)
        (((g.reel.cut x.size hi).inputs k).map Front.rep) := by
    rw [inEq,Ticket.Cut.inputs,← read_project loc]
    exact arrived.projected _ _
  have bound : Bound g.band fam (g.count (x.size+1)) 0 out := by
    apply Static.bound
    rintro ⟨j,a⟩ ha
    obtain ⟨i,mem,k,kind,label,_⟩ := show_mem.mp ha
    subst j
    exact small i (by rwa [← post.labels,List.mem_toFinset]) (by rw [kind];rfl)
  have law : onSite g.d nextQ A.ε x.size := by
    obtain ⟨pre,after,unchanged⟩ := splice_at c valid h.label fresh
    have output : nextQ.row (x.size+1) = out := Function.update_self _ _ _
    have input : nextQ.row x.size = h.q.row x.size := push_row le_rfl
    have genEq : gen g.d A.ε nextQ x.size = gen g.d A.ε h.q x.size := gen_push le_rfl
    unfold onSite
    dsimp only
    rw [input,output,sent,site,genEq]
    refine ⟨?_,(arrived.packet _).trans (pre.trans packets.1),after.trans packets.2⟩
    have eq : remove (e.before.x e.pair.1) L = remove (e.before.x e.pair.1) J := unchanged
    rw [← eq]
    exact arrived.remove _
  refine ⟨⟨nextQ,ids,h.tables.append count mixed hi clock earlier agree law bound depart arrive,?_,?_,?_⟩⟩
  · rw [next]; exact live
  · rw [count,next]; exact small
  intro a l order
  rw [next,← pending] at order
  rw [next,count,clock,sub_self]
  have output : nextQ.row (x.size+1) = out := Function.update_self _ _ _
  rw [output,sent]
  exact rotated (post.rotation order (c.live.erase c.member valid.localStep))

end Cycle.TagRows.Scheme

end PeriodicEuler
end
end
