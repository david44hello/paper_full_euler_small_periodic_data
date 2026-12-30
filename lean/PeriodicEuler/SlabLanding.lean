-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleEndpointTime

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle
open FreeFlight

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {initial : Profile}
    {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}

namespace Driver.End.FlightAt
variable {z : d.End} {t u τ : ℝ} (f : z.FlightAt t)

/-- Every ticket is in the departure log or in the suffix starting at the landing. -/
theorem ticket_outside (ht : τ ∈ z.ticketTimes) : τ ≤ f.u ∨ f.u + f.Δ ≤ τ := by
  obtain ⟨e,mem,rfl⟩ := z.mem_ticketTimes.mp ht
  obtain ⟨_,_,split,future⟩ := f.land.suffix
  rw [split] at mem
  exact (List.mem_append.mp mem).imp (f.depart.history.past e) (future e)

/-- A ticket in the right-closed flight forces a landing at the first edit of its group. -/
theorem landing_ticket (ht : τ ∈ z.ticketTimes) (hf : τ ∈ Ioc f.u (f.u + f.Δ)) :
    f.u + f.Δ = τ ∧ ∃ e : Ticket, ∃ tail, z.data.log = f.x.log ++ e :: tail ∧
      e.time = τ ∧ e.before = (f.F.withSpeeds f.v).move f.Δ ∧ e.trace = f.x.entries := by
  have finish := le_antisymm ((f.ticket_outside ht).resolve_left hf.1.not_ge) hf.2
  refine ⟨finish,?_⟩
  rcases f.land with ⟨e,tail,split,time,before,trace⟩ | ⟨data,_,_⟩
  · exact ⟨e,tail,split,time.trans finish,before,trace⟩
  obtain ⟨e,mem,time⟩ := z.mem_ticketTimes.mp ht
  rw [data] at mem
  exact (hf.1.not_ge (time ▸ f.depart.history.past e mem)).elim

/-- The next departure has processed exactly the simultaneous group at the shared endpoint. -/
theorem slab_landing (g : z.FlightAt u) (ht : τ ∈ z.ticketTimes)
    (hf : τ ∈ Ioc f.u (f.u + f.Δ)) (hg : τ ∈ Ico g.u (g.u + g.Δ)) :
    f.u + f.Δ = τ ∧ g.u = τ ∧ ∃ e : Ticket, ∃ rest, g.x.log = f.x.log ++ e :: rest ∧
      e.time = τ ∧ e.before = (f.F.withSpeeds f.v).move f.Δ ∧ e.trace = f.x.entries ∧
      ∀ a ∈ rest, a.time = τ := by
  obtain ⟨finish,e,_,split,time,before,trace⟩ := f.landing_ticket ht hf
  have start := le_antisymm hg.1 ((g.ticket_outside ht).resolve_right hg.2.not_ge)
  obtain ⟨_,y,_,rest,run,sub,log⟩ := z.closed_at_split split
  have same : g.x.log = y.log := by
    rw [← group_log g.depart g.land.prefix,← group_log run sub,start,time]
  have cut := same.trans log
  refine ⟨finish,start,e,rest,cut,time,before,trace,?_⟩
  intro a ha
  have past := g.depart.history.past a (by simp [cut,ha])
  have ord := g.depart.history.order
  rw [cut,List.pairwise_append,List.pairwise_cons] at ord
  exact le_antisymm (past.trans_eq start) (time.symm.trans_le (ord.2.1.1 a ha).1)

/-- The first ticket supplies a collision at the end of the adjusted flight. -/
theorem landing_first (ht : τ ∈ z.ticketTimes) (hf : τ ∈ Ioc f.u (f.u + f.Δ)) :
    (f.F.withSpeeds f.v).First f.Δ := by
  obtain ⟨_,e,_,split,_,before,_⟩ := f.landing_ticket ht hf
  have incoming := (z.history.history.valid e (by simp [split])).incoming
  rw [before] at incoming
  refine ⟨f.positive,⟨(e.pair.1,e.pair.2),Scene.mem_arrivals.mpr
    ⟨incoming.left,incoming.right,incoming.faster,?_⟩⟩,
    fun h hh => f.clear h hh.2 h ⟨hh.1,le_rfl⟩⟩
  simpa only [Scene.move_site_zero] using incoming.same

/-- Before any edit the pending pairs are exactly the arrivals at the moved scene. -/
theorem landing_arrivals :
    ((f.F.withSpeeds f.v).move f.Δ).arrivals 0 = (f.F.withSpeeds f.v).arrivals f.Δ := by
  ext ⟨i,k⟩
  simp only [Scene.mem_arrivals,Scene.move_site_zero]
  rfl

/-- Away from all pending collision sites, the landing has at most one live label per site. -/
theorem landing_unique {s : ℝ} :
    let H := (f.F.withSpeeds f.v).move f.Δ
    (∀ p ∈ H.arrivals 0, H.site p.1 0 ≠ s) →
      ∀ i ∈ H.labels, H.site i 0 = s → ∀ k ∈ H.labels, H.site k 0 = s → i = k := by
  intro H away i hi si k hk sk
  rw [show H.arrivals 0 = _ from f.landing_arrivals] at away
  have eq : (f.F.withSpeeds f.v).site i f.Δ = (f.F.withSpeeds f.v).site k f.Δ := by
    simpa only [H,Scene.move_site_zero] using si.trans sk.symm
  by_contra ne
  rcases f.tune.adjustment.regular.separated.meeting hi hk ne eq with pair | pair
  · exact away _ pair si
  exact away _ pair sk

end Driver.End.FlightAt
end Cycle
end PeriodicEuler
end
end
