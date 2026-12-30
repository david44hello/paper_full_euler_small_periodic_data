-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagPast
public import PeriodicEuler.TagFly
public import PeriodicEuler.TagMixed

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.TagRows.Scheme
open FreeFlight PrefixLink.CrossingGeometry Crossings
open Ticket

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {x z y : Memory} {t τ δ : ℝ} {F H : Scene ℕ} {s p : Pending} {n i N : ℕ}
    {e : Ticket} {g : Scheme A z} {q : Marking}

/-- Continue all current physical lanes through one positive free flight.
The labels and all previously measured positions are retained. -/
theorem StateAt.fly (h : g.StateAt x F ∅ t) (final : A.tracker.Prefix 1 N τ z H p)
    (prev : A.tracker.Prefix 1 n t x F ∅) (sub : x.log <+: z.log)
    {v : Speed} (tune : A.tracker.Tuned x F v) (first : (F.withSpeeds v).First δ)
    (cap : ∀ i ∈ F.labels, ∀ a, (x.entries i).kind = some a →
      v i ∈ Icc (g.band.lo a.1) (g.band.hi a.1)) :
    Nonempty (g.StateAt x ((F.withSpeeds v).move δ) ((F.withSpeeds v).arrivals δ) (t+δ)) := by
  obtain ⟨_,row⟩ := (Clock.invariant prev).2.2
  obtain ⟨_,l,_,ord,_⟩ := row.cyclic
  have band := h.tables.bound x.size le_rfl
  rw [TurnCount.span,ite_eq_left rfl] at band
  have speed : ∀ i ∈ l, (x.entries i).kind.isSome →
      v i ∈ Icc (g.band.lo (h.q.family (h.label i))) (g.band.hi (h.q.family (h.label i))) := by
    intro i hi yes
    have mem : i ∈ F.labels := by rwa [← ord.labels,List.mem_toFinset]
    obtain ⟨a,kind⟩ := Option.isSome_iff_exists.mp yes
    rw [h.live i mem a kind]
    exact cap i mem a kind
  obtain ⟨r,bound,ext,reach⟩ := extend_row band (sub_nonneg.mpr (g.past prev sub le_rfl))
    first.pos (h.row ord) speed
  have eq : t - g.d.time x.size + δ = t+δ - g.d.time x.size := by ring
  rw [eq] at bound reach
  refine ⟨⟨_,h.label,h.tables.fly final prev sub ext bound,h.live,h.small,?_⟩⟩
  intro y l' order
  simp only [continueAt,Function.update_self]
  exact List.IsRotated.trans reach
    (rotated ((ord.fly tune first).rotation order (tune.regular.binary.pending first.pos)))

def addPartner (q : Marking) (i f : ℕ) : Marking :=
  {q with partner := Function.update q.partner i f}

/-- The old visits do not change when a new crossing is indexed. -/
theorem Tables.cross (h : g.Tables q x t) (sz : y.size = x.size)
    (mix : Ticket.mixed y = Ticket.mixed x ++ [e]) {f : ℕ}
    (here : g.witness (addPartner q (Ticket.mixed x).length f) (Ticket.mixed x).length e) :
    g.Tables (addPartner q (Ticket.mixed x).length f) y t := by
  refine ⟨h.initial,?_,?_,?_,?_,?_⟩
  · rw [sz]; exact h.bound
  · rw [sz]; exact h.launch
  · rw [sz]; exact h.arrive
  · rw [sz]; exact h.sites
  rw [mix]
  intro i hi
  have le : i ≤ (Ticket.mixed x).length := by simpa [Nat.lt_succ_iff] using hi
  rcases le.eq_or_lt with rfl|lt
  · simpa using here
  rw [List.getElem_append_left lt]
  simpa only [witness,addPartner,Function.update_of_ne lt.ne] using h.mixed i lt

theorem StateAt.cross (h : g.StateAt x e.before s e.time)
    (cut : Ticket.Cut A e) (pending : cut.pending = s)
    (valid : e.Valid A) (hp : e.physical = false)
    (trace : e.trace = x.entries) (prior : Ticket.prior z e = x.log)
    (log : y.log = x.log ++ [e]) (next : y.entries = e.next) :
    Nonempty (g.StateAt y (e.after A) (s.erase e.pair) e.time) := by
  have sz : y.size = x.size := by simp [Memory.size,steps,log,List.filter_append,hp]
  have mix : Ticket.mixed y = Ticket.mixed x ++ [e] := by simp [Ticket.mixed,log,List.filter_append,hp]
  let old := h.label
  let q' := addPartner h.q (Ticket.mixed x).length (old e.pair.2)
  let fresh : Label := fun _ => old e.pair.2
  let ids := exchange old fresh e
  have ord := cut.order
  rw [pending,trace] at ord
  have pre : Rot (sample (e.time-g.d.time x.size) (h.q.row x.size))
      (showRow e.before e.trace (e.heads ++ cut.rest) old) := by
    rw [trace]
    exact h.row ord
  obtain ⟨a,_,wave,names,packet',_⟩ := valid.extra hp
  have oldFamily : h.q.family (old e.pair.2) = a.1 :=
    h.live _ valid.incoming.right a (trace ▸ wave)
  have oldSize : old e.pair.2 < g.count x.size :=
    h.small _ valid.incoming.right (by rw [← trace,wave]; rfl)
  have tag : g.witness q' (Ticket.mixed x).length e := by
    have mem : (old e.pair.2,(⟨Int.fract (e.before.x e.pair.2),a.2⟩ : Front)) ∈
        showRow e.before e.trace (e.heads ++ cut.rest) old :=
      show_mem.mpr ⟨_,by simp [heads],a.1,wave,rfl,rfl⟩
    have hit := (List.IsRotated.mem_iff pre).mpr mem
    simp only [witness,rayStamp,mixedRow,prior]
    refine ⟨_,hit,?_,Scene.site_zero _ _,?_⟩
    · simp only [q',addPartner,Function.update_self]
    change _ = some (h.q.family (old e.pair.2),a.2)
    rw [oldFamily,wave]
  have transmit (i : ℕ) (hi : i ∈ e.names) (b : Family × ℝ)
      (kind : (e.next i).kind = some b) : b = a := by
    rw [Ticket.next,splice,ite_eq_left hi,packet'] at kind
    rw [names,Mixed.names] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · simpa [Mixed.output,eq_comm] using kind
    simp [Mixed.output] at kind
  have live : Live (e.after A) y.entries ids q'.family := by
    intro i hi b hb
    rw [next] at hb
    by_cases mem : i ∈ e.names
    · rw [transmit i mem b hb,show ids i = old e.pair.2 from ite_eq_left mem]
      exact oldFamily
    have before := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      ((Finset.mem_union.mp hi).resolve_right (mt List.mem_toFinset.mp mem)))
    simp only [Ticket.next,splice,ite_eq_right mem,trace] at hb
    rw [show ids i = old i from ite_eq_right mem]
    exact h.live _ before b hb
  refine ⟨⟨q',ids,h.tables.cross sz mix tag,live,?_,?_⟩⟩
  · intro i hi kind
    rw [sz]
    by_cases mem : i ∈ e.names
    · rw [show ids i = old e.pair.2 from ite_eq_left mem]
      exact oldSize
    have before := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      ((Finset.mem_union.mp hi).resolve_right (mt List.mem_toFinset.mp mem)))
    rw [show ids i = old i from ite_eq_right mem]
    rw [next,Ticket.next,splice,ite_eq_right mem,trace] at kind
    exact h.small _ before kind
  intro y' l order
  rw [sz]
  rw [next,← pending] at order
  rw [next]
  have post := cut.order_after valid
  have cont : showRow e.before e.trace (e.heads ++ cut.rest) old =
      showRow (e.after A) e.next (e.names ++ cut.rest) ids := TagRows.mixed cut valid hp old
  rw [cont] at pre
  exact List.IsRotated.trans pre
    (rotated (post.rotation order (cut.live.erase cut.member valid.localStep)))

end Cycle.TagRows.Scheme

end PeriodicEuler
end
end
