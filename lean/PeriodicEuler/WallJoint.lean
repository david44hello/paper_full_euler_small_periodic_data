-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolContact
public import PeriodicEuler.PoolOccurrence
public import PeriodicEuler.CycleInject

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings
open ShortChoice.Sites (signed signed_same)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}

/-- Read a simultaneous group backwards. If no physical edit was made at
the site, the first label of any arrival there must have been residual. -/
private theorem joint_mixed {A : Clock m} {γ t x : ℝ} {n : ℕ} {h : Memory}
    {F : Scene ℕ} {s : Pending} {a : Ticket} {prior rest : List Ticket}
    (run : A.Chosen γ n t h F s) (split : h.log = prior ++ a :: rest)
    (time : a.time = t) (past : ∀ e ∈ prior, e.time < a.time)
    (mixed : ∀ e ∈ h.log, e.time = t → e.site = x → e.physical = false)
    (waiting : ∀ r ∈ s, F.site r.1 0 = x → (h.entries r.1).kind = none) :
    ∀ r ∈ a.before.arrivals 0, a.before.site r.1 0 = x → (a.trace r.1).kind = none := by
  induction run generalizing rest with
  | start => simp [Clock.tracker] at split
  | @fly _ t δ h _ _ prev _ first _ _ =>
    have le := prev.history.past a (by rw [split]; simp)
    exact ((le.trans_lt (lt_add_of_pos_right t first.pos)).ne time).elim
  | @replace _ t h _ F _ s p prev hp rule loc ih =>
    obtain ⟨g,new,solver,rfl,rfl⟩ := rule
    let last : Ticket := ⟨t,F,p,h.entries,g,new⟩
    change h.log ++ [last] = prior ++ a :: rest at split
    have before : ∀ r ∈ s, F.site r.1 0 = x → (h.entries r.1).kind = none := by
      intro r hr site
      by_cases eq : r = p
      · subst r
        have mix := mixed last (List.mem_append_right _ List.mem_cons_self) rfl site
        simpa [Ticket.physical,last] using mix
      have incoming := prev.forget.pending.incoming r hr
      have away : F.site r.1 0 ≠ F.site p.1 0 :=
        fun same => eq (prev.forget.pending.distinct hr hp same)
      have keep := (incoming.keep loc away).2
      have unchanged := waiting r (Finset.mem_erase.mpr ⟨eq,hr⟩) (keep.trans site)
      obtain ⟨_,_,pack⟩ := solver.packet
      change (splice h.entries g new r.1).kind = none at unchanged
      rwa [splice,ite_eq_right (pack.old incoming.left)] at unchanged
    cases rest using List.reverseRecOn with
    | nil =>
      have eq : last = a ∧ h.log = prior := by simpa using congrArg List.reverse split
      obtain ⟨rfl,rfl⟩ := eq
      have initial : F.arrivals 0 = s :=
        (Ticket.earlier (F := F) past).symm.trans (Clock.pending_eq prev.forget ⟨_,hp⟩)
      rwa [← initial] at before
    | append_singleton rest e =>
      rw [← List.cons_append,← List.append_assoc] at split
      have cut : h.log = prior ++ a :: rest := by
        simpa only [List.dropLast_concat] using congrArg List.dropLast split
      exact ih cut time (fun b hb => mixed b (List.mem_append_left _ hb)) before

namespace Driver.End
variable {u : Profile} {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j}
    {z : d.End} {t τ x : ℝ}

/-- Two physical labels at the same landing site force a physical ticket
there, even if other sites are processed first. -/
private theorem FlightAt.joint_ticket (c : z.FlightAt t)
    (ticket : τ ∈ z.ticketTimes) (hc : τ ∈ Ioc c.u (c.u + c.Δ))
    {i k : ℕ} (hi : i ∈ c.F.labels) (hk : k ∈ c.F.labels) (ne : i ≠ k)
    (ki : (c.x.entries i).kind ≠ none) (kk : (c.x.entries k).kind ≠ none)
    (si : (c.F.withSpeeds c.v).site i c.Δ = x)
    (sk : (c.F.withSpeeds c.v).site k c.Δ = x) :
    ∃ e ∈ z.data.log, e.time = τ ∧ e.site = x ∧ e.physical := by
  obtain ⟨_,a,_,split,time,scene,trace⟩ := c.landing_ticket ticket hc
  obtain ⟨_,_,_,_,run,sub,cut⟩ := z.closed_at_split split
  have past (e : Ticket) (he : e ∈ c.x.log) : e.time < a.time :=
    (c.depart.history.past e he).trans_lt (hc.1.trans_eq time.symm)
  by_contra no
  have residual := joint_mixed (x := x) run cut rfl past
    (fun e he et es => Bool.eq_false_iff.mpr fun phys =>
      no ⟨e,sub.subset he,et.trans time,es,phys⟩) (by simp)
  rw [scene,trace,c.landing_arrivals] at residual
  rcases c.tune.adjustment.regular.separated.meeting hi hk ne (si.trans sk.symm) with h | h
  · exact ki (residual _ h (by rw [Scene.move_site_zero]; exact si))
  exact kk (residual _ h (by rw [Scene.move_site_zero]; exact sk))

variable {s b : ℝ}

/-- The nonzero contact in the observed stage has a stationary label on
the incoming flight, including when that stage is the last physical one. -/
private theorem FlightAt.joint_contact (c : z.FlightAt t) (i : z.PrefixIndex s b)
    (hk : (z.drawing.event i).k ≠ 0) (seen : (z.edit i).time ≤ t) :
    ∃ k ∈ c.F.labels, ∃ σ, (c.x.entries k).kind = some (.contact,σ) ∧
      (c.F.withSpeeds c.v).site k c.Δ = (z.edit i).site := by
  let e := ((z.physicalRun s).stage (s+t)).val
  have he : e ≤ z.data.size := z.stage_le_encounters s (s+t)
  have stamp : z.drawing.point i = (z.edit i).point := (z.tracks.clock (z.toIndex i).isLt).1
  have time : z.drawing.time (i.val+1) = (z.edit i).time := congrArg Prod.fst stamp
  have site : Int.fract (z.drawing.site i) = (z.edit i).site := congrArg Prod.snd stamp
  have before : i.val < e := (z.tracks.layout.observe s (s+t) (z.toIndex i).isLt).mpr
    (add_le_add_right (time.le.trans seen) _)
  have live := z.contact_at_stage (i := i.val) (z.toIndex i).isLt hk before.le he
  have launch : Same (z.drawing.stage e .contact) (z.drawing.start e .contact) := by
    rcases he.eq_or_lt with eq | lt
    · rw [eq]
      exact (z.tracks.final .contact).same
    exact (z.tracks.layout.launch e lt .contact).same
  rw [signed_same launch,site] at live
  have path : ∃ f ∈ z.drawing.paths e .contact, Int.fract (f.x 0) = (z.edit i).site := by
    by_contra none
    apply live
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact ite_eq_right fun eq => none ⟨f,hf,eq⟩
  obtain ⟨f,hf,here⟩ := path
  have inside : t - z.drawing.time e ∈ Ioo 0 (PassageCap.span z.drawing z.data.size e) := by
    have h := z.stage_inside s (τ := s+t) (by rw [add_sub_cancel_left]; exact c.ordinary)
    rw [add_sub_cancel_left] at h
    exact h
  have piece : z.Piecewise .contact (z.drawing.time e)
      (PassageCap.span z.drawing z.data.size e) f := z.tracks.follow e he _ f hf
  have fixed := piece.stationary _ (Ioo_subset_Icc_self inside)
  obtain ⟨l,follow,len,pos⟩ := piece
  have obs : t - z.drawing.time e ∈ Ioo 0 (Leg.duration l) := by rw [len]; exact inside
  obtain ⟨k,mem,kind,loc⟩ := follow.label_at obs c (add_sub_cancel _ _).symm
  rw [← pos _ (Ioo_subset_Icc_self inside),fixed,here] at loc
  have zero : c.v k = 0 := c.physical_band mem kind
  refine ⟨k,mem,f.σ,kind,?_⟩
  simpa only [Scene.site,Scene.track,Scene.withSpeeds,zero,zero_mul,add_zero] using loc

namespace Division

/-- A sound occurrence cannot continue through a joint at the site of a
live stationary contact. At the original hit the edit is already known.
At a later joint the incoming labels force a new physical edit. -/
theorem occ_wall_joint (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)
    (i : z.PrefixIndex s b) (hk : (z.drawing.event i).k ≠ 0)
    (f : AssignedStrips.Segment (q.charts w))
    (start : (z.edit i).time ≤ q.date f.top.level)
    (more : q.date f.top.level < q.occTop s w hb ((q.strandBook s w hb).name f)) :
    Cell.site w f.top.x ≠ (z.edit i).site := by
  intro wall
  let a := q.cellIndex w f
  let c := q.cell a
  have date : q.date f.top.level = q.grid.cut (a.val+1) := (q.occ_segment_dates w f).1
  have level : q.level (q.date f.top.level) = f.top.level :=
    (q.level_eq (i := a) date.symm).trans ((q.cellIndex_eq_iff w f a).mp rfl).symm
  have stop (k : z.PrefixIndex s b) (time : (z.edit k).time = q.date f.top.level)
      (site : (z.edit k).site = (z.edit i).site) : False := by
    have hit : (q.strandBook s w hb).hit f.top := by
      refine ⟨k,AssignedStrips.Point.ext ?_ ?_⟩
      · exact (congrArg q.level time).trans level
      change Cell.site w (z.edit k).site = f.top.x
      rw [site,← wall,Cell.site_site,Int.fract_eq_self.mpr f.top.unit]
    rw [q.occTop_name,(q.strandBook s w hb).last_of_hit hit] at more
    exact lt_irrefl _ more
  rcases start.eq_or_lt with eq | lt
  · exact stop i eq rfl
  have interior := more.trans_le (q.occTop_bounds s w hb f).2
  have next : a.val+1 < q.grid.size := by
    refine lt_of_le_of_ne a.isLt ?_
    intro last
    exact interior.ne (date.trans ((congrArg q.grid.cut last).trans q.grid.last))
  have ticket := q.hit _ next (Nat.succ_ne_zero _)
  have left : (z.edit i).time ≤ q.grid.cut a.val := by
    refine le_of_not_gt fun bad => c.clear _ ⟨bad,lt.trans_eq date⟩ ?_
    exact z.mem_ticketTimes.mpr ⟨_,z.edit_mem i,rfl⟩
  have mid : (z.edit i).time ≤ (q.grid.cut a.val + q.grid.cut (a.val+1))/2 := by
    linarith only [left,c.time]
  obtain ⟨k,mem,σ,kind,site⟩ := c.f.joint_contact i hk mid
  have different : q.label w f ≠ k := by
    intro eq
    have sound := q.label_kind w f
    rw [eq] at sound
    have fam : PassageWindow.family w = .contact :=
      congrArg Prod.fst (Option.some.inj (sound.symm.trans kind))
    cases w <;> contradiction
  have hc : q.grid.cut (a.val+1) ∈ Ioc c.f.u (c.f.u + c.f.Δ) :=
    ⟨c.left.trans_lt c.time,c.right⟩
  have land : (c.f.F.withSpeeds c.f.v).site (q.label w f) c.f.Δ = (z.edit i).site := by
    have top := q.segment_top w f (i := a) rfl rfl
    have finish := (c.f.landing_ticket ticket hc).1
    rw [sub_eq_iff_eq_add'.mpr finish.symm] at top
    rw [top,Cell.site_site,Int.fract_eq_self.mpr (Scene.site_mem _ _ _)] at wall
    exact wall
  obtain ⟨e,he,time,loc,physical⟩ := c.f.joint_ticket ticket hc (q.label_spec w f).1 mem
    different (by rw [q.label_kind]; simp) (by rw [kind]; simp) land site
  have stamp := time.trans date.symm
  obtain ⟨r,hr⟩ := z.index_of_edit s e he physical (stamp.trans_lt interior)
  exact stop r ((congrArg Ticket.time hr).trans stamp) ((congrArg Ticket.site hr).trans loc)

end Division
end Driver.End
end Cycle
end PeriodicEuler
end
end
