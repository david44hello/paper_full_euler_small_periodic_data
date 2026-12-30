-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleEventProfile
public import PeriodicEuler.CycleSpecial
public import PeriodicEuler.CycleTimeline

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Localize

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {initial : Profile}
    {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}
    {L : LineSolver G base} {F : Scene ℕ} {x : Memory} {n : ℕ} {t u s τ : ℝ}

theorem Cyclic.fullProfile_periodic {v : Speed} {p : Pending} {f : Data}
    (cyc : Cyclic F v p f) (a : State) : Function.Periodic (fullProfile F v p f a) 1 := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := cyc.fullProfile_spec a
  rw [eq]
  exact chainProfile_periodic _ _ _ _

theorem Cyclic.fullProfile_gap {v : Speed} {p : Pending} {f : Data}
    (cyc : Cyclic F v p f) (distinct : InjOn (fun i => F.site i 0) (F.labels : Set ℕ))
    (a : State) : fullProfile F v p f a = gapProfile F f a := by
  rcases F.labels.eq_empty_or_nonempty with nil | ne
  · funext w
    rw [fullProfile_empty nil,gapProfile_empty nil]
  obtain ⟨_,_,_,ord,_,_,eq⟩ := cyc.fullProfile_spec a
  rw [eq,ord.chainProfile_eq distinct]
  funext w
  simp only [gapProfile,dite_eq_left ne]

namespace Driver.End
variable {z : d.End}

/-- Cutting just after time t retains exactly the log of a closed prefix
at t, including every mixed edit of its group. -/
theorem group_log (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    z.data.log.filter (fun e => decide (e.time ≤ t)) = x.log := by
  obtain ⟨rest,split,later⟩ := group_suffix run sub
  have past : x.log.filter (fun e => decide (e.time ≤ t)) = x.log :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (run.history.past e he)
  have future : rest.filter (fun e => decide (e.time ≤ t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simpa only [decide_eq_true_eq] using (later e he).not_ge
  rw [split,List.filter_append,past,future,List.append_nil]

/-- Discard whole groups later than the cut. While going backwards a
pending queue is allowed only at a strictly later time. -/
private theorem through_aux {q : Pending} (run : d.A.Chosen d.γ n u x F q)
    (done : q = ∅ ∨ t < u) :
    ∃ k v y H, d.A.Chosen d.γ k v y H ∅ ∧ v ≤ max 0 t ∧ y.log <+: x.log ∧
      x.log.filter (fun e => decide (e.time ≤ t)) = y.log := by
  induction run with
  | start => exact ⟨_,_,_,_,.start,le_max_left _ _,List.prefix_rfl,rfl⟩
  | fly _ _ _ _ ih => exact ih (.inl rfl)
  | @replace n u x y F H q pair prev hp rule loc ih =>
    by_cases lt : t < u
    · obtain ⟨k,v,w,D,p,le,sub,eq⟩ := ih (.inr lt)
      obtain ⟨g,new,_,rfl,rfl⟩ := rule
      refine ⟨k,v,w,D,p,le,sub.trans ⟨_,rfl⟩,?_⟩
      simp [Memory.append,List.filter_append,eq,lt.not_ge]
    have closed := done.resolve_right lt
    have p := prev.replace hp rule loc
    rw [closed] at p
    exact ⟨_,_,_,_,p,(le_of_not_gt lt).trans (le_max_right _ _),List.prefix_rfl,
      List.filter_eq_self.mpr fun e he =>
        decide_eq_true ((p.history.past e he).trans (le_of_not_gt lt))⟩

/-- Each ticket time has a chosen prefix ending after its entire group. -/
theorem closed_at_ticket (ht : t ∈ z.ticketTimes) :
    ∃ k y H, d.A.Chosen d.γ k t y H ∅ ∧ y.log <+: z.data.log := by
  obtain ⟨e,he,rfl⟩ := z.mem_ticketTimes.mp ht
  obtain ⟨k,v,y,H,run,le,sub,eq⟩ := through_aux (t := e.time) z.history (.inl rfl)
  rw [max_eq_right (z.history.history.valid e he).time.1.le] at le
  have mem : e ∈ y.log := by rw [← eq]; simp [he]
  exact ⟨k,y,H,le_antisymm le (run.history.past e mem) ▸ run,sub⟩

theorem group_time (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    t = 0 ∨ t ∈ z.ticketTimes := by
  by_cases nil : x.log = []
  · exact .inl (run.links.closed.1 nil).2.1
  have last := run.links.closed.2 (x.log.getLast nil)
    (by rw [List.getLast?_eq_some_getLast nil]; rfl)
  exact .inr (z.mem_ticketTimes.mpr ⟨_,sub.subset (List.getLast_mem nil),last.2.1.symm⟩)

theorem group_not_ordinary (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    ¬ z.OrdinaryTime t := by
  intro ht
  exact (group_time run sub).elim ht.1.1.ne' ht.2

/-- A flight landing always uses the special readout, including a clear end. -/
theorem Lands.not_ordinary (land : z.Lands x F t) : ¬ z.OrdinaryTime t := by
  intro ht
  rcases land with ⟨e,rest,split,time,_⟩ | ⟨_,time,_⟩
  · exact ht.2 (z.mem_ticketTimes.mpr ⟨e,by simp [split],time⟩)
  exact ht.1.2.ne time

private theorem group_le_stop (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    t ≤ z.stop := by
  rcases group_time run sub with rfl | ht
  · exact (z.history.forget.clock zero_le_one).1
  obtain ⟨e,he,rfl⟩ := z.mem_ticketTimes.mp ht
  exact z.history.history.past e he

variable (z)

/-- Both readouts use the last edit through the specified relative time.
Only a clear arrival at one takes a scene from the final flight. -/
def readSpecial (t : ℝ) {α : Type} (group : Scene ℕ → Data → α) (clear : α) : α :=
  if t = 1 ∧ z.stop < 1 then clear else
    match (z.data.log.filter (fun e => decide (e.time ≤ t))).getLast? with
    | none => group d.A.scene d.A.entries
    | some e => group (e.after d.A) e.next

private theorem readSpecial_closed {α : Type} (group : Scene ℕ → Data → α) (clear : α)
    (run : d.A.Chosen d.γ n u x F ∅)
    (eq : z.data.log.filter (fun e => decide (e.time ≤ t)) = x.log)
    (other : ¬ (t = 1 ∧ z.stop < 1)) :
    z.readSpecial t group clear = group F x.entries := by
  rw [readSpecial,ite_eq_right other,eq]
  by_cases nil : x.log = []
  · obtain ⟨data,_,scene⟩ := run.links.closed.1 nil
    rw [nil,data,scene]
    rfl
  obtain ⟨data,_,scene⟩ := run.links.closed.2 (x.log.getLast nil)
    (by rw [List.getLast?_eq_some_getLast nil]; rfl)
  rw [List.getLast?_eq_some_getLast nil,data,scene]

theorem readSpecial_group {α : Type} (group : Scene ℕ → Data → α) (clear : α)
    (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    z.readSpecial t group clear = group F x.entries :=
  z.readSpecial_closed group clear run (group_log run sub) fun h =>
    h.2.not_ge (h.1 ▸ group_le_stop run sub)

/-- Endpoint profiles in relative time, with the shared empty-scene state. -/
def specialFlow : Flow := fun t =>
  z.readSpecial t (fun F f => z.eventProfile F ∅ f) (z.eventProfile z.final ∅ z.data.entries)

/-- Group rows have nominal speeds. A clear terminal row keeps the
speeds of the flight reaching it. -/
def specialRows (models : LineFans L) (R : ℝ) : ℝ → RunInput.Row := fun t =>
  z.readSpecial t (fun F f => gapRow models R (F.withSpeeds (nominal G d.A.c f)) f)
    (gapRow models R z.final z.data.entries)

variable (models : LineFans L) (R : ℝ)

theorem specialFlow_group (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    z.specialFlow t = z.eventProfile F ∅ x.entries :=
  z.readSpecial_group _ _ run sub

theorem specialRows_group (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    z.specialRows models R t =
      gapRow models R (F.withSpeeds (nominal G d.A.c x.entries)) x.entries :=
  z.readSpecial_group _ _ run sub

theorem specialFlow_start : z.specialFlow 0 = z.eventProfile d.A.scene ∅ d.A.entries :=
  z.specialFlow_group .start ⟨z.data.log,rfl⟩

theorem specialRows_start : z.specialRows models R 0 =
    gapRow models R (d.A.scene.withSpeeds (nominal G d.A.c d.A.entries)) d.A.entries :=
  z.specialRows_group models R .start ⟨z.data.log,rfl⟩

theorem specialFlow_terminal : z.specialFlow 1 = z.eventProfile z.final ∅ z.data.entries := by
  rcases z.endTime with ⟨time,scene⟩ | ⟨lt,_⟩
  · rw [scene,← time]
    exact z.specialFlow_group z.history List.prefix_rfl
  rw [specialFlow,readSpecial,ite_eq_left ⟨rfl,lt⟩]

theorem specialRows_clear (lt : z.stop < 1) :
    z.specialRows models R 1 = gapRow models R z.final z.data.entries := by
  rw [specialRows,readSpecial,ite_eq_left ⟨rfl,lt⟩]

theorem specialRows_terminal : z.specialRows models R 1 =
    if z.stop < 1 then gapRow models R z.final z.data.entries else
      gapRow models R (z.final.withSpeeds (nominal G d.A.c z.data.entries)) z.data.entries := by
  rcases z.endTime with ⟨time,scene⟩ | ⟨lt,_⟩
  · rw [ite_eq_right (not_lt.mpr time.ge),scene,← time]
    exact z.specialRows_group models R z.history List.prefix_rfl
  rw [ite_eq_left lt,z.specialRows_clear models R lt]

/-- The closed prefix at the indicated occurrence contains the entire
given initial segment, including the indicated ticket. -/
theorem closed_at_split {prior rest : List Ticket} {e : Ticket}
    (split : z.data.log = prior ++ e :: rest) :
    ∃ k y H r, d.A.Chosen d.γ k e.time y H ∅ ∧ y.log <+: z.data.log ∧
      y.log = prior ++ e :: r := by
  have ht := z.mem_ticketTimes.mpr ⟨e,by simp [split],rfl⟩
  obtain ⟨k,y,H,run,sub⟩ := closed_at_ticket ht
  have ord := z.history.history.order
  rw [split,List.pairwise_append] at ord
  have past : prior.filter (fun b => decide (b.time ≤ e.time)) = prior :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true (ord.2.2 b hb e (by simp)).1
  refine ⟨k,y,H,rest.filter (fun b => decide (b.time ≤ e.time)),run,sub,?_⟩
  rw [← group_log run sub,split,List.filter_append,past]
  simp

/-- Read the post-group profile with the incoming word of the first ticket. -/
theorem specialFlow_ticket {prior rest : List Ticket} {e : Ticket}
    {y : Speed} {l : List ℕ} {a : State} (split : z.data.log = prior ++ e :: rest)
    (past : ∀ b ∈ prior, b.time < e.time)
    (ord : Order e.before (nominal G d.A.c e.trace) (e.before.arrivals 0) y l)
    (path : Chain e.trace a l a) :
    z.specialFlow e.time = chainProfile y l e.trace a := by
  obtain ⟨_,_,_,_,run,sub,cut⟩ := z.closed_at_split split
  rw [z.specialFlow_group run sub]
  exact z.eventProfile_group run sub cut rfl past ord path

theorem specialFlow_clear (lt : z.stop < 1) :
    z.specialFlow 1 = gapProfile z.final z.data.entries z.fallback := by
  rw [z.specialFlow_terminal]
  apply z.row.cyclic.fullProfile_gap
  obtain ⟨_,v,tune,clear,final⟩ := z.endTime.resolve_left fun same => lt.ne same.1
  rw [final]
  simp only [Scene.move_site_zero]
  exact tune.adjustment.regular.separated.injective (clear _ ⟨sub_pos.mpr lt,le_rfl⟩)

/-! The special readouts take relative times. The timeline supplies an
absolute time to each fallback, hence the subtraction in each use below. -/

variable (s : ℝ) (b : State)

theorem timelineRow_off (other : ℝ → RunInput.Row) (bad : ¬ z.OrdinaryTime (τ-s)) :
    z.timelineRow s models R other τ = other τ := by
  rw [timelineRow,readFlight,dite_eq_right bad]

theorem timeline_special (bad : ¬ z.OrdinaryTime t) :
    z.timeline s b (fun r => z.specialFlow (r-s)) (s+t) = z.specialFlow t := by
  rw [timeline_off (by rwa [add_sub_cancel_left]),add_sub_cancel_left]

theorem timelineRow_special (bad : ¬ z.OrdinaryTime t) :
    z.timelineRow s models R (fun r => z.specialRows models R (r-s)) (s+t) =
      z.specialRows models R t := by
  rw [z.timelineRow_off models R s _ (by rwa [add_sub_cancel_left]),add_sub_cancel_left]

theorem timeline_group (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    z.timeline s b (fun r => z.specialFlow (r-s)) (s+t) = z.eventProfile F ∅ x.entries :=
  (z.timeline_special s b (group_not_ordinary run sub)).trans (z.specialFlow_group run sub)

theorem timelineRow_group (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    z.timelineRow s models R (fun r => z.specialRows models R (r-s)) (s+t) =
      gapRow models R (F.withSpeeds (nominal G d.A.c x.entries)) x.entries :=
  (z.timelineRow_special models R s (group_not_ordinary run sub)).trans
    (z.specialRows_group models R run sub)

theorem timeline_start :
    z.timeline s b (fun r => z.specialFlow (r-s)) s = z.eventProfile d.A.scene ∅ d.A.entries := by
  have eq := z.timeline_group s b .start ⟨z.data.log,rfl⟩
  rw [add_zero] at eq
  exact eq

theorem timeline_terminal :
    z.timeline s b (fun r => z.specialFlow (r-s)) (s+1) = z.eventProfile z.final ∅ z.data.entries :=
  (z.timeline_special s b (fun ht => lt_irrefl _ ht.1.2)).trans z.specialFlow_terminal

theorem timelineRow_start :
    z.timelineRow s models R (fun r => z.specialRows models R (r-s)) s =
      gapRow models R (d.A.scene.withSpeeds (nominal G d.A.c d.A.entries)) d.A.entries := by
  have eq := z.timelineRow_group models R s .start ⟨z.data.log,rfl⟩
  rw [add_zero] at eq
  exact eq

theorem timelineRow_terminal :
    z.timelineRow s models R (fun r => z.specialRows models R (r-s)) (s+1) =
      if z.stop < 1 then gapRow models R z.final z.data.entries else
        gapRow models R (z.final.withSpeeds (nominal G d.A.c z.data.entries)) z.data.entries :=
  (z.timelineRow_special models R s (fun ht => lt_irrefl _ ht.1.2)).trans
    (z.specialRows_terminal models R)

namespace Tracks
variable {z} (h : z.Tracks) (s : ℝ) (models : LineFans L) (R : ℝ)

/-- The diagram reads the special row in any flow agreeing with the
endpoint profile at the observation. -/
theorem specialRowData (errors : z.PrefixErrors) {U : Flow}
    (special : t = 0 ∨ t = 1 ∨ t ∈ z.ticketTimes) (profile : U (s+t) = z.specialFlow t) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (h.diagram.runAt z.data.size s U)
      (s+t) (z.specialRows models R t) := by
  have group {n : ℕ} {x : Memory} {F : Scene ℕ}
      (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
      FanReadout.RowData models d.A.domain R d.A.c d.A.ε (h.diagram.runAt z.data.size s U)
        (s+t) (z.specialRows models R t) := by
    obtain ⟨err⟩ := errors run sub
    let cut := run.endpoint (initial ((plan.grid j).grid.cut 0))
    rw [z.specialRows_group models R run sub]
    exact h.groupData run sub err cut.order cut.chain
      (profile.trans ((z.specialFlow_group run sub).trans (z.eventProfile_endpoint run sub cut)))
      models R
  rcases special with rfl | rfl | ht
  · exact group .start ⟨z.data.log,rfl⟩
  · rcases z.endTime with ⟨time,_⟩ | ⟨lt,_⟩
    · exact group (time ▸ z.history) List.prefix_rfl
    obtain ⟨err⟩ := errors z.history List.prefix_rfl
    rw [z.specialRows_clear models R lt]
    exact h.clearData lt err (profile.trans (z.specialFlow_clear lt)) models R
  obtain ⟨_,_,_,run,sub⟩ := closed_at_ticket ht
  exact group run sub

variable (b : State)

theorem timeline_special_rowData (errors : z.PrefixErrors)
    (ht : τ ∈ Icc s (s+1)) (bad : ¬ z.OrdinaryTime (τ-s)) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε
      (h.diagram.runAt z.data.size s (z.timeline s b (fun r => z.specialFlow (r-s)))) τ
      (z.timelineRow s models R (fun r => z.specialRows models R (r-s)) τ) := by
  have special : τ-s = 0 ∨ τ-s = 1 ∨ τ-s ∈ z.ticketTimes := by
    by_contra! no
    exact bad ⟨⟨(sub_nonneg.mpr ht.1).lt_of_ne no.1.symm,
      (sub_le_iff_le_add'.mpr ht.2).lt_of_ne no.2.1⟩,no.2.2⟩
  have data := h.specialRowData s models R errors special (z.timeline_special s b bad)
  rwa [← z.timelineRow_special models R s bad,add_sub_cancel] at data

/-- Absolute-time row data throughout the closed unit interval. -/
theorem timeline_rowData_all (errors : z.PrefixErrors) (ht : τ ∈ Icc s (s+1)) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε
      (h.diagram.runAt z.data.size s (z.timeline s b (fun r => z.specialFlow (r-s)))) τ
      (z.timelineRow s models R (fun r => z.specialRows models R (r-s)) τ) := by
  by_cases ord : z.OrdinaryTime (τ-s)
  · exact h.timeline_rowData s b _ models R _ errors ord
  exact h.timeline_special_rowData s models R b errors ht ord

end Tracks

private theorem prefix_ball (run : d.A.Chosen d.γ n t x F ∅) :
    Inside (closedBall base d.R) F x.entries := by
  have safe := ((d.script.conclusion d.scale).prefixes run.forget).2.1
  obtain ⟨_,_,_,_,_,cur⟩ := d.script.project run.forget safe
  have sub := closedBall_subset_closedBall (x := base) safe.1
  exact fun i hi => ⟨sub (cur.states i hi).1,sub (cur.states i hi).2⟩

/-- The same live labels and entries supply the profile and every
choice of line model. The speed function affects only the row. -/
theorem special_spec (t : ℝ) :
    ∃ F f v, Cyclic F (nominal G d.A.c f) ∅ f ∧ Inside (closedBall base d.R) F f ∧
      z.specialFlow t = z.eventProfile F ∅ f ∧
      ∀ {L : LineSolver G base} (models : LineFans L) (R : ℝ),
        z.specialRows models R t = gapRow models R (F.withSpeeds v) f := by
  by_cases clear : t = 1 ∧ z.stop < 1
  · obtain ⟨rfl,lt⟩ := clear
    refine ⟨z.final,z.data.entries,z.final.speed,z.row.cyclic,?_,z.specialFlow_terminal,
      fun models R => z.specialRows_clear models R lt⟩
    obtain ⟨_,_,_,_,final⟩ := z.endTime.resolve_left fun same => lt.ne same.1
    rw [final]
    exact prefix_ball (F := z.last) z.history
  obtain ⟨_,_,x,F,run,_,_,eq⟩ := through_aux (t := t) z.history (.inl rfl)
  have safe := d.script.safe d.scale run.forget
  exact ⟨F,x.entries,nominal G d.A.c x.entries,(Clock.tight run.forget safe).cyclic,
    prefix_ball run,z.readSpecial_closed _ _ run eq clear,
    fun _ _ => z.readSpecial_closed _ _ run eq clear⟩

theorem specialRows_ball (t : ℝ) :
    ∀ i, let p := (z.specialRows models R t).front i
         p.left ∈ closedBall base d.R ∧ p.right ∈ closedBall base d.R := by
  obtain ⟨F,f,v,_,inside,_,rows⟩ := z.special_spec t
  rw [rows models R]
  intro i
  exact inside _ ((F.withSpeeds v).labels.equivFin.symm i).property

theorem specialFlow_periodic (t : ℝ) : Function.Periodic (z.specialFlow t) 1 := by
  obtain ⟨_,_,_,cyc,_,eq,_⟩ := z.special_spec t
  rw [eq]
  exact cyc.fullProfile_periodic _

theorem specialFlow_mem {Ω : Set State} (start : initial ((plan.grid j).grid.cut 0) ∈ Ω)
    (sub : closedBall base d.R ⊆ Ω) (t w : ℝ) : z.specialFlow t w ∈ Ω := by
  obtain ⟨_,_,_,cyc,inside,eq,_⟩ := z.special_spec t
  rw [eq]
  exact cyc.fullProfile_mem (fun i hi => ⟨sub (inside i hi).1,sub (inside i hi).2⟩)
    (z.fallback_mem start sub) w

theorem specialFlow_ball (start : initial ((plan.grid j).grid.cut 0) ∈ closedBall base d.R)
    (t w : ℝ) : z.specialFlow t w ∈ closedBall base d.R :=
  z.specialFlow_mem start (Subset.refl _) t w

theorem specialFlow_domain (start : initial ((plan.grid j).grid.cut 0) ∈ d.A.domain)
    (t w : ℝ) : z.specialFlow t w ∈ d.A.domain :=
  z.specialFlow_mem start (closedBall_subset_closedBall d.script.limit) t w

/-- On open flights the ordered profile is the gap profile because all
sites are distinct. Elsewhere the special readout already uses this order. -/
theorem timeline_spec (τ : ℝ) :
    ∃ F f v a, Cyclic F (nominal G d.A.c f) ∅ f ∧ Inside (closedBall base d.R) F f ∧
      (a = b ∨ a = z.fallback) ∧
      z.timeline s b (fun r => z.specialFlow (r-s)) τ =
        fullProfile F (nominal G d.A.c f) ∅ f a ∧
      ∀ {L : LineSolver G base} (models : LineFans L) (R : ℝ),
        z.timelineRow s models R (fun r => z.specialRows models R (r-s)) τ =
          gapRow models R (F.withSpeeds v) f := by
  by_cases ord : z.OrdinaryTime (τ-s)
  · obtain ⟨f⟩ := ord.flight
    let D := (f.F.withSpeeds f.v).move (τ-s-f.u)
    have safe := d.script.safe d.scale f.depart.forget
    have clear := f.clear _ f.lt
    have row := (Clock.tight f.depart.forget safe).fly_clear f.tune.adjustment f.pos.le clear
    refine ⟨D,f.x.entries,f.v,b,row.cyclic,prefix_ball (F := f.F) f.depart,.inl rfl,?_,?_⟩
    · rw [timeline,f.read_eq]
      symm
      apply row.cyclic.fullProfile_gap
      simp only [Scene.move_site_zero]
      exact f.tune.adjustment.regular.separated.injective (clear _ ⟨f.pos,le_rfl⟩)
    intro L models R
    rw [timelineRow,f.read_eq]
    rfl
  obtain ⟨F,f,v,cyc,inside,eq,rows⟩ := z.special_spec (τ-s)
  refine ⟨F,f,v,z.fallback,cyc,inside,.inr rfl,(timeline_off ord _ _).trans eq,?_⟩
  exact fun models R => (z.timelineRow_off models R s _ ord).trans (rows models R)

theorem timeline_periodic (τ : ℝ) :
    Function.Periodic (z.timeline s b (fun r => z.specialFlow (r-s)) τ) 1 := by
  obtain ⟨_,_,_,_,cyc,_,_,eq,_⟩ := z.timeline_spec s b τ
  rw [eq]
  exact cyc.fullProfile_periodic _

theorem timeline_mem {Ω : Set State} (start : initial ((plan.grid j).grid.cut 0) ∈ Ω)
    (sub : closedBall base d.R ⊆ Ω) (τ w : ℝ) :
    z.timeline s z.fallback (fun r => z.specialFlow (r-s)) τ w ∈ Ω := by
  obtain ⟨_,_,_,a,cyc,inside,ha,eq,_⟩ := z.timeline_spec s z.fallback τ
  rw [eq,show a = z.fallback from ha.elim id id]
  exact cyc.fullProfile_mem (fun i hi => ⟨sub (inside i hi).1,sub (inside i hi).2⟩)
    (z.fallback_mem start sub) w

theorem timeline_ball (start : initial ((plan.grid j).grid.cut 0) ∈ closedBall base d.R)
    (τ w : ℝ) : z.timeline s z.fallback (fun r => z.specialFlow (r-s)) τ w ∈ closedBall base d.R :=
  z.timeline_mem s start (Subset.refl _) τ w

theorem timeline_domain (start : initial ((plan.grid j).grid.cut 0) ∈ d.A.domain)
    (τ w : ℝ) : z.timeline s z.fallback (fun r => z.specialFlow (r-s)) τ w ∈ d.A.domain :=
  z.timeline_mem s start (closedBall_subset_closedBall d.script.limit) τ w

/-- Both sides of each front lie in the smaller driver ball, independently
of the state supplied on an empty scene. -/
theorem timelineRow_ball (τ : ℝ) :
    ∀ i, let p := (z.timelineRow s models R (fun r => z.specialRows models R (r-s)) τ).front i
         p.left ∈ closedBall base d.R ∧ p.right ∈ closedBall base d.R := by
  obtain ⟨F,f,v,_,_,inside,_,_,rows⟩ := z.timeline_spec s z.fallback τ
  rw [rows models R]
  intro i
  exact inside _ ((F.withSpeeds v).labels.equivFin.symm i).property

theorem Tracks.timeline_rowData_ball {z : d.End} (h : z.Tracks)
    (s : ℝ) (models : LineFans L) (R : ℝ) (b : State)
    (errors : z.PrefixErrors) (ht : τ ∈ Icc s (s+1)) :
    FanReadout.RowData models (closedBall base d.R) R d.A.c d.A.ε
      (h.diagram.runAt z.data.size s (z.timeline s b (fun r => z.specialFlow (r-s)))) τ
      (z.timelineRow s models R (fun r => z.specialRows models R (r-s)) τ) :=
  { h.timeline_rowData_all s models R b errors ht with states := z.timelineRow_ball models R s τ }

end Driver.End
end Cycle
end PeriodicEuler
end
end
