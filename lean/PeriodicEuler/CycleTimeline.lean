-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleAlign

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Localize

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {initial : Profile}
    {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}

namespace Driver.End
variable (z : d.End)

/-- All edits, including mixed crossings, with a simultaneous group counted once. -/
def ticketTimes : Finset ℝ := (z.data.log.map Ticket.time).toFinset

theorem mem_ticketTimes {t : ℝ} :
    t ∈ z.ticketTimes ↔ ∃ e ∈ z.data.log, e.time = t := by
  simp [ticketTimes]

def OrdinaryTime (t : ℝ) : Prop := t ∈ Ioo (0 : ℝ) 1 ∧ t ∉ z.ticketTimes

/-- A whole open flight containing the observation. The departure has processed
all simultaneous arrivals. The landing reads the next ticket or the final scene. -/
@[ext] structure FlightAt (t : ℝ) where
  n : ℕ
  u : ℝ
  x : Memory
  F : Scene ℕ
  v : Speed
  Δ : ℝ
  depart : d.A.Chosen d.γ n u x F ∅
  tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v
  positive : 0 < Δ
  land : z.Lands x ((F.withSpeeds v).move Δ) (u+Δ)
  clear : ∀ h < Δ, (F.withSpeeds v).Clear h
  pos : 0 < t-u
  lt : t-u < Δ

variable {z} {n : ℕ} {t u T s : ℝ} {x y : Memory} {F H : Scene ℕ} {q : Pending}

private theorem last_or_empty (l : List Ticket) :
    l = [] ∨ ∃ e ∈ l, e ∈ l.getLast? := by
  induction l using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton l e _ => exact .inr ⟨e, by simp, by simp⟩

private theorem OrdinaryTime.ne_depart (ht : z.OrdinaryTime t)
    (p : d.A.Chosen d.γ n u x F ∅) (sub : x.log <+: z.data.log) : t ≠ u := by
  rcases last_or_empty x.log with empty | ⟨e,mem,last⟩
  · rw [(p.links.closed.1 empty).2.1]
    exact ht.1.1.ne'
  intro eq
  have time := (p.links.closed.2 e last).2.1
  exact ht.2 (z.mem_ticketTimes.mpr ⟨e,sub.subset mem,time.symm.trans eq.symm⟩)

/-- Walk back through the chosen execution. If there are pending arrivals,
the first still unprocessed edit witnesses the landing of the incoming flight. -/
private theorem OrdinaryTime.before (ht : z.OrdinaryTime t)
    (p : d.A.Chosen d.γ n u x F q) (lt : t < u) (sub : x.log <+: z.data.log)
    (next : q.Nonempty → z.Lands x F u) : Nonempty (z.FlightAt t) := by
  induction p with
  | start => exact (ht.1.1.not_gt lt).elim
  | @fly n u Δ x F v prev tune first _ ih =>
    rcases (ht.ne_depart prev sub).lt_or_gt with earlier | later
    · exact ih earlier sub (fun h => (Finset.not_nonempty_empty h).elim)
    exact ⟨⟨n,u,x,F,v,Δ,prev,tune,first.pos,next first.hit,
      fun _ h a ha => first.before a ⟨ha.1,ha.2.trans_lt h⟩,
      sub_pos.mpr later,by linarith only [lt]⟩⟩
  | @replace n u x y F H q pair prev hp rule _ ih =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    let e : Ticket := ⟨u,F,pair,x.entries,g,new⟩
    obtain ⟨l,eq⟩ := sub
    change (x.log ++ [e]) ++ l = z.data.log at eq
    rw [List.append_assoc, List.singleton_append] at eq
    exact ih lt ⟨e :: l,eq⟩ (fun _ => .inl ⟨e,l,eq.symm,rfl,rfl,rfl⟩)

/-- The trip from the last closed prefix to time one can be the entire run. -/
theorem terminal_flight (z : d.End) (lo : z.stop < t) (hi : t < 1) :
    ∃ f : z.FlightAt t, f.u = z.stop ∧ f.x = z.data ∧ f.F = z.last ∧
      f.Δ = 1 - z.stop ∧ (f.F.withSpeeds f.v).Clear f.Δ := by
  rcases z.endTime with same | ⟨lt,v,tune,clear,final⟩
  · exact ((lo.trans hi).ne same.1).elim
  have land : z.Lands z.data ((z.last.withSpeeds v).move (1-z.stop)) (z.stop+(1-z.stop)) :=
    .inr ⟨rfl,add_sub_cancel _ _,final⟩
  exact ⟨⟨z.n,z.stop,z.data,z.last,v,1-z.stop,z.history,tune,sub_pos.mpr lt,land,
    fun _ h a ha => clear a ⟨ha.1,ha.2.trans h.le⟩,sub_pos.mpr lo,by linarith only [hi]⟩,
    rfl,rfl,rfl,rfl,clear⟩

theorem OrdinaryTime.flight (ht : z.OrdinaryTime t) : Nonempty (z.FlightAt t) := by
  rcases (ht.ne_depart z.history List.prefix_rfl).lt_or_gt with earlier | later
  · exact ht.before z.history earlier List.prefix_rfl (fun h => (Finset.not_nonempty_empty h).elim)
  exact ⟨(z.terminal_flight later ht.1.2).choose⟩

/-- The suffix starts at the landing time, including every edit of that group. -/
theorem Lands.suffix (a : z.Lands x F T) :
    T ≤ 1 ∧ ∃ l, z.data.log = x.log ++ l ∧ ∀ e ∈ l, T ≤ e.time := by
  rcases a with ⟨e,l,split,rfl,_,_⟩ | ⟨rfl,rfl,_⟩
  · have ord := z.history.history.order
    rw [split,List.pairwise_append,List.pairwise_cons] at ord
    refine ⟨(z.history.history.valid e (by simp [split])).time.2,e::l,split,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | mem
    · exact le_rfl
    exact (ord.2.1.1 f mem).1
  exact ⟨le_rfl,[],by simp,by simp⟩

theorem Lands.unique (a : z.Lands x F u) (b : z.Lands x H T) : u = T ∧ F = H := by
  rcases a with ⟨e,l,left,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases b with ⟨f,r,right,rfl,rfl,_⟩ | ⟨eq,rfl,rfl⟩
  · have same : e :: l = f :: r := List.append_cancel_left (left.symm.trans right)
    rw [(List.cons.inj same).1]
    exact ⟨rfl,rfl⟩
  · rw [eq] at left
    simpa using congrArg List.length left
  · simpa using congrArg List.length right
  exact ⟨rfl,rfl⟩

private theorem closed_eq {k : ℕ} (p : d.A.Chosen d.γ n u x F ∅)
    (r : d.A.Chosen d.γ k T y H ∅) (logs : x.log = y.log) :
    n = k ∧ u = T ∧ x = y ∧ F = H := by
  have count := (Clock.invariant p.forget).1.symm.trans
    ((congrArg List.length logs).trans (Clock.invariant r.forget).1)
  have same (entries : x.entries = y.entries) : x = y := by
    cases x
    cases y
    simp only [Memory.mk.injEq]
    exact ⟨entries,logs⟩
  rcases last_or_empty x.log with empty | ⟨e,_,last⟩
  · obtain ⟨f,t₁,h⟩ := p.links.closed.1 empty
    obtain ⟨g,t₂,i⟩ := r.links.closed.1 (logs.symm.trans empty)
    exact ⟨count,t₁.trans t₂.symm,same (f.trans g.symm),h.trans i.symm⟩
  obtain ⟨f,t₁,h⟩ := p.links.closed.2 e last
  obtain ⟨g,t₂,i⟩ := r.links.closed.2 e (by rwa [← logs])
  exact ⟨count,t₁.trans t₂.symm,same (f.trans g.symm),h.trans i.symm⟩

namespace FlightAt
variable (f : z.FlightAt t)

include f in
theorem ordinary : z.OrdinaryTime t := by
  obtain ⟨bound,l,split,future⟩ := f.land.suffix
  have lo := sub_pos.mp f.pos
  have hi : t < f.u + f.Δ := by linarith only [f.lt]
  refine ⟨⟨(f.depart.forget.clock zero_le_one).1.trans_lt lo,hi.trans_le bound⟩,?_⟩
  intro bad
  obtain ⟨e,mem,rfl⟩ := z.mem_ticketTimes.mp bad
  rw [split] at mem
  rcases List.mem_append.mp mem with past | later
  · exact lo.not_ge (f.depart.history.past e past)
  exact hi.not_ge (future e later)

/-- Cutting the full list strictly before the observation recovers the exact
departure log, including all older mixed and simultaneous edits. -/
theorem log_eq :
    f.x.log = z.data.log.filter (fun e => decide (e.time < t)) := by
  obtain ⟨_,l,split,future⟩ := f.land.suffix
  have past : f.x.log.filter (fun e => decide (e.time < t)) = f.x.log := by
    apply List.filter_eq_self.mpr
    exact fun e he => decide_eq_true ((f.depart.history.past e he).trans_lt (sub_pos.mp f.pos))
  have rest : l.filter (fun e => decide (e.time < t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have later := future e he
    simp only [decide_eq_true_eq]
    linarith only [later,f.lt]
  rw [split,List.filter_append,past,rest,List.append_nil]

/-- The last edit fixes the closed row. The next ticket (or terminal scene)
fixes both the duration and the entire adjusted speed function. -/
theorem unique (g : z.FlightAt t) : f = g := by
  obtain ⟨count,time,data,scene⟩ := closed_eq f.depart g.depart (f.log_eq.trans g.log_eq.symm)
  have land := f.land
  rw [data] at land
  obtain ⟨finish,moved⟩ := land.unique g.land
  exact FlightAt.ext count time data scene (congrArg Scene.speed moved)
    (add_left_cancel (time ▸ finish : g.u + f.Δ = g.u + g.Δ))

instance : Subsingleton (z.FlightAt t) := ⟨unique⟩

end FlightAt

theorem ordinaryTime_iff : z.OrdinaryTime t ↔ Nonempty (z.FlightAt t) :=
  ⟨OrdinaryTime.flight,fun ⟨f⟩ => f.ordinary⟩

/-- On the absolute time interval, only the endpoints and translated tickets
must be discarded. -/
theorem ae_ordinaryTime (z : d.End) (s : ℝ) :
    ∀ᵐ τ ∂volume.restrict (Icc s (s+1)), z.OrdinaryTime (τ-s) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have skip (a : ℝ) : ∀ᵐ τ : ℝ, τ ≠ a := by simp [ae_iff]
  filter_upwards [skip s,skip (s+1),(z.ticketTimes.image (s + ·)).countable_toSet.ae_notMem volume]
    with τ lo hi avoid
  intro mem
  refine ⟨⟨sub_pos.mpr (mem.1.lt_of_ne lo.symm),?_⟩,fun bad => ?_⟩
  · linarith only [mem.2.lt_of_ne hi]
  exact avoid (Finset.mem_image.mpr ⟨τ-s,bad,add_sub_cancel _ _⟩)

theorem ae_flight (z : d.End) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), Nonempty (z.FlightAt t) := by
  simpa only [zero_add,sub_zero,ordinaryTime_iff] using z.ae_ordinaryTime 0

variable {L : LineSolver G base}

namespace FlightAt
variable (f : z.FlightAt t)

/-- Any other observation in this open interval uses the same departure and landing. -/
def atTime {r : ℝ} (pos : 0 < r-f.u) (lt : r-f.u < f.Δ) : z.FlightAt r :=
  ⟨f.n,f.u,f.x,f.F,f.v,f.Δ,f.depart,f.tune,f.positive,f.land,f.clear,pos,lt⟩

def profile (b : State) : Profile :=
  gapFlow (f.F.withSpeeds f.v) f.x.entries b (t-f.u)

def row (models : LineFans L) (R : ℝ) : RunInput.Row :=
  gapRow models R ((f.F.withSpeeds f.v).move (t-f.u)) f.x.entries

end FlightAt

/-- Select the same flight for the profile and the row. -/
def readFlight (z : d.End) (t : ℝ) {α : Type} (read : ∀ {r}, z.FlightAt r → α)
    (other : α) : α :=
  if ht : z.OrdinaryTime t then read ht.flight.some else other

theorem FlightAt.read_eq (f : z.FlightAt t) {α : Type}
    (read : ∀ {r}, z.FlightAt r → α) (other : α) :
    z.readFlight t read other = read f := by
  rw [readFlight,dite_eq_left f.ordinary,f.ordinary.flight.some.unique f]

/-- The state b fills an empty moving row. The arbitrary fallback is consulted
only outside open flights and uses the absolute time coordinate. -/
def timeline (z : d.End) (s : ℝ) (b : State) (fallback : Flow) : Flow := fun τ =>
  z.readFlight (τ-s) (fun f => f.profile b) (fallback τ)

def timelineRow (z : d.End) (s : ℝ) (models : LineFans L) (R : ℝ)
    (other : ℝ → RunInput.Row) (τ : ℝ) : RunInput.Row :=
  z.readFlight (τ-s) (fun f => f.row models R) (other τ)

theorem timeline_off {τ : ℝ} (bad : ¬ z.OrdinaryTime (τ-s)) (b : State) (fallback : Flow) :
    z.timeline s b fallback τ = fallback τ := by
  rw [timeline,readFlight,dite_eq_right bad]

namespace FlightAt
variable (f : z.FlightAt t) (s : ℝ) (b : State) (fallback : Flow)
    (models : LineFans L) (R : ℝ) (other : ℝ → RunInput.Row)

theorem timeline_eq :
    z.timeline s b fallback (s+t) = gapFlow (f.F.withSpeeds f.v) f.x.entries b (t-f.u) := by
  rw [timeline,add_sub_cancel_left,f.read_eq]
  rfl

theorem timelineRow_eq : z.timelineRow s models R other (s+t) = f.row models R := by
  rw [timelineRow,add_sub_cancel_left,f.read_eq]

/-- The affine continuation agrees with the actual flow on the whole open flight. -/
theorem timeline_on {a : ℝ} (ha : 0 < a) (lt : a < f.Δ) :
    z.timeline s b fallback (s+(f.u+a)) = gapFlow (f.F.withSpeeds f.v) f.x.entries b a := by
  let g := f.atTime (r := f.u+a) (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
  change z.timeline s b fallback (s+(f.u+a)) =
    gapFlow (g.F.withSpeeds g.v) g.x.entries b a
  rw [g.timeline_eq]
  change gapFlow _ _ _ (f.u+a-f.u) = _
  rw [add_sub_cancel_left]

/-- Near an interior time the actual flow has the affine gap description
required by the local fan comparison, even on a flight with no labels. -/
theorem timeline_gaps :
    LocalFans.Ordinary (f.row models R) (fun h => z.timeline s b fallback (s+t+h)) := by
  let D := (f.F.withSpeeds f.v).move (t-f.u)
  have agree : ∀ᶠ h in 𝓝 (0 : ℝ),
      z.timeline s b fallback (s+t+h) = gapFlow D f.x.entries b h := by
    have lo := neg_lt_zero.mpr f.pos
    have hi := sub_pos.mpr f.lt
    filter_upwards [Ioo_mem_nhds lo hi] with h hh
    have eq := f.timeline_on s b fallback (a := t-f.u+h)
      (by linarith only [hh.1]) (by linarith only [hh.2])
    rw [← add_assoc f.u,add_sub_cancel,← add_assoc s] at eq
    exact eq.trans (congrFun (gapFlow_add _ _ _ _) h)
  have clear := f.clear _ f.lt
  have safe := d.script.safe d.scale f.depart.forget
  have row := (Clock.tight f.depart.forget safe).fly_clear f.tune.adjustment f.pos.le clear
  have distinct : InjOn (fun i => D.site i 0) (D.labels : Set ℕ) := by
    simp only [D,Scene.move_site_zero]
    exact f.tune.adjustment.regular.separated.injective (clear _ ⟨f.pos,le_rfl⟩)
  have ord := row.cyclic.ordinary distinct models R b
  refine ⟨ord.distinct,?_,?_⟩
  · filter_upwards [agree,ord.states] with h eq gaps
    rw [eq]
    exact gaps
  intro empty
  filter_upwards [agree,ord.empty empty] with h eq fixed
  rw [eq,agree.self_of_nhds]
  exact fixed

end FlightAt

theorem timeline_gaps (s : ℝ) (b : State) (fallback : Flow) (models : LineFans L)
    (R : ℝ) (other : ℝ → RunInput.Row) {τ : ℝ} (ht : z.OrdinaryTime (τ-s)) :
    LocalFans.Ordinary (z.timelineRow s models R other τ)
      (fun h => z.timeline s b fallback (τ+h)) := by
  obtain ⟨f⟩ := ht.flight
  have gaps := f.timeline_gaps s b fallback models R
  rwa [← f.timelineRow_eq s models R other,add_sub_cancel] at gaps

/-- Residual birth information is needed only on closed prefixes of this log. -/
def PrefixErrors (z : d.End) : Prop :=
  ∀ {k u x F}, d.A.Chosen d.γ k u x F ∅ → x.log <+: z.data.log →
    Nonempty (ErrorMap F x.entries (d.read.book x))

namespace Tracks
variable (h : z.Tracks) (s : ℝ) (b : State) (fallback : Flow)
    (models : LineFans L) (R : ℝ) (other : ℝ → RunInput.Row)

/-- Read a specified flight against the completed diagram, with no profile hypothesis. -/
theorem timeline_gapData (f : z.FlightAt t)
    (errors : ErrorMap f.F f.x.entries (d.read.book f.x)) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε
      (h.diagram.runAt z.data.size s (z.timeline s b fallback)) (s+t) (f.row models R) := by
  have data := h.gapData f.depart f.tune f.pos f.lt (f.clear _ f.lt) f.land errors
    (f.timeline_on s b fallback f.pos f.lt) models R
  rw [add_sub_cancel] at data
  exact data

theorem timeline_rowData (errors : z.PrefixErrors) {τ : ℝ} (ht : z.OrdinaryTime (τ-s)) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε
      (h.diagram.runAt z.data.size s (z.timeline s b fallback)) τ
      (z.timelineRow s models R other τ) := by
  obtain ⟨f⟩ := ht.flight
  obtain ⟨e⟩ := errors f.depart f.land.prefix
  have data := h.timeline_gapData s b fallback models R f e
  rwa [← f.timelineRow_eq s models R other,add_sub_cancel] at data

theorem ae_timeline_rowData (errors : z.PrefixErrors) :
    ∀ᵐ τ ∂volume.restrict (Icc s (s+1)),
      FanReadout.RowData models d.A.domain R d.A.c d.A.ε
        (h.diagram.runAt z.data.size s (z.timeline s b fallback)) τ
        (z.timelineRow s models R other τ) := by
  filter_upwards [z.ae_ordinaryTime s] with τ ht
  exact h.timeline_rowData s b fallback models R other errors ht

end Tracks

end Driver.End
end Cycle
end PeriodicEuler
end
end
