-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTimeline
public import PeriodicEuler.CycleJoin

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}
    {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}

namespace Driver.End
variable {z : d.End} {n r : ℕ} {t u s δ Δ T : ℝ} {x y : Memory}
    {F H : Scene ℕ} {v w : Speed}

private theorem log_cases (l : List Ticket) :
    l = [] ∨ ∃ a b, l = a ++ [b] := by
  induction l using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton a b _ => exact .inr ⟨a,b,rfl⟩

/-- The first unprocessed ticket is reached by a genuine first flight.
The last processed ticket fixes the departure, even after simultaneous edits. -/
private theorem first_of_split {e : Ticket} {l : List Ticket}
    (p : d.A.Chosen d.γ n t x F ∅) (split : z.data.log = x.log ++ e :: l)
    (later : t < e.time) : (F.withSpeeds e.before.speed).First (e.time - t) := by
  rcases log_cases x.log with nil | ⟨a,b,last⟩
  · obtain ⟨_,time,scene⟩ := p.links.closed.1 nil
    obtain ⟨_,_,_,flight⟩ := z.history.links.initial e (by simp [split,nil])
    rw [time,scene,sub_zero]
    exact flight.first
  have endLog : b ∈ x.log.getLast? := by simp [last]
  obtain ⟨_,time,scene⟩ := p.links.closed.2 b endLog
  rw [last,List.append_assoc,List.singleton_append] at split
  rw [time] at later
  rw [time,scene]
  obtain ⟨_,_,flight⟩ := (z.history.consecutive split).later later
  exact flight.first

/-- The speed field is stored in the arrival scene, so the landing test in
`Follows.cons` already rules out a collision anywhere inside the leg. -/
theorem Lands.clear (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (p : d.A.Chosen d.γ n t x F ∅) (pos : 0 < δ) :
    ∀ h < δ, (F.withSpeeds v).Clear h := by
  rcases land with ⟨e,l,split,time,scene,_⟩ | ⟨data,time,scene⟩
  · have first := first_of_split p split (time.symm ▸ lt_add_of_pos_right t pos)
    rw [time,scene,add_sub_cancel_left] at first
    exact fun _ h a ha => first.before a ⟨ha.1,ha.2.trans_lt h⟩
  have full : d.A.Ends d.γ z.n z.data z.final := ⟨_,_,z.history,z.endTime⟩
  rw [data] at full
  have clear : (F.withSpeeds z.final.speed).Clear (1-t) := by
    rcases log_cases x.log with nil | ⟨a,b,last⟩
    · obtain ⟨_,start,row⟩ := p.links.closed.1 nil
      rw [start,row,sub_zero]
      exact (full.terminal.1 nil).2.clear
    have endLog : b ∈ x.log.getLast? := by simp [last]
    obtain ⟨_,start,row⟩ := p.links.closed.2 b endLog
    have lt : b.time < 1 := start ▸ (lt_add_of_pos_right t pos).trans_eq time
    rw [start,row]
    exact ((full.terminal.2 b endLog).2.resolve_left (fun h => lt.ne h.1)).clear
  rw [scene,← time,add_sub_cancel_left] at clear
  exact fun _ h a ha => clear a ⟨ha.1,ha.2.trans h.le⟩

/-- Turn the data of any actual leg into the timeline flight at a chosen
interior observation. No extra clearance certificate is needed. -/
def Lands.flightAt (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (p : d.A.Chosen d.γ n t x F ∅)
    (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (obs : s ∈ Ioo t (t+δ)) : z.FlightAt s :=
  let pos := (lt_add_iff_pos_right t).mp (obs.1.trans obs.2)
  ⟨n,t,x,F,v,δ,p,tune,pos,land,land.clear p pos,sub_pos.mpr obs.1,sub_lt_iff_lt_add'.mpr obs.2⟩

/-- Two legs sharing an interior clock have identical closed prefixes,
speed functions, lengths and endpoints. Their individual labels may differ. -/
theorem Lands.overlap (a : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (b : z.Lands y ((H.withSpeeds w).move Δ) (u+Δ))
    (p : d.A.Chosen d.γ n t x F ∅) (q : d.A.Chosen d.γ r u y H ∅)
    (adj : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (adj' : SafeAdjustment G d.A.c d.γ d.A.ε H y.entries w)
    (left : s ∈ Ioo t (t+δ)) (right : s ∈ Ioo u (u+Δ)) :
    t = u ∧ t+δ = u+Δ ∧ δ = Δ ∧ F = H ∧ v = w ∧ x = y ∧ n = r := by
  have same := (a.flightAt p adj left).unique (b.flightAt q adj' right)
  exact ⟨congrArg FlightAt.u same, congrArg (fun f => f.u + f.Δ) same,
    congrArg FlightAt.Δ same, congrArg FlightAt.F same, congrArg FlightAt.v same,
    congrArg FlightAt.x same, congrArg FlightAt.n same⟩

/-- Positive duration of the intersection suffices, regardless of which
leg starts earlier. -/
theorem Lands.overlap_of_lt (a : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (b : z.Lands y ((H.withSpeeds w).move Δ) (u+Δ))
    (p : d.A.Chosen d.γ n t x F ∅) (q : d.A.Chosen d.γ r u y H ∅)
    (adj : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (adj' : SafeAdjustment G d.A.c d.γ d.A.ε H y.entries w)
    (overlap : max t u < min (t+δ) (u+Δ)) :
    t = u ∧ t+δ = u+Δ ∧ δ = Δ ∧ F = H ∧ v = w ∧ x = y ∧ n = r := by
  obtain ⟨s,lo,hi⟩ := exists_between overlap
  exact a.overlap b p q adj adj' ⟨(max_lt_iff.mp lo).1,(lt_min_iff.mp hi).1⟩
    ⟨(max_lt_iff.mp lo).2,(lt_min_iff.mp hi).2⟩

section Mixed

/-- All edits at this clock, if any, are mixed crossings. -/
def NoPhysical (z : d.End) (s : ℝ) : Prop :=
  ∀ e ∈ Ticket.steps z.data, e.time ≠ s

theorem NoPhysical.mixed (h : z.NoPhysical s) {e : Ticket}
    (mem : e ∈ z.data.log) (time : e.time = s) : e.physical = false := by
  cases hp : e.physical with
  | false => rfl
  | true => exact (h e (List.mem_filter.mpr ⟨mem,hp⟩) time).elim

private def PhysicalSites (F : Scene ℕ) (f : Data) : Prop :=
  ∀ i ∈ F.labels, (f i).kind ≠ none → ∀ j ∈ F.labels, (f j).kind ≠ none →
    F.site i 0 = F.site j 0 → i = j

/-- A mixed edit puts just one physical label at the edited site. -/
private theorem mixed_sites {e : Ticket} (valid : e.Valid d.A) (mix : e.physical = false)
    (before : PhysicalSites e.before e.trace) : PhysicalSites (e.after d.A) e.next := by
  obtain ⟨a,_,_,_,packet,_⟩ := valid.extra mix
  have atSite (i : ℕ) (hi : i ∈ (e.after d.A).labels) (kind : (e.next i).kind ≠ none)
      (eq : (e.after d.A).site i 0 = e.site) : i = Mixed.first e.before := by
    by_cases mem : i ∈ e.names
    · rw [Ticket.next,splice,ite_eq_left mem,packet,Mixed.output,Mixed.data] at kind
      exact of_not_not fun ne => kind (by rw [ite_eq_right ne])
    have old := (Finset.mem_union.mp hi).resolve_right (fun h => mem (List.mem_toFinset.mp h))
    obtain ⟨ne₂,rest⟩ := Finset.mem_erase.mp old
    obtain ⟨ne₁,live⟩ := Finset.mem_erase.mp rest
    have same : e.before.site i 0 = e.before.site e.pair.1 0 := by
      simpa only [Ticket.after,result,replace,Scene.site_zero,ite_eq_right mem,Ticket.site] using eq
    exact ((valid.incoming.only i live same).elim ne₁ ne₂).elim
  obtain ⟨_,_,pack⟩ := valid.solver.packet
  have away (i : ℕ) (hi : i ∈ (e.after d.A).labels) (kind : (e.next i).kind ≠ none)
      (ne : (e.after d.A).site i 0 ≠ e.site) :
      i ∈ e.before.labels ∧ (e.trace i).kind ≠ none ∧
      (e.after d.A).site i 0 = e.before.site i 0 := by
    obtain ⟨live,eq⟩ := valid.localStep.away i hi ne
    rw [Ticket.next,splice,ite_eq_right (pack.old live)] at kind
    exact ⟨live,kind,eq⟩
  intro i hi ki j hj kj eq
  by_cases h : (e.after d.A).site i 0 = e.site
  · exact (atSite i hi ki h).trans (atSite j hj kj (eq.symm.trans h)).symm
  obtain ⟨li,si,ei⟩ := away i hi ki h
  obtain ⟨lj,sj,ej⟩ := away j hj kj (eq ▸ h)
  exact before i li si j lj sj (ei.symm.trans (eq.trans ej))

/-- Read a simultaneous group in both directions. Unprocessed pairs are
mixed by backwards induction from the empty queue. With that information,
physical sites are distinct on arrival and after each successive edit. -/
private theorem mixed_prefix {q : Pending} (p : d.A.Chosen d.γ n t x F q)
    (sub : ∀ e ∈ x.log, e ∈ z.data.log) (pos : 0 < s) (mix : z.NoPhysical s)
    (waiting : t = s → ∀ a ∈ q, (x.entries a.1).kind = none) :
    (t = s → PhysicalSites F x.entries) ∧
    ∀ e ∈ x.log, e.time = s → PhysicalSites e.before e.trace := by
  induction p with
  | start =>
    exact ⟨fun eq => (pos.ne eq).elim,fun _ h => (List.not_mem_nil h).elim⟩
  | @fly n t δ x F v prev tune _ _ ih =>
    refine ⟨?_,(ih sub (by simp)).2⟩
    intro clock i hi ki j hj kj eq
    rw [Scene.move_site_zero,Scene.move_site_zero] at eq
    by_contra ne
    rcases tune.adjustment.regular.separated.meeting hi hj ne eq with a|a
    · exact ki (waiting clock _ a)
    exact kj (waiting clock _ a)
  | @replace n t x y F H q a prev hp rule _ ih =>
    obtain ⟨g,new,sol,rfl,rfl⟩ := rule
    let e : Ticket := ⟨t,F,a,x.entries,g,new⟩
    change ∀ b ∈ x.log ++ [e], b ∈ z.data.log at sub
    have mem := sub e (by simp)
    have valid := z.history.history.valid e mem
    have old : ∀ b ∈ x.log, b ∈ z.data.log :=
      fun b hb => sub b (List.mem_append_left _ hb)
    have wait : t = s → ∀ b ∈ q, (x.entries b.1).kind = none := by
      intro clock b hb
      by_cases eq : b = a
      · subst b
        exact (valid.extra (mix.mixed mem clock)).choose_spec.1
      have h := waiting clock b (Finset.mem_erase.mpr ⟨eq,hb⟩)
      obtain ⟨_,_,pack⟩ := sol.packet
      change (splice x.entries g new b.1).kind = none at h
      rwa [splice,ite_eq_right (pack.old (prev.forget.pending.incoming b hb).left)] at h
    obtain ⟨now,past⟩ := ih old wait
    refine ⟨fun clock => mixed_sites valid (mix.mixed mem clock) (now clock),?_⟩
    intro b hb time
    rcases List.mem_append.mp hb with prior|last
    · exact past b prior time
    have eq : b = e := List.mem_singleton.mp last
    subst b
    exact now time

private theorem departure_sites (p : d.A.Chosen d.γ n t x F ∅)
    (sub : x.log <+: z.data.log) (pos : 0 < t) (mix : z.NoPhysical t) :
    PhysicalSites F x.entries :=
  (mixed_prefix p (fun _ h => sub.subset h) pos mix (by simp)).1 rfl

private theorem landing_sites (land : z.Lands x H t) (pos : 0 < t)
    (lt : t < 1) (mix : z.NoPhysical t) : PhysicalSites H x.entries := by
  rcases land with ⟨e,l,split,time,scene,trace⟩ | ⟨_,eq,_⟩
  · rw [← scene,← trace]
    exact (mixed_prefix z.history (fun _ h => h) pos mix (by simp)).2 e (by simp [split]) time
  exact (lt.ne eq).elim

end Mixed

variable {k k' : Family} {σ σ' a b : ℝ} {l l' : List Leg} {f g : Track}

private theorem translate_site (eq : Int.fract a = Int.fract b) (c : ℝ) :
    Int.fract (a+c) = Int.fract (b+c) := by
  rw [Int.fract_eq_fract] at eq ⊢
  rwa [add_sub_add_right_eq_sub]

private theorem leg_site {i : ℕ} (eq : F.site i 0 = Int.fract a) (v : Speed) (s : ℝ) :
    (F.withSpeeds v).site i s = Int.fract (a + v i*s) := by
  rw [Scene.site_zero] at eq
  exact translate_site eq (v i*s)

private theorem length_cons (δ c : ℝ) (l : List Leg) :
    Leg.duration (⟨δ,c⟩::l) = δ + Leg.duration l := by simp [Leg.duration]

private theorem Follows.zero (p : z.Follows k σ t a l) : Leg.displacement l 0 = 0 :=
  (Leg.join (l := []) (r := l) p.positive 0 le_rfl).2.2

private theorem Follows.nil_of_zero (p : z.Follows k σ t a l) (h : Leg.duration l = 0) :
    l = [] := by
  cases p with
  | nil => rfl
  | cons _ _ pos _ _ _ _ tail =>
    rw [length_cons] at h
    exact ((add_pos_of_pos_of_nonneg pos tail.duration).ne' h).elim

private theorem Follows.lt_one (p : z.Follows k σ t a l) (h : 0 < Leg.duration l) :
    t < 1 := by
  cases p with
  | nil => simp [Leg.duration] at h
  | cons _ _ pos land => exact (lt_add_of_pos_right _ pos).trans_le land.suffix.1

/-- Comparing heads only needs their common departure time. -/
private theorem same_head (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (other : z.Lands y ((H.withSpeeds w).move Δ) (t+Δ))
    (p : d.A.Chosen d.γ n t x F ∅) (q : d.A.Chosen d.γ r t y H ∅)
    (adj : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (adj' : SafeAdjustment G d.A.c d.γ d.A.ε H y.entries w)
    (pos : 0 < δ) (pos' : 0 < Δ) :
    δ = Δ ∧ F = H ∧ v = w ∧ x = y := by
  have both := lt_min (lt_add_of_pos_right t pos) (lt_add_of_pos_right t pos')
  obtain ⟨_,_,len,row,speed,data,_⟩ := land.overlap_of_lt other p q adj adj' (max_lt both both)
  exact ⟨len,row,speed,data⟩

/-- Allow a meeting at the left endpoint only when this endpoint is
itself strictly positive and free of physical edits. This lets the induction
continue through a mixed crossing, without identifying tied fan launches. -/
private theorem Follows.compare (p : z.Follows k σ t a l) (q : z.Follows k' σ' t b l')
    (len : Leg.duration l = Leg.duration l')
    (free : ∀ u ∈ Ioo 0 (Leg.duration l), z.NoPhysical (t+u))
    (hs : s ∈ Ico 0 (Leg.duration l)) (start : s = 0 → 0 < t ∧ z.NoPhysical t)
    (meet : Int.fract (a + Leg.displacement l s) = Int.fract (b + Leg.displacement l' s)) :
    (k,σ) = (k',σ') ∧ l = l' ∧ Int.fract a = Int.fract b := by
  induction p generalizing b l' s with
  | nil => simp [Leg.duration] at hs
  | @cons t a l n x F δ v i run tune pos land mi ki si tail ih =>
    cases q with
    | nil =>
      rw [len] at hs
      simp [Leg.duration] at hs
    | @cons _ _ l' r y H Δ w j run' tune' pos' other mj kj sj tail' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := same_head land other run run' tune tune' pos pos'
      rw [length_cons,length_cons,add_right_inj] at len
      rw [length_cons] at free hs
      have pi : (x.entries i).kind ≠ none := by simp [ki]
      have pj : (x.entries j).kind ≠ none := by simp [kj]
      have next : ∀ u ∈ Ioo 0 (Leg.duration l), z.NoPhysical (t+δ+u) := by
        intro u hu
        rw [add_assoc]
        exact free _ ⟨add_pos pos hu.1,add_lt_add_right hu.2 _⟩
      have edge (more : 0 < Leg.duration l) : 0 < t+δ ∧ z.NoPhysical (t+δ) :=
        ⟨add_pos_of_nonneg_of_pos (run.forget.clock zero_le_one).1 pos,
          free _ ⟨pos,lt_add_of_pos_right _ more⟩⟩
      suffices i = j ∧ l = l' by
        obtain ⟨rfl,rfl⟩ := this
        exact ⟨Option.some.inj (ki.symm.trans kj),rfl,si.symm.trans sj⟩
      rcases lt_or_ge s δ with early|late
      · simp only [Leg.displacement,min_eq_left early.le,max_eq_left (sub_nonpos.mpr early.le),
          tail.zero,tail'.zero,add_zero] at meet
        have same : i = j := by
          rcases hs.1.eq_or_lt with zero|inside
          · obtain ⟨ht,mix⟩ := start zero.symm
            rw [← zero,mul_zero,mul_zero,add_zero,add_zero] at meet
            exact departure_sites run land.prefix ht mix i mi pi j mj pj
              (si.trans (meet.trans sj.symm))
          have clear := land.clear run pos s early
          exact tune.adjustment.regular.separated.injective (clear s ⟨inside,le_rfl⟩) mi mj
            ((leg_site si v s).trans (meet.trans (leg_site sj v s).symm))
        subst j
        refine ⟨rfl,?_⟩
        rcases tail.duration.eq_or_lt with zero|more
        · exact (tail.nil_of_zero zero.symm).trans (tail'.nil_of_zero (zero.trans len).symm).symm
        have hit := translate_site (si.symm.trans sj) (v i*δ)
        exact (ih tail' len next ⟨le_rfl,more⟩ (fun _ => edge more)
          (by rw [tail.zero,tail'.zero,add_zero,add_zero]; exact hit)).2.1
      have more : 0 < Leg.duration l := (lt_add_iff_pos_right δ).mp (late.trans_lt hs.2)
      have hs' : s-δ ∈ Ico 0 (Leg.duration l) :=
        ⟨sub_nonneg.mpr late,sub_lt_iff_lt_add'.mpr hs.2⟩
      simp only [Leg.displacement,min_eq_right late,max_eq_right hs'.1,← add_assoc] at meet
      obtain ⟨_,rest,hit⟩ := ih tail' len next hs' (fun _ => edge more) meet
      obtain ⟨ht,mix⟩ := edge more
      refine ⟨landing_sites land ht (tail.lt_one more) mix i mi pi j mj pj ?_,rest⟩
      rw [Scene.move_site_zero,Scene.move_site_zero,leg_site si,leg_site sj]
      exact hit

/-- A single interior meeting in a span without physical edits determines
even the ordered list of leg durations and speeds. -/
theorem Follows.eq_of_meet (p : z.Follows k σ t a l) (q : z.Follows k' σ' t b l')
    (len : Leg.duration l = Leg.duration l')
    (free : ∀ u ∈ Ioo 0 (Leg.duration l), z.NoPhysical (t+u))
    (hs : s ∈ Ioo 0 (Leg.duration l))
    (meet : Int.fract (a + Leg.displacement l s) = Int.fract (b + Leg.displacement l' s)) :
    (k,σ) = (k',σ') ∧ l = l' ∧ Int.fract a = Int.fract b :=
  p.compare q len free ⟨hs.1.le,hs.2⟩ (fun eq => (hs.1.ne' eq).elim) meet

/-- Between physical tickets one meeting identifies the signed family
and the entire trajectory modulo one, including both limiting positions.
Mixed crossings are allowed both at the meeting and elsewhere. -/
theorem Piecewise.eq_of_meet (p : z.Piecewise k t T f) (q : z.Piecewise k' t T g)
    (free : ∀ u ∈ Ioo 0 T, z.NoPhysical (t+u)) (hs : s ∈ Ioo 0 T)
    (meet : Int.fract (f.x s) = Int.fract (g.x s)) :
    k = k' ∧ f.σ = g.σ ∧ ∀ u ∈ Icc 0 T, Int.fract (f.x u) = Int.fract (g.x u) := by
  obtain ⟨l,p,rfl,ef⟩ := p
  obtain ⟨l',q,len,eg⟩ := q
  rw [ef s (Ioo_subset_Icc_self hs),eg s (Ioo_subset_Icc_self hs)] at meet
  obtain ⟨pair,rfl,start⟩ := p.eq_of_meet q len.symm free hs meet
  obtain ⟨fam,sign⟩ := Prod.mk.inj pair
  refine ⟨fam,sign,fun u hu => ?_⟩
  rw [ef u hu,eg u hu]
  exact translate_site start _

theorem Piecewise.snapshot_eq_of_meet (p : z.Piecewise k t T f) (q : z.Piecewise k' t T g)
    (free : ∀ u ∈ Ioo 0 T, z.NoPhysical (t+u)) (hs : s ∈ Ioo 0 T)
    (meet : Int.fract (f.x s) = Int.fract (g.x s)) :
    ∀ u ∈ Icc 0 T, (snapshot u f).rep = (snapshot u g).rep := by
  obtain ⟨_,sign,eq⟩ := p.eq_of_meet q free hs meet
  intro u hu
  simp only [snapshot,Front.rep,eq u hu,sign]

namespace Tracks
variable (h : z.Tracks) {i : ℕ}

/-- Physical time gaps include the final stage after the last ticket. -/
theorem noPhysical (hi : i ≤ z.data.size) (u : ℝ)
    (hu : u ∈ Ioo 0 (PassageCap.span h.diagram z.data.size i)) :
    z.NoPhysical (h.diagram.time i+u) := by
  intro e mem time
  obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp mem
  have step : h.diagram.time (r+1) = (z.data.atStep r hr).time := z.reel.tape.time hr
  have eq : h.diagram.time (r+1) = h.diagram.time i+u := step.trans time
  rcases lt_or_ge r i with earlier|later
  · exact (lt_add_of_pos_right _ hu.1).not_ge (eq.symm.trans_le (h.layout.time_le earlier hi))
  have lt : i < z.data.size := later.trans_lt hr
  have upper := hu.2
  rw [PassageCap.span,ite_eq_right lt.ne,Diagram.dt] at upper
  exact (lt_sub_iff_add_lt'.mp upper).not_ge
    ((h.layout.time_le (Nat.succ_le_succ later) hr).trans_eq eq)

/-- The diagram supplies the common clock and the exclusion of physical edits. -/
theorem eq_of_meet (hi : i ≤ z.data.size) (hf : f ∈ h.diagram.paths i k)
    (hg : g ∈ h.diagram.paths i k')
    (hs : s ∈ Ioo 0 (PassageCap.span h.diagram z.data.size i))
    (meet : Int.fract (f.x s) = Int.fract (g.x s)) :
    k = k' ∧ f.σ = g.σ ∧ ∀ u ∈ Icc 0 (PassageCap.span h.diagram z.data.size i),
      Int.fract (f.x u) = Int.fract (g.x u) :=
  (h.follow i hi k f hf).eq_of_meet (h.follow i hi k' g hg) (h.noPhysical hi) hs meet

end Tracks

section Selection
variable {A B : Leg} {p q : List Leg}

/-- Read an arbitrary leg by splitting off its predecessors. Its full
departure data are those of the unique timeline flight through the clock. -/
theorem Follows.flightAt (h : z.Follows k σ t a (p ++ A :: l))
    (obs : s ∈ Ioo (t + Leg.duration p) (t + Leg.duration p + A.length)) :
    ∃ c : z.FlightAt s, c.u = t + Leg.duration p ∧ c.Δ = A.length ∧
      ∃ i ∈ c.F.labels, (c.x.entries i).kind = some (k,σ) ∧ c.v i = A.speed := by
  induction p generalizing t a with
  | nil =>
    simp only [Leg.duration,List.map_nil,List.sum_nil,add_zero] at obs ⊢
    cases h with
    | @cons _ _ _ _ _ _ _ _ i run tune _ land mi ki =>
      exact ⟨land.flightAt run tune obs,rfl,rfl,i,mi,ki,rfl⟩
  | cons head p ih =>
    cases h with
    | @cons _ _ _ _ _ _ δ v i _ _ _ _ _ _ _ tail =>
      rw [length_cons,← add_assoc] at obs ⊢
      exact ih tail obs

/-- A common flight witnesses all the data of two overlapping occurrences,
even if the lists begin at different clocks or have different families. -/
theorem Follows.overlap (h : z.Follows k σ t a (p ++ A :: l))
    (h' : z.Follows k' σ' u b (q ++ B :: l'))
    (both : max (t + Leg.duration p) (u + Leg.duration q) <
      min (t + Leg.duration p + A.length) (u + Leg.duration q + B.length)) :
    t + Leg.duration p = u + Leg.duration q ∧
    t + Leg.duration p + A.length = u + Leg.duration q + B.length ∧
    ∃ s, ∃ c : z.FlightAt s, c.u = t + Leg.duration p ∧ c.Δ = A.length ∧
      (∃ i ∈ c.F.labels, (c.x.entries i).kind = some (k,σ) ∧ c.v i = A.speed) ∧
      (∃ j ∈ c.F.labels, (c.x.entries j).kind = some (k',σ') ∧ c.v j = B.speed) := by
  obtain ⟨s,lo,hi⟩ := exists_between both
  obtain ⟨c,start,len,left⟩ := h.flightAt ⟨(max_lt_iff.mp lo).1,(lt_min_iff.mp hi).1⟩
  obtain ⟨c',start',len',right⟩ := h'.flightAt ⟨(max_lt_iff.mp lo).2,(lt_min_iff.mp hi).2⟩
  obtain rfl := c.unique c'
  have eq := start.symm.trans start'
  exact ⟨eq,congrArg₂ (· + ·) eq (len.symm.trans len'),s,c,start,len,left,right⟩

end Selection

/-- A path observed strictly inside a timeline flight has an actual label
on that flight, even if it has changed names on earlier legs. -/
theorem Follows.label_at (p : z.Follows k σ t a l) (hs : s ∈ Ioo 0 (Leg.duration l))
    (c : z.FlightAt u) (clock : u = t+s) :
    ∃ i ∈ c.F.labels, (c.x.entries i).kind = some (k,σ) ∧
      (c.F.withSpeeds c.v).site i (u-c.u) = Int.fract (a + Leg.displacement l s) := by
  induction p generalizing s with
  | nil => simp [Leg.duration] at hs
  | @cons t a l n x F δ v i run tune pos land mi ki si tail ih =>
    rw [length_cons] at hs
    rcases lt_trichotomy s δ with early|eq|late
    · have obs : u ∈ Ioo t (t+δ) := clock.symm ▸
        (show t+s ∈ Ioo t (t+δ) from ⟨lt_add_of_pos_right t hs.1,add_lt_add_right early t⟩)
      rw [c.unique (land.flightAt run tune obs)]
      refine ⟨i,mi,ki,?_⟩
      change (F.withSpeeds v).site i (u-t) = _
      rw [clock,add_sub_cancel_left,leg_site si]
      simp only [Leg.displacement,min_eq_left early.le,max_eq_left (sub_nonpos.mpr early.le),
        tail.zero,add_zero]
    · subst s
      rcases land with ⟨e,l,split,time,_⟩|⟨_,time,_⟩
      · exact (c.ordinary.2 (z.mem_ticketTimes.mpr
          ⟨e,by simp [split],time.trans clock.symm⟩)).elim
      exact (c.ordinary.1.2.ne (clock.trans time)).elim
    have rem : s-δ ∈ Ioo 0 (Leg.duration l) := ⟨sub_pos.mpr late,sub_lt_iff_lt_add'.mpr hs.2⟩
    simp only [Leg.displacement,min_eq_right late.le,max_eq_right rem.1.le,← add_assoc]
    exact ih rem (by rw [add_assoc,add_sub_cancel,clock])

/-- At any ordinary observation the family, strength and position are read
from one uniquely determined occurrence of the moving scene. -/
theorem Piecewise.label_at (p : z.Piecewise k t T f) (hs : s ∈ Ioo 0 T)
    (c : z.FlightAt (t+s)) :
    ∃! i, i ∈ c.F.labels ∧ (c.x.entries i).kind = some (k,f.σ) ∧
      (c.F.withSpeeds c.v).site i (t+s-c.u) = Int.fract (f.x s) := by
  obtain ⟨l,p,rfl,eq⟩ := p
  rw [eq s (Ioo_subset_Icc_self hs)]
  obtain ⟨i,mi,ki,si⟩ := p.label_at hs c rfl
  refine ⟨i,⟨mi,ki,si⟩,?_⟩
  rintro j ⟨mj,_,sj⟩
  exact c.tune.adjustment.regular.separated.injective
    (c.clear _ c.lt _ ⟨c.pos,le_rfl⟩) mj mi (sj.trans si.symm)

end Driver.End
end Cycle
end PeriodicEuler
end
end
