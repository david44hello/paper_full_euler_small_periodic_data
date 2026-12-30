-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSupply

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open AssignedStrips (Point)
open FreeFlight PassageWindow
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b t x : ℝ}

/-- Keep the name until uniqueness has been established on each side. -/
private def SignedAt (F : Scene ℕ) (v : Data) (w : Bool) (x : ℝ) (n : ℕ) (σ : ℝ) : Prop :=
  n ∈ F.labels ∧ F.site n 0 = x ∧ (v n).kind = some (family w,σ)

private theorem signedAt_eq {F H : Scene ℕ} {v v' : Data} (w : Bool)
    (same : ∀ n e, (n ∈ F.labels ∧ F.site n 0 = x ∧ v n = e) ↔
      (n ∈ H.labels ∧ H.site n 0 = x ∧ v' n = e)) :
    SignedAt F v w x = SignedAt H v' w x := by
  funext n σ
  apply propext
  constructor
  · rintro ⟨live,site,kind⟩
    obtain ⟨live',site',eq⟩ := (same n (v n)).mp ⟨live,site,rfl⟩
    exact ⟨live',site',by rw [eq,kind]⟩
  rintro ⟨live,site,kind⟩
  obtain ⟨live',site',eq⟩ := (same n (v' n)).mpr ⟨live,site,rfl⟩
  exact ⟨live',site',by rw [eq,kind]⟩

private def Paired (P Q : ℕ → ℝ → Prop) : Prop :=
  (∀ ⦃i j σ τ⦄, P i σ → P j τ → i = j) ∧
  (∀ ⦃i j σ τ⦄, Q i σ → Q j τ → i = j) ∧
  ∀ σ, (∃ i, P i σ) ↔ ∃ j, Q j σ

/-- A mixed edit transmits the second input to the first fresh name. -/
private theorem mixed_paired {A : Clock m} {e : Ticket} (valid : e.Valid A)
    (mix : e.physical = false) (w : Bool) :
    Paired (SignedAt e.before e.trace w e.site) (SignedAt (e.after A) e.next w e.site) := by
  obtain ⟨y,jump,wave,names,packet,_⟩ := valid.extra mix
  obtain ⟨_,_,pack⟩ := valid.solver.packet
  have post := (site_packets pack valid.incoming e.before.labels.nodup_toList
    (e.after A).labels.nodup_toList (by simp) (by simp [Ticket.after])).2
  have atSite (i : ℕ) : i ∈ (e.after A).labels ∧ (e.after A).site i 0 = e.site ↔
      i ∈ e.names := by
    simpa only [List.mem_filter,Finset.mem_toList,decide_eq_true_eq,Ticket.after,Ticket.site]
      using (post.mem_iff (a := i))
  have before (i : ℕ) (σ : ℝ) :
      SignedAt e.before e.trace w e.site i σ ↔ i = e.pair.2 ∧ y = (family w,σ) := by
    constructor
    · rintro ⟨live,site,kind⟩
      rcases valid.incoming.only i live site with rfl | rfl
      · rw [jump] at kind
        contradiction
      exact ⟨rfl,Option.some.inj (wave.symm.trans kind)⟩
    rintro ⟨rfl,eq⟩
    exact ⟨valid.incoming.right,valid.incoming.same,by rw [wave,eq]⟩
  have after (i : ℕ) (σ : ℝ) :
      SignedAt (e.after A) e.next w e.site i σ ↔
        i = Mixed.first e.before ∧ y = (family w,σ) := by
    rw [SignedAt,← and_assoc,atSite,Ticket.next,splice,names,packet]
    by_cases hi : i = Mixed.first e.before
    · simp [hi,Mixed.names,Mixed.output]
    by_cases mem : i ∈ Mixed.names e.before <;> simp [mem,Mixed.output,Mixed.data,hi]
  simp only [Paired,before,after]
  exact ⟨fun _ _ _ _ h h' => h.1.trans h'.1.symm,fun _ _ _ _ h h' => h.1.trans h'.1.symm,
    by simp⟩

/-- At an untouched site all entries survive. In particular the uniqueness
of the outgoing sound label also applies to the incoming labels. -/
private theorem flight_paired (f : z.FlightAt a) (g : z.FlightAt b) (w : Bool)
    (ticket : t ∈ z.ticketTimes) (hf : t ∈ Ioc f.u (f.u + f.Δ))
    (hg : t ∈ Ico g.u (g.u + g.Δ))
    (free : ∀ e ∈ z.data.log, e.time = t → e.site = x → e.physical = false) :
    Paired (SignedAt ((f.F.withSpeeds f.v).move f.Δ) f.x.entries w x)
      (SignedAt g.F g.x.entries w x) := by
  by_cases here : ∃ e ∈ z.data.log, e.time = t ∧ e.site = x
  · obtain ⟨e,he,rfl,rfl⟩ := here
    rw [signedAt_eq w (f.slab_before he hf),signedAt_eq w (g.slab_after he hg)]
    exact mixed_paired (z.history.history.valid _ he) (free e he rfl rfl) w
  have away (e : Ticket) (he : e ∈ z.data.log) (time : e.time = t) : e.site ≠ x :=
    fun eq => here ⟨e,he,time,eq⟩
  have same := signedAt_eq w (f.slab_away g ticket hf hg away)
  have hk : family w = .fast ∨ family w = .slow := by cases w <;> simp [family]
  have unique : ∀ ⦃i j σ τ⦄, SignedAt g.F g.x.entries w x i σ →
      SignedAt g.F g.x.entries w x j τ → i = j := by
    intro i j σ τ hi hj
    have arr := hi
    rw [← same] at arr
    exact f.one_at g ticket hf hg hk (x := x) (i := i) ⟨arr.1,arr.2.1,σ,arr.2.2⟩
      i j ⟨hi.1,hi.2.1,σ,hi.2.2⟩ ⟨hj.1,hj.2.1,τ,hj.2.2⟩
  rw [same]
  exact ⟨unique,unique,fun _ => Iff.rfl⟩

variable (q : z.Division a b) (w : Bool) (X : Point)

/-- The reverse index of an interior level gives two adjacent cells.
Their common endpoint is strictly inside the division. -/
theorem ticket_of_level (pos : 0 < X.level) (lt : X.level < (q.charts w).length) :
    ∃ t ∈ Ioo a b, t ∈ z.ticketTimes ∧ q.level t = X.level := by
  rw [length_charts] at lt
  let i := (⟨X.level,lt⟩ : Fin q.grid.size).rev
  have rev : i.rev.val = X.level := by simp only [i,Fin.rev_rev]
  have next : i.val+1 < q.grid.size := by rw [Fin.val_rev] at rev; omega
  let k : Fin q.grid.size := ⟨i.val+1,next⟩
  refine ⟨q.grid.cut (i.val+1),⟨?_,?_⟩,q.hit _ next (Nat.succ_ne_zero _),
    (q.level_eq (i := i) rfl).trans rev⟩
  · exact (q.grid.first.ge.trans (q.grid.mono (Nat.zero_le i.val))).trans_lt (q.cell i).time
  exact (q.cell k).time.trans_le ((q.grid.mono k.isLt).trans q.grid.last.le)

private theorem segment_read (s : AssignedStrips.Segment (q.charts w)) {i : Fin q.grid.size}
    (idx : q.cellIndex w s = i) :
    q.label w s ∈ (q.cell i).f.F.labels ∧
      ((q.cell i).f.x.entries (q.label w s)).kind = some (family w,q.strength w s) := by
  subst i
  exact ⟨(q.label_spec w s).1,q.label_kind w s⟩

private theorem strength_read (i : Fin q.grid.size) {n : ℕ} {σ : ℝ}
    (live : n ∈ (q.cell i).f.F.labels)
    (kind : ((q.cell i).f.x.entries n).kind = some (family w,σ)) :
    (q.cell i).f.F.σ n = σ := by
  have run := (q.cell i).f.depart.forget
  rw [(Clock.tight run (d.script.safe d.scale run)).strength n live,Entry.strength,kind]

private theorem top_read (i : Fin q.grid.size) (level : i.rev.val = X.level)
    (finish : (q.cell i).f.u + (q.cell i).f.Δ = q.grid.cut (i.val+1)) :
    (fun n σ => ∃ s : AssignedStrips.Segment (q.charts w),
        s.top = X ∧ q.label w s = n ∧ q.strength w s = σ) =
      SignedAt (((q.cell i).f.F.withSpeeds (q.cell i).f.v).move (q.cell i).f.Δ)
        (q.cell i).f.x.entries w (Cell.site w X.x) := by
  funext n σ
  apply propext
  constructor
  · rintro ⟨s,top,rfl,rfl⟩
    have idx := (q.cellIndex_eq_iff w s i).mpr ((congrArg Point.level top).trans level.symm)
    obtain ⟨live,kind⟩ := q.segment_read w s idx
    refine ⟨live,?_,kind⟩
    have pos := q.segment_top w s idx rfl
    rw [top,sub_eq_iff_eq_add'.mpr finish.symm] at pos
    rw [Scene.move_site_zero,pos,Cell.site_site,Int.fract_eq_self.mpr (Scene.site_mem _ _ _)]
  rintro ⟨live,site,kind⟩
  obtain ⟨s,idx,lab,str,top⟩ := q.exists_segment_at w i finish
    (n := n) (x := Cell.site w X.x) ⟨live,site,σ,kind⟩
  rw [Cell.site_site,Int.fract_eq_self.mpr X.unit] at top
  exact ⟨s,Point.ext (idx.trans level) top,lab,str.trans (q.strength_read w i live kind)⟩

private theorem foot_read (k : Fin q.grid.size) (level : k.rev.val+1 = X.level)
    (start : (q.cell k).f.u = q.grid.cut k) :
    (fun n σ => ∃ s : AssignedStrips.Segment (q.charts w),
        s.foot = X ∧ q.label w s = n ∧ q.strength w s = σ) =
      SignedAt (q.cell k).f.F (q.cell k).f.x.entries w (Cell.site w X.x) := by
  funext n σ
  apply propext
  constructor
  · rintro ⟨s,foot,rfl,rfl⟩
    have idx := (q.cellIndex_eq_iff w s k).mpr
      (Nat.succ.inj ((congrArg Point.level foot).trans level.symm))
    obtain ⟨live,kind⟩ := q.segment_read w s idx
    refine ⟨live,?_,kind⟩
    rw [← foot,q.departing_site w s idx start,Cell.site_site,
      Int.fract_eq_self.mpr (Scene.site_mem _ _ _)]
  rintro ⟨live,site,kind⟩
  obtain ⟨s,idx,lab,str,_⟩ := q.exists_segment w k (n := n) live ⟨σ,kind⟩
  have foot := q.departing_site w s ((q.cellIndex_eq_iff w s k).mpr idx) start
  rw [lab,site,Cell.site_site,Int.fract_eq_self.mpr X.unit] at foot
  exact ⟨s,Point.ext ((congrArg Nat.succ idx).trans level) foot,lab,
    str.trans (q.strength_read w k live kind)⟩

private theorem single_filter {D : AssignedStrips.Run} (P : AssignedStrips.Segment D → Prop)
    (s : AssignedStrips.Segment D) (hs : P s) (unique : ∀ f, P f → f = s) :
    (StripMoves.segments D).filter P = {s} := by
  let _ := Fintype.ofFinite (AssignedStrips.Segment D)
  suffices Finset.univ.filter P = {s} from congrArg Finset.val this
  ext f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨unique f,fun eq => eq.symm ▸ hs⟩

private theorem paired_filters
    (pair : Paired
      (fun n σ => ∃ s : AssignedStrips.Segment (q.charts w),
        s.top = X ∧ q.label w s = n ∧ q.strength w s = σ)
      (fun n σ => ∃ s : AssignedStrips.Segment (q.charts w),
        s.foot = X ∧ q.label w s = n ∧ q.strength w s = σ)) :
    let I := (StripMoves.segments (q.charts w)).filter fun f => f.top = X
    let O := (StripMoves.segments (q.charts w)).filter fun f => f.foot = X
    (I = 0 ∧ O = 0) ∨ ∃ f g, I = {f} ∧ O = {g} ∧ q.strength w f = q.strength w g := by
  obtain ⟨left,right,same⟩ := pair
  by_cases hit : ∃ f : AssignedStrips.Segment (q.charts w), f.top = X
  · obtain ⟨f,hf⟩ := hit
    obtain ⟨_,g,hg,_,eq⟩ := (same (q.strength w f)).mp ⟨_,f,hf,rfl,rfl⟩
    refine Or.inr ⟨f,g,single_filter _ _ hf ?_,single_filter _ _ hg ?_,eq.symm⟩
    · intro s hs
      exact q.segment_ext w s (congrArg Point.level (hs.trans hf.symm))
        (left ⟨s,hs,rfl,rfl⟩ ⟨f,hf,rfl,rfl⟩)
    intro s hs
    exact q.segment_ext w s (Nat.succ.inj (congrArg Point.level (hs.trans hg.symm)))
      (right ⟨s,hs,rfl,rfl⟩ ⟨g,hg,rfl,rfl⟩)
  refine Or.inl ⟨Multiset.eq_zero_of_forall_notMem fun f hf =>
    hit ⟨f,(Multiset.mem_filter.mp hf).2⟩,Multiset.eq_zero_of_forall_notMem ?_⟩
  intro g hg
  obtain ⟨_,f,hf,_⟩ := (same (q.strength w g)).mpr ⟨_,g,(Multiset.mem_filter.mp hg).2,rfl,rfl⟩
  exact hit ⟨f,hf⟩

/-- Only physical edits strictly between the two cuts need to be excluded.
At every other interior point the two incidence multisets are empty or
singletons with the same signed strength, even across a mixed edit. -/
theorem bystander_of_interior (pos : 0 < X.level) (lt : X.level < (q.charts w).length)
    (away : ∀ e ∈ z.data.log, e.physical → e.time ∈ Ioo a b → q.point w e ≠ X) :
    let I := (StripMoves.segments (q.charts w)).filter fun f => f.top = X
    let O := (StripMoves.segments (q.charts w)).filter fun f => f.foot = X
    (I = 0 ∧ O = 0) ∨ ∃ f g, I = {f} ∧ O = {g} ∧ q.strength w f = q.strength w g := by
  obtain ⟨t,ht,ticket,level⟩ := q.ticket_of_level w X pos lt
  obtain ⟨i,k,next,cut,hf,hg⟩ := q.seek_ticket ht ticket
  obtain ⟨finish,start,_⟩ := (q.cell i).f.slab_landing (q.cell k).f ticket hf hg
  have left : i.rev.val = X.level := (q.level_eq cut).symm.trans level
  have right : k.rev.val+1 = X.level := by
    rw [← left,Fin.val_rev,Fin.val_rev]
    omega
  apply q.paired_filters w X
  rw [q.top_read w X i left (finish.trans cut.symm),
    q.foot_read w X k right (start.trans ((congrArg q.grid.cut next).trans cut).symm)]
  apply flight_paired _ _ w ticket hf hg
  intro e he time site
  cases hp : e.physical with
  | false => rfl
  | true =>
    apply False.elim
    apply away e he hp (time.symm ▸ ht)
    apply Point.ext
    · exact (congrArg q.level time).trans level
    change Cell.site w e.site = X.x
    rw [site,Cell.site_site,Int.fract_eq_self.mpr X.unit]

/-- A point off the physical log has either no segments or one unchanged wave. -/
theorem bystander (pos : 0 < X.level) (lt : X.level < (q.charts w).length)
    (away : ∀ e ∈ z.data.log, e.physical → q.point w e ≠ X) :
    let I := (StripMoves.segments (q.charts w)).filter fun f => f.top = X
    let O := (StripMoves.segments (q.charts w)).filter fun f => f.foot = X
    (I = 0 ∧ O = 0) ∨ ∃ f g, I = {f} ∧ O = {g} ∧ q.strength w f = q.strength w g :=
  q.bystander_of_interior w X pos lt fun e he hp _ => away e he hp

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
