-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSupply
public import PeriodicEuler.CycleCut
public import PeriodicEuler.StripMoves

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PassageWindow
open AssignedStrips (Point)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m} {e : Ticket}

/-- The incoming and outgoing names are precisely the live labels at the
ticket site. This includes residual entries before selecting a family. -/
theorem Ticket.Valid.site_labels (h : e.Valid A) :
    (e.heads.Nodup ∧ ∀ i, i ∈ e.heads ↔ i ∈ e.before.labels ∧ e.before.site i 0 = e.site) ∧
    (e.names.Nodup ∧ ∀ i, i ∈ e.names ↔
      i ∈ (e.after A).labels ∧ (e.after A).site i 0 = e.site) := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  obtain ⟨before,after⟩ := site_packets pack h.incoming e.before.labels.nodup_toList
    (e.after A).labels.nodup_toList (Finset.toList_toFinset _) (Finset.toList_toFinset _)
  refine ⟨⟨before.nodup_iff.mp (e.before.labels.nodup_toList.filter _), ?_⟩,
    ⟨pack.unique, ?_⟩⟩
  · intro i
    rw [Ticket.heads, ← before.mem_iff, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
    rfl
  intro i
  rw [← after.mem_iff, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
  rfl

/-- Forgetting the selected labels preserves every occurrence, even for
different labels with the same signed strength. -/
theorem Physical.family_of_labels (g : Data) (l : List ℕ) (k : PrefixLink.CrossingGeometry.Family) :
    ((l : Multiset ℕ).filter fun i => ∃ σ, (g i).kind = some (k, σ)).map
      (fun i => (g i).strength) = (Physical.family g l k : Multiset ℝ) := by
  rw [Multiset.filter_coe, Multiset.map_coe, Physical.family, Physical.waves]
  apply congrArg Multiset.ofList
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases kind : (g i).kind with
    | none => simp [kind, ih]
    | some y =>
      obtain ⟨f,σ⟩ := y
      by_cases same : f = k <;> simpa [kind, same, Entry.strength] using ih

namespace Driver.End

theorem Cell.site_injOn (w : Bool) : InjOn (site w) (Ico (0 : ℝ) 1) := by
  intro x hx y hy eq
  have back := congrArg (site w) eq
  rwa [site_site, site_site, Int.fract_eq_self.mpr hx, Int.fract_eq_self.mpr hy] at back

namespace Division
variable {u : Profile} {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b : ℝ} (q : z.Division a b) (w : Bool)

/-- Recover the actual incoming label and its signed strength from any
segment ending at the ticket, even in a group of simultaneous edits. -/
theorem top_label (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b)
    (s : AssignedStrips.Segment (q.charts w)) (hs : s.top = q.point w e) :
    q.label w s ∈ e.heads ∧
      (e.trace (q.label w s)).kind = some (family w, q.strength w s) := by
  have tick := z.mem_ticketTimes.mpr ⟨e,hm,rfl⟩
  obtain ⟨l,_,_,cut,hf,_⟩ := q.seek_ticket he tick
  have idx := (q.cellIndex_eq_iff w s l).mpr
    ((show s.i.val = q.level e.time from congrArg Point.level hs).trans (q.level_eq cut))
  let c := q.cell l
  have finish := (c.f.landing_ticket tick hf).1.trans cut.symm
  have elapsed : q.grid.cut (l.val+1) - c.f.u = c.f.Δ := sub_eq_iff_eq_add'.mpr finish.symm
  have pos := (q.segment_top w s idx rfl).symm.trans
    (show s.top.x = Cell.site w e.site from congrArg Point.x hs)
  rw [elapsed] at pos
  have site : ((c.f.F.withSpeeds c.f.v).move c.f.Δ).site (q.label w s) 0 = e.site := by
    rw [Scene.move_site_zero]
    exact Cell.site_injOn w (Scene.site_mem _ _ _) (e.before.site_mem _ _) pos
  have live := (q.label_spec w s).1
  have kind := q.label_kind w s
  rw [idx] at live kind
  obtain ⟨mem,atSite,entry⟩ :=
    (c.f.slab_before hm hf _ _).mp ⟨live,site,rfl⟩
  exact ⟨((z.history.history.valid e hm).site_labels.1.2 _).mpr ⟨mem,atSite⟩,
    (congrArg Entry.kind entry).trans kind⟩

/-- Recover the new packet label and signed strength at a segment's foot. -/
theorem foot_label (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b)
    (s : AssignedStrips.Segment (q.charts w)) (hs : s.foot = q.point w e) :
    q.label w s ∈ e.names ∧
      (e.packet (q.label w s)).kind = some (family w, q.strength w s) := by
  have tick := z.mem_ticketTimes.mpr ⟨e,hm,rfl⟩
  obtain ⟨l,r,next,cut,hf,hg⟩ := q.seek_ticket he tick
  have level : s.i.val + 1 = q.level e.time := congrArg Point.level hs
  have idx : q.cellIndex w s = r := by
    rw [q.cellIndex_eq_iff, Fin.val_rev]
    rw [q.level_eq cut, Fin.val_rev] at level
    omega
  let c := q.cell r
  have start : c.f.u = q.grid.cut r :=
    ((q.cell l).f.slab_landing c.f tick hf hg).2.1.trans ((congrArg q.grid.cut next).trans cut).symm
  have pos := (q.departing_site w s idx start).symm.trans
    (show s.foot.x = Cell.site w e.site from congrArg Point.x hs)
  have site : c.f.F.site (q.label w s) 0 = e.site :=
    Cell.site_injOn w (c.f.F.site_mem _ _) (e.before.site_mem _ _) pos
  have live := (q.label_spec w s).1
  have kind := q.label_kind w s
  rw [idx] at live kind
  obtain ⟨mem,atSite,entry⟩ :=
    (c.f.slab_after hm hg _ _).mp ⟨live,site,rfl⟩
  have name := ((z.history.history.valid e hm).site_labels.2.2 _).mpr ⟨mem,atSite⟩
  rw [Ticket.next, splice, ite_eq_left name] at entry
  exact ⟨name,(congrArg Entry.kind entry).trans kind⟩

private theorem endpoint_labels (P : AssignedStrips.Segment (q.charts w) → Prop)
    [DecidablePred P] (g : Data) (l : List ℕ) (nd : l.Nodup)
    (level : ∀ s t, P s → P t → s.i.val = t.i.val)
    (read : ∀ s, P s → q.label w s ∈ l ∧
      (g (q.label w s)).kind = some (family w, q.strength w s))
    (supply : ∀ i ∈ l, ∀ σ, (g i).kind = some (family w, σ) →
      ∃ s, q.strength w s = σ ∧ P s ∧ q.label w s = i) :
    ((StripMoves.segments (q.charts w)).filter P).map (q.label w) =
      (l : Multiset ℕ).filter fun i => ∃ σ, (g i).kind = some (family w, σ) := by
  have once : (StripMoves.segments (q.charts w)).Nodup := by
    let _ := Fintype.ofFinite (AssignedStrips.Segment (q.charts w))
    exact Finset.univ.nodup
  have unique : (((StripMoves.segments (q.charts w)).filter P).map (q.label w)).Nodup := by
    refine Multiset.Nodup.map_on ?_ (once.filter P)
    intro s hs t ht same
    exact q.segment_ext w s (level s t (Multiset.mem_filter.mp hs).2
      (Multiset.mem_filter.mp ht).2) same
  apply (unique.ext ((Multiset.coe_nodup.mpr nd).filter _)).mpr
  intro i
  rw [Multiset.mem_map, Multiset.mem_filter, Multiset.mem_coe]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨mem,kind⟩ := read s (Multiset.mem_filter.mp hs).2
    exact ⟨mem,_,kind⟩
  rintro ⟨hi,σ,kind⟩
  obtain ⟨s,_,hs,lab⟩ := supply i hi σ kind
  exact ⟨s,Multiset.mem_filter.mpr ⟨StripMoves.mem_segments s,hs⟩,lab⟩

/-- The top endpoints enumerate the incoming labels of this family once each. -/
theorem top_labels (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b) :
    ((StripMoves.segments (q.charts w)).filter fun s => s.top = q.point w e).map
      (q.label w) = (e.heads : Multiset ℕ).filter fun i =>
        ∃ σ, (e.trace i).kind = some (family w, σ) := by
  obtain ⟨nd,site⟩ := (z.history.history.valid e hm).site_labels.1
  refine q.endpoint_labels w _ _ _ nd ?_ (q.top_label w hm he) ?_
  · intro s t hs ht
    exact congrArg Point.level (hs.trans ht.symm)
  intro i hi
  obtain ⟨live,pos⟩ := (site i).mp hi
  exact q.supply_label w hm he i live pos

/-- The foot endpoints enumerate the new labels of this family once each. -/
theorem foot_labels (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b) :
    ((StripMoves.segments (q.charts w)).filter fun s => s.foot = q.point w e).map
      (q.label w) = (e.names : Multiset ℕ).filter fun i =>
        ∃ σ, (e.packet i).kind = some (family w, σ) := by
  obtain ⟨nd,site⟩ := (z.history.history.valid e hm).site_labels.2
  refine q.endpoint_labels w _ _ _ nd ?_ (q.foot_label w hm he) ?_
  · intro s t hs ht
    exact Nat.succ.inj (congrArg Point.level (hs.trans ht.symm))
  intro i hi σ kind
  obtain ⟨live,pos⟩ := (site i).mp hi
  apply q.supply_out w hm he i live pos σ
  rwa [Ticket.next, splice, ite_eq_left hi]

private theorem endpoint_roster (P : AssignedStrips.Segment (q.charts w) → Prop)
    [DecidablePred P] (g : Data) (l : List ℕ)
    (read : ∀ s, P s → q.label w s ∈ l ∧
      (g (q.label w s)).kind = some (family w, q.strength w s))
    (labels : ((StripMoves.segments (q.charts w)).filter P).map (q.label w) =
      (l : Multiset ℕ).filter fun i => ∃ σ, (g i).kind = some (family w, σ)) :
    ((StripMoves.segments (q.charts w)).filter P).map (q.strength w) =
      (Physical.family g l (family w) : Multiset ℝ) := by
  rw [← Physical.family_of_labels, ← labels, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro s hs
  simp only [Function.comp_apply, Entry.strength, (read s (Multiset.mem_filter.mp hs).2).2]

/-- The incoming multiset at any interior ticket, including mixed crossings. -/
theorem top_roster (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b) :
    ((StripMoves.segments (q.charts w)).filter fun s => s.top = q.point w e).map
      (q.strength w) = (Physical.family e.trace e.heads (family w) : Multiset ℝ) :=
  q.endpoint_roster w _ _ _ (q.top_label w hm he) (q.top_labels w hm he)

/-- The outgoing multiset uses the actual packet names, including all fan pieces. -/
theorem foot_roster (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b) :
    ((StripMoves.segments (q.charts w)).filter fun s => s.foot = q.point w e).map
      (q.strength w) = (Physical.family e.packet e.names (family w) : Multiset ℝ) :=
  q.endpoint_roster w _ _ _ (q.foot_label w hm he) (q.foot_labels w hm he)

/-- At a mixed crossing the residual is invisible and the sound is transmitted
with its signed strength unchanged. -/
theorem mixed_roster (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b) (mixed : e.physical = false) :
    ((StripMoves.segments (q.charts w)).filter fun s => s.top = q.point w e).map
      (q.strength w) =
    ((StripMoves.segments (q.charts w)).filter fun s => s.foot = q.point w e).map
      (q.strength w) := by
  rw [q.top_roster w hm he, q.foot_roster w hm he]
  obtain ⟨y,jump,wave,names,packet,_⟩ := (z.history.history.valid e hm).extra mixed
  simp [Physical.family, Physical.waves, Ticket.heads, jump, wave, names, packet,
    Mixed.names, Mixed.output]

end Division
end Driver.End
end Cycle
end PeriodicEuler
end
end
