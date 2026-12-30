-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSegments
public import PeriodicEuler.SlabBefore
public import PeriodicEuler.SlabSeek
public import PeriodicEuler.ShortGeometry

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open AssignedStrips (Point)
open FreeFlight PassageWindow
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b : ℝ} (q : z.Division a b) (w : Bool) {e : Ticket}

def point (e : Ticket) : Point :=
  ⟨q.level e.time,Cell.site w e.site,Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem point_inj {e' : Ticket} (hm : e ∈ z.data.log) (hm' : e' ∈ z.data.log)
    (he : e.time ∈ Ioo a b) (he' : e'.time ∈ Ioo a b)
    (eq : q.point w e = q.point w e') : e.point = e'.point := by
  have time : e.time = e'.time :=
    q.level_strictAntiOn.injOn (x₁ := e.time) (x₂ := e'.time)
      ⟨he,z.mem_ticketTimes.mpr ⟨_,hm,rfl⟩⟩ ⟨he',z.mem_ticketTimes.mpr ⟨_,hm',rfl⟩⟩
      (congrArg Point.level eq)
  have site : Cell.site w e.site = Cell.site w e'.site := congrArg Point.x eq
  have back := congrArg (Cell.site w) site
  rw [Cell.site_site,Cell.site_site,Int.fract_eq_self.mpr (show e.site ∈ Ico (0:ℝ) 1 from e.before.site_mem _ _),
    Int.fract_eq_self.mpr (show e'.site ∈ Ico (0:ℝ) 1 from e'.before.site_mem _ _)] at back
  exact Prod.ext time back

/-- A physical label from a binary event reaches its own upper end
in the backward list, regardless of the other tickets at this time. -/
theorem supply_label (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b)
    (i : ℕ) (hi : i ∈ e.before.labels) (site : e.before.site i 0 = e.site)
    (σ : ℝ) (kind : (e.trace i).kind = some (family w, σ)) :
    ∃ f : AssignedStrips.Segment (q.charts w), q.strength w f = σ ∧
      f.top = q.point w e ∧ q.label w f = i := by
  have tick := z.mem_ticketTimes.mpr ⟨e,hm,rfl⟩
  obtain ⟨l,_,_,cut,hf,_⟩ := q.seek_ticket he tick
  let c := q.cell l
  obtain ⟨live,pos,entry⟩ :=
    (c.f.slab_before hm hf i (e.trace i)).mpr ⟨hi,site,rfl⟩
  have read : (c.f.x.entries i).kind = some (family w, σ) := by rw [entry,kind]
  have finish := (c.f.landing_ticket tick hf).1.trans cut.symm
  obtain ⟨f,idx,lab,str,top⟩ := q.exists_segment_at w l finish ⟨live,pos,σ,read⟩
  have row := Clock.tight c.f.depart.forget (d.script.safe d.scale c.f.depart.forget)
  have amp : c.f.F.σ i = σ := by rw [row.strength i live, Entry.strength,read]
  exact ⟨f,str.trans amp,Point.ext (idx.trans (q.level_eq cut).symm) top,lab⟩

theorem departing_site (s : AssignedStrips.Segment (q.charts w))
    {i : Fin q.grid.size} (idx : q.cellIndex w s = i)
    (start : (q.cell i).f.u = q.grid.cut i) :
    s.foot.x = Cell.site w ((q.cell i).f.F.site (q.label w s) 0) := by
  have row := q.label_spec w s
  rw [idx] at row
  obtain ⟨live,k,eq⟩ := row
  have pos := Cell.copy_site (c := q.cell i) (w := w) live k (q.grid.cut i)
  rw [← eq,show q.grid.cut i - (q.cell i).f.u = 0 by linarith only [start],
    Scene.site_zero] at pos
  have same := congrArg (Cell.site w) pos
  rw [Cell.site_site] at same
  change Int.fract (s.f.pos s.chart.slab.T) = _
  rw [q.segment_chart w s,idx,chart_slab,(q.lifts _ w).length,Scene.site_zero]
  exact same

/-- Each outgoing label gives a distinct lower end at the same
interaction point, including all members of a new rarefaction fan. -/
theorem supply_out (hm : e ∈ z.data.log) (he : e.time ∈ Ioo a b)
    (i : ℕ) (hi : i ∈ (e.after d.A).labels) (site : (e.after d.A).site i 0 = e.site)
    (σ : ℝ) (kind : (e.next i).kind = some (family w, σ)) :
    ∃ f : AssignedStrips.Segment (q.charts w), q.strength w f = σ ∧
      f.foot = q.point w e ∧ q.label w f = i := by
  have tick := z.mem_ticketTimes.mpr ⟨e,hm,rfl⟩
  obtain ⟨l,r,next,cut,hf,hg⟩ := q.seek_ticket he tick
  let c := q.cell r
  obtain ⟨live,pos,entry⟩ := (c.f.slab_after hm hg i (e.next i)).mpr ⟨hi,site,rfl⟩
  have read : (c.f.x.entries i).kind = some (family w, σ) := by rw [entry,kind]
  have start : c.f.u = q.grid.cut r :=
    ((q.cell l).f.slab_landing c.f tick hf hg).2.1.trans ((congrArg q.grid.cut next).trans cut).symm
  obtain ⟨f,idx,lab,str,_⟩ := q.exists_segment w r live ⟨σ,read⟩
  have row := Clock.tight c.f.depart.forget (d.script.safe d.scale c.f.depart.forget)
  have amp : c.f.F.σ i = σ := by rw [row.strength i live, Entry.strength,read]
  have foot := q.departing_site w f ((q.cellIndex_eq_iff w f r).mpr idx) start
  rw [lab,pos] at foot
  refine ⟨f,str.trans amp,Point.ext ?_ foot,lab⟩
  change f.i.val+1 = q.level e.time
  rw [q.level_eq cut,idx,Fin.val_rev,Fin.val_rev]
  omega

end Cycle.Driver.End.Division

end PeriodicEuler
end
end
