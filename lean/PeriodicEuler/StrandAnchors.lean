-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandStage
public import PeriodicEuler.StrandPlace
public import PeriodicEuler.PhysicalReading
public import PeriodicEuler.SlabDate

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Point Run)
open Cycle.SlabMoves
open StripMoves (segments mem_segments)
set_option autoImplicit false

namespace Strands.Book
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ}
    (a : Book σ n) {f g : AssignedStrips.Segment D} {P Q : Point → Prop} {i : ℕ}

open PeriodicLift (Anchor Link Sites)
open AssignedStrips (Padded Adjacent)
abbrev support (D : Run) := D.map AssignedStrips.Chart.slab

theorem by_join (pad : Padded D) (adj : Adjacent D) (join : f.top = g.foot) :
    Link (support D) (strandAnchor f) (strandAnchor g) := by
  have pos : 0 < f.top.level := by rw [join]; exact Nat.succ_pos _
  obtain ⟨_,_,_,_,_,list,rule,L,R⟩ := strand_place pad adj f.top pos f.i.isLt
  obtain ⟨_,h,u⟩ := L f rfl
  obtain ⟨_,k,v⟩ := R g join.symm
  exact .trans u (.trans (.join list rule h k) (.symm v))

theorem linked (pad : Padded D) (adj : Adjacent D) (eq : a.name f = a.name g) :
    Link (support D) (strandAnchor f) (strandAnchor g) := by
  have chain {f g : AssignedStrips.Segment D} (path : StrandPath a.hit f g) :
      Link (support D) (strandAnchor f) (strandAnchor g) := by
    induction path with
    | refl => exact .refl _
    | tail _ h ih => exact .trans ih (by_join pad adj h.1)
  exact (a.name_iff.mp eq).elim chain (fun path => .symm (chain path))

def anchor (i : ℕ) : Anchor :=
  if k : ∃ f, a.name f = i then strandAnchor k.choose else ⟨0,0⟩

theorem anchor_link (pad : Padded D) (adj : Adjacent D) (f : AssignedStrips.Segment D) :
    Link (support D) (a.anchor (a.name f)) (strandAnchor f) := by
  have k : ∃ g, a.name g = a.name f := ⟨f,rfl⟩
  rw [anchor,dite_eq_left k]
  exact a.linked pad adj k.choose_spec

theorem site_links (pad : Padded D) (adj : Adjacent D) :
    Sites (support D) a.live a.anchor n := by
  intro i hi _
  let j : Fin n := ⟨i,hi⟩
  obtain ⟨pre,rest,u,v,x,list,rule,left,right⟩ :=
    strand_place pad adj (a.event j) (a.inside j).1 (a.inside j).2
  refine ⟨pre,rest,u,v,x,list,rule,?_,?_⟩
  · intro k hk
    rw [← Finset.mem_val,(a.change j).1] at hk
    obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hk
    obtain ⟨g,hg,l⟩ := left f (mem_incoming.mp hf)
    exact ⟨g,hg,.trans (a.anchor_link pad adj f) l⟩
  intro k hk
  rw [← Finset.mem_val,(a.change j).2] at hk
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hk
  obtain ⟨g,hg,l⟩ := right f (mem_outgoing.mp hf)
  exact ⟨g,hg,.trans (a.anchor_link pad adj f) l⟩

theorem even {k : ℕ} (h : k ∈ a.live i) : ∃ j, k = 2*j := by
  obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp (show k ∈ (throughCut D (a.cut i)).map a.name from h)
  exact ⟨_,rfl⟩

end Strands.Book

namespace Cycle.Driver.End.Division
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

theorem strandSites : PeriodicLift.Sites (q.slabs w) (q.strandBook s w hb).live
    (q.strandBook s w hb).anchor ((z.physicalRun s).stage (s+b)).val := by
  have r := (q.strandBook s w hb).site_links (q.padded w) (q.adjacent w (q.joint w))
  rwa [Strands.Book.support,q.map_slab_charts] at r

theorem strandLink (f : AssignedStrips.Segment (q.charts w)) :
    let a := q.strandBook s w hb
    PeriodicLift.Link (q.slabs w) (a.anchor (a.name f))
      ⟨Backward.elapsed ((q.slabs w).take f.i.val),f.f.x⟩ := by
  have l := (q.strandBook s w hb).anchor_link (q.padded w) (q.adjacent w (q.joint w)) f
  rwa [Strands.Book.support,strandAnchor,q.map_slab_charts] at l

open PrefixLink.CrossingGeometry

theorem strandPackets (C : ℝ) (i : z.PrefixIndex s b) :
    let a := q.strandBook s w hb
    let V := z.slabDiagram s b w C
    (a.live i.val \ a.live (i.val+1)).val.map a.strength = V.input i .fast ∧
    (a.live (i.val+1) \ a.live i.val).val.map a.strength = V.output i .fast := by
  let a := q.strandBook s w hb
  have eq : a.strength ∘ a.name = q.strength w := funext (a.strength_name)
  dsimp only
  rw [(a.change i).1,(a.change i).2,Multiset.map_map,Multiset.map_map,eq]
  have inp := (q.event_input s hb w i).trans
    ((z.tracks.log.record i (z.toIndex i).isLt).incoming (PassageWindow.family w)).symm
  have out := q.event_output s hb w i
  change _ = z.drawing.input i (PassageWindow.family w) at inp
  cases w <;> simp only [slabDiagram,Bool.false_eq_true,ite_false,ite_true,
    Diagram.mirror_input,Diagram.truncate_input,Diagram.mirror_output,Diagram.truncate_output] <;>
    exact ⟨inp,out⟩

end Cycle.Driver.End.Division

end PeriodicEuler
end
end
