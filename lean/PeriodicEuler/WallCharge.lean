-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallFollow
public import PeriodicEuler.PoolLaunch
public import PeriodicEuler.PoolBand

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open InitialBoundary (orient)
open Backward (Cut Inside)
open AssignedStrips (lo hi)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ}

namespace PoolFrame
variable (a : PoolFrame z b) (w : Bool) {E : Compete.End}
local notation "D" => a.q.charts w
local notation "M" => a.mesh w

open Cycle.SlabMoves (mem_incoming mem_outgoing)
open UnitInteractions (mass)

/-- A physical run with the common local clock, before choosing any survey. -/
def run : Charge.Run where
  vertex := (a.record w).vertex
  time i := z.drawing.time (i+1)

def wall (E : Compete.End) (i : ℕ) :=
  E.a < z.drawing.time (i+1) ∧ z.drawing.time (i+1) < E.b ∧ Int.fract (z.drawing.site i) = E.site

def sample (E : Compete.End) (i : ℕ) : Charge.Label → ℝ × ℝ
  | none => (z.drawing.time (i+1),Int.fract (z.drawing.site i))
  | some g => (a.clip w E g,a.position w g (a.clip w E g))

def strip (E : Compete.End) : Charge.Strip (a.run w) where
  start := 0
  stop := E.b
  translate i l :=
    let u := a.sample w E i l
    if wall (z := z) E i then none
    else if hk : E.Mem M w u.1 u.2 then some (Exists.choose hk) else none

def initial (E : Compete.End) := mass ((a.record w).occ.roster (a.keep w E) 0)
def source (E : Compete.End) := (a.strip w E).source a.n

theorem stamp (i : z.PrefixIndex a.s b) :
    z.drawing.time (i.val+1) = (z.edit i).time ∧
    Int.fract (z.drawing.site i) = (z.edit i).site :=
  ⟨congrArg Prod.fst (z.tracks.clock (z.toIndex i).isLt).1,
    congrArg Prod.snd (z.tracks.clock (z.toIndex i).isLt).1⟩

theorem cut (i : z.PrefixIndex a.s b) (l : Charge.Label) (E : Compete.End) :
    l ∈ (a.strip w E).cut i ↔ l ∈ ((a.run w).vertex i).labels ∧
      (z.edit i).time < E.b ∧ ¬ wall (z := z) E i ∧
      E.Mem M w (a.sample w E i l).1 (a.sample w E i l).2 := by
  have pos : 0 ≤ (z.edit i).time := (z.encounter_time _ a.hb i.isLt).1.1.le
  have date : (a.run w).time i = (z.edit i).time := (a.stamp i).1
  rw [Charge.Strip.cut,Finset.mem_filter]
  by_cases hv : wall (z := z) E i <;>
    by_cases hk : E.Mem M w (a.sample w E i l).1 (a.sample w E i l).2 <;>
      simp [strip,pos,date,hv,hk]

theorem leaves (i : z.PrefixIndex a.s b) {g : ℕ}
    (hg : g ∈ (a.record w).occ.outgoing i) :
    ∃ f : AssignedStrips.Segment D, f.foot = a.q.point w (z.edit i) ∧ (a.book w).name f = g := by
  change g ∈ (a.q.packetBook a.s a.hb w).live (i.val+1) \
    (a.q.packetBook a.s a.hb w).live i.val at hg
  rw [a.q.packet_live,← Finset.mem_val,((a.q.strandBook a.s w a.hb).change i).2] at hg
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hg
  exact ⟨f,mem_outgoing.mp hf,rfl⟩

theorem through (valid : a.Valid w E) (i : z.PrefixIndex a.s b)
    (lt : (z.edit i).time < E.b)
    (away : (z.edit i).time < E.a ∨ (z.edit i).site ≠ E.site)
    (arr : ((a.record w).occ.incoming i).Nonempty) {g : ℕ}
    (hg : g ∈ (a.record w).occ.outgoing i) :
    a.keep w E g ↔ E.Mem M w (z.edit i).time (z.edit i).site := by
  obtain ⟨f,foot,rfl⟩ := a.leaves w i hg
  obtain ⟨r,hr⟩ := arr
  change r ∈ (a.q.packetBook a.s a.hb w).live i.val \
    (a.q.packetBook a.s a.hb w).live (i.val+1) at hr
  rw [a.q.packet_live,← Finset.mem_val,((a.q.strandBook a.s w a.hb).change i).1] at hr
  obtain ⟨k,hk,_⟩ := Multiset.mem_map.mp hr
  have time : a.q.date f.foot.level = (z.edit i).time := by
    rw [foot,a.q.date_edit a.s a.hb]
  have site : Cell.site w f.foot.x = (z.edit i).site := by
    rw [foot]
    change Cell.site w (Cell.site w (z.edit i).site) = _
    rw [Cell.site_site]
    exact Int.fract_eq_self.mpr ((z.edit i).before.site_mem _ _)
  obtain ⟨top,keep⟩ := a.keep_iff w valid f (time.trans_lt lt)
  have hit : AssignedStrips.Arrival D f.foot := ⟨k,(mem_incoming.mp hk).trans foot.symm⟩
  have clear : E.a ≤ a.q.date f.foot.level → Cell.site w f.foot.x ≠ E.site := by
    rw [time,site]
    exact fun le => away.resolve_left le.not_gt
  rw [keep,a.foot w valid f top hit clear,time,site]

end PoolFrame
end Cycle.Driver.End

end PeriodicEuler
end
end
