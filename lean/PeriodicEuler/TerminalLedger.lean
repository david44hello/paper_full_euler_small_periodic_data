-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TerminalCharge
public import PeriodicEuler.SlabMatch

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Run Point Index Below)
open TerminalCharge
set_option autoImplicit false

theorem TerminalCharge.Site.before {D : Run} {X P : Point}
    {σ : AssignedStrips.Segment D → ℝ} (a : Site σ X)
    (ne : X ≠ P) {c : Charge.Label} (hc : c ∈ a.vertex.labels)
    (inStrip : Below D (Site.tag D X c) P) : P.level < X.level := by
  cases c with
  | none => exact lt_of_le_of_ne inStrip.level (fun eq => ne (inStrip.eq_of_level eq))
  | some i =>
    rw [Charge.Vertex.labels] at hc
    split at hc
    · obtain ⟨k,hk,h⟩ := Finset.mem_image.mp hc
      obtain rfl := Option.some.inj h
      obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hk
      have foot := Cycle.SlabMoves.mem_outgoing.mp (Finset.mem_val.mpr hg)
      rw [Site.tag,extend_code] at inStrip
      rw [← foot]
      exact Nat.lt_succ_of_le inStrip.level
    simp at hc

namespace Cycle.Driver.End.Division
open SlabMoves StripLoad
open PrefixLink.CrossingGeometry
open PassageWindow (family)

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

include hb in
theorem chargeSite (i : z.PrefixIndex s b) :
    Site (q.strength w) (q.point w (z.edit i)) := by
  have recd := z.tracks.log.record i (z.toIndex i).isLt
  have sign := (packet_laws z.tracks.log.mesh (recd.labels z.tracks.log.mesh)
    recd.primary recd.secondary w).2
  have out := q.event_output s hb w i
  rw [show z.drawing = z.tracks.diagram from rfl] at out
  rw [← out] at sign
  exact ⟨sign.imp (fun hp g hg => hp _ (Multiset.mem_map_of_mem _ hg))
    (fun hn g hg => hn _ (Multiset.mem_map_of_mem _ hg))⟩

def stopTime (X : Point) := q.grid.cut (q.grid.size-X.level)

/-- Use the actual time of the physical replacement. The domain of the
charge run consists of its finite prefix. -/
def charges (hb : z.OrdinaryTime b) (w : Bool) : Charge.Run where
  vertex i := if hi : i < ((z.physicalRun s).stage (s+b)).val then
      (q.chargeSite s hb w ⟨i,hi⟩).vertex else ⟨0,∅,fun _ => 0,by simp⟩
  time i := z.drawing.time (i+1)

theorem vertex (i : z.PrefixIndex s b) :
    (q.charges s hb w).vertex i = (q.chargeSite s hb w i).vertex :=
  dite_eq_left i.isLt

theorem stamp (i : z.PrefixIndex s b) :
    (q.charges s hb w).time i = (z.edit i).time :=
  congrArg Prod.fst (z.tracks.clock (z.toIndex i).isLt).1

include hb in
theorem earlier_than (i : z.PrefixIndex s b) {P : Point}
    (low : P.level < (q.point w (z.edit i)).level) : (z.edit i).time < q.stopTime P := by
  have hit : (z.edit i).time ∈ Ioo 0 b ∧ (z.edit i).time ∈ z.ticketTimes := z.encounter_time s hb i.isLt
  change P.level < q.level (z.edit i).time at low
  obtain ⟨j,k,next,cut,_⟩ := q.seek_ticket hit.1 hit.2
  rw [q.level_eq cut,Fin.val_rev] at low
  have later : k.val+1 ≤ q.grid.size-P.level := by omega
  exact ((congrArg q.grid.cut next).trans cut).ge.trans_lt ((q.cell k).time.trans_le (q.grid.mono later))

def portion (hb : z.OrdinaryTime b) (w : Bool) (P : Point) :
    Charge.Strip (q.charges s hb w) where
  start := 0
  stop := q.stopTime P
  translate i c :=
    if hi : i < ((z.physicalRun s).stage (s+b)).val then
      let X := q.point w (z.edit (s := s) (b := b) ⟨i,hi⟩)
      if h : Below (q.charts w) (Site.tag (q.charts w) X c) P then some (-h.choose) else none
    else none

theorem cut_spec (i : z.PrefixIndex s b) (P : Point) (c : Charge.Label) :
    c ∈ (q.portion s hb w P).cut i ↔
      c ∈ (q.chargeSite s hb w i).vertex.labels ∧ (z.edit i).time < q.stopTime P ∧
      Below (q.charts w) (Site.tag (q.charts w) (q.point w (z.edit i)) c) P := by
  have pos := (z.encounter_time s hb i.isLt).1.1
  change 0 < (z.edit i).time at pos
  rw [Charge.Strip.cut,Finset.mem_filter,q.vertex,q.stamp]
  simp only [portion,dite_eq_left i.isLt,pos.le,true_and]
  split <;> simp_all only [ne_eq,Option.some_ne_none,not_false_eq_true,
    not_true_eq_false,and_true,and_false]

theorem cut_chosen (i : z.PrefixIndex s b) (P : Point)
    (ne : q.point w (z.edit i) ≠ P) :
    (q.portion s hb w P).cut i = (q.chargeSite s hb w i).chosen P := by
  ext c
  rw [cut_spec,Site.chosen,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
    ⟨h.1,q.earlier_than s hb w i ((q.chargeSite s hb w i).before ne h.1 h.2),h.2⟩⟩

theorem charge_value (P : Index (q.charts w)) (i : z.PrefixIndex s b)
    (ne : q.point w (z.edit i) ≠ P.val) :
    |delta (q.joins w) (q.schedule s hb w) P (q.point w (z.edit i))| =
      (q.portion s hb w P.val).q i := by
  have inside := q.edit_level w (z.edit i) (z.edit_mem i) (z.encounter_time s hb i.isLt).1
  rw [Charge.Strip.q,q.vertex,q.cut_chosen s hb w i _ ne,Site.charge _ P (q.joins w),
    delta_eq_fibers,StripMoves.interiorFiber,ite_eq_left inside,
    StripMoves.interiorFiber,ite_eq_left inside]

/-- The actual label allocation identifies every nonzero contribution
before the terminal interaction, with no hypothesis about its value. -/
def terminalMatch (P : Index (q.charts w)) :
    Match (q.joins w) (q.schedule s hb w) P (q.portion s hb w P.val)
      ((z.physicalRun s).stage (s+b)).val :=
  q.stripMatch s hb w P _ rfl fun i active =>
    q.charge_value s hb w P i (Finset.mem_erase.mp (Finset.mem_filter.mp active).1).1

end Cycle.Driver.End.Division

end PeriodicEuler
end
end
