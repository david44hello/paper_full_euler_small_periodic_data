-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandAnchors
public import PeriodicEuler.ArcEnd

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open FiniteStrips (Run Short Ends)
open PeriodicLift (Anchor Link Sites)
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {R : Run}

abbrev strands := p.division.strandBook t w p.ordinary

def strandCount (h : Full s U t b k) (n : ℕ) (e : ℝ) :=
  (((h.driver n).endState.physicalRun t).stage (t+(e-t))).val

theorem count_eq (h : Full s U t b k) (n : ℕ) (e : ℝ) (w : Bool) :
    strandCount h n e = (h.slabPeriod n e w).n := by
  rw [strandCount,add_sub_cancel]
  rfl

/-- Even names record lives. The other labels read the two boundary
rows, where both families are tested at the same time. -/
def opening (p : h.EndPoint n e) : Fin p.row.length ↪ ℕ :=
  ⟨fun j => 4*j.val+3,fun i j eq => Fin.ext (by change 4*i.val+3 = 4*j.val+3 at eq; omega)⟩

def readAnchor (j : ℕ) : Anchor :=
  if j % 2 = 0 then (p.strands w).anchor j else
  if j % 4 = 3 then p.division.initialNetAnchor p.ordinary.1.1 w p.row (j / 4) else
  Function.extend (endLabel (h.rows n e).m)
    (fun i => (⟨0,InitialBoundary.orient w ((h.rows n e).front i.1).x⟩ : Anchor))
    (fun _ => ⟨0,0⟩) j

theorem anchor_open (j : Fin p.row.length) :
    p.readAnchor w (p.opening j) = p.division.initialNetAnchor p.ordinary.1.1 w p.row j := by
  rw [readAnchor,ite_eq_right (by change (4*j.val+3)%2 ≠ 0; omega),
    ite_eq_left (by change (4*j.val+3)%4 = 3; omega)]
  exact congrArg (p.division.initialNetAnchor p.ordinary.1.1 w p.row)
    (show (4*j.val+3)/4 = j.val by omega)

theorem anchor_close (i : Fin (h.rows n e).m × Bool) :
    p.readAnchor w (endLabel (h.rows n e).m i) =
      ⟨0,InitialBoundary.orient w ((h.rows n e).front i.1).x⟩ := by
  have val : endLabel (h.rows n e).m i = 4 * (2 * i.1.val + i.2.toNat) + 1 := rfl
  rw [readAnchor,ite_eq_right (by omega : endLabel (h.rows n e).m i % 2 ≠ 0),
    ite_eq_right (by omega : endLabel (h.rows n e).m i % 4 ≠ 3)]
  exact (endLabel (h.rows n e).m).injective.extend_apply _ _ _

theorem anchor_live {j i : ℕ} (hj : j ∈ (p.strands w).live i) :
    p.readAnchor w j = (p.strands w).anchor j := by
  obtain ⟨l,eq⟩ := (p.strands w).even hj
  rw [readAnchor,ite_eq_left (by omega : j % 2 = 0)]

def rightSide := PeriodicLift.right (p.division.slabs w) 0 (fun _ => p.readAnchor w)

def occurrences (side : R.right = p.rightSide w) : Occurrences p w R where
  anchors := (p.strands w).anchor
  row _ := p.readAnchor w
  right := side
  live := (p.strands w).live
  sites := by
    rw [← count_eq]
    exact p.division.strandSites t p.ordinary w
  σ := (p.strands w).strength
  arrives i hi := by
    rw [← count_eq] at hi
    rw [h.slabDiagram_eq]
    exact (p.division.strandPackets t p.ordinary w s.scale.C ⟨i,hi⟩).1
  leaves i hi := by
    rw [← count_eq] at hi
    rw [h.slabDiagram_eq]
    exact (p.division.strandPackets t p.ordinary w s.scale.C ⟨i,hi⟩).2

def draft : Run where
  curve := p.curve w
  right := p.rightSide w
  weight := h.runWeight w n
  waves _ _ := ⟨0,fun _ => 0⟩
  theta _ _ := 0
  source _ := 0
  jump := InitialBoundary.sites w p.row
  sample := StripSampling.sampleSet h.mesh n w
  data := StripSampling.data (h.mesh.initialStage n (h.mesh.η n)) w
  defect := StripSampling.defect (h.mesh.initialStage n (h.mesh.η n)) w

def register := (p.occurrences w (R := p.draft w) rfl).record rfl

theorem register_stage {v : ℝ} (hv : v ≤ e) :
    (p.register w).stage t e v = ((h.run n).stage v).val := by
  let d := p.register w
  have lay := (h.slabPeriod n e w).control.layout
  have last : (h.slabPeriod n e w).n ≤ (h.run n).last :=
    Nat.le_of_lt_succ ((h.run n).stage e).isLt
  have pre : ((h.run n).stage v).val ≤ (h.slabPeriod n e w).n := by
    by_contra! bad
    have le := bad.trans_le (Nat.le_of_lt_succ ((h.run n).stage v).isLt)
    exact lt_irrefl _ (((h.slabProjection n).time e _ le).mpr
      ((((h.slabProjection n).time v _ le).mp bad).trans hv))
  have test (i : ℕ) (hi : i < (h.slabPeriod n e w).n) :
      i < d.stage t e v ↔ i < ((h.run n).stage v).val := by
    have inside := (h.slabPeriod_events n e w p.ordinary i (hi.trans_le last)).mp hi
    rw [StripIncidence.Record.stage,Charge.Strip.before_index _ (d.ordered lay t) hi,
      (h.slabProjection n).time v _ (hi.trans_le last)]
    change t+(h.slabPeriod n e w).diagram.time (i+1) ≤ v ∧
      t+(h.slabPeriod n e w).diagram.time (i+1) < e ↔ _
    rw [and_iff_left inside,h.slabPeriod_time]
  have earlier : d.stage t e v ≤ (h.slabPeriod n e w).n :=
    (d.strip t e (0,0)).index_le _ _
  exact le_antisymm (le_of_not_gt fun lt => (lt_irrefl _ ((test _ (lt.trans_le earlier)).mp lt)))
    (le_of_not_gt fun lt => (lt_irrefl _ ((test _ (lt.trans_le pre)).mpr lt)))

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
