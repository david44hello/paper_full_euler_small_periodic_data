-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotSums
public import PeriodicEuler.SlotFixed
public import PeriodicEuler.SlotMoving
public import PeriodicEuler.SlotSections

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

open Width.GridRegular (RowEnd orient)
variable {I : Decay.Piece} {E : Set ℝ} {p w} {i : ℕ}

/-- Use one ordinary observation of both ends and the intervening
physical row. The two slopes refer to the oriented coordinates. -/
structure Observed (p : h.EndPoint n e) (w : Bool) (v x V : ℝ) : Prop where
  test : RowEnd G (h.rows n v) w ((h.run n).profile v)
    (if w then p.curve w v x else -p.curve w v x) (if w then V else -V)

structure PlacedSlot (a : p.Partition w I.1 I.2 E) (i : ℕ) where
  time : ℝ
  inside : time ∈ a.grid.cell i
  V : ℝ
  W : ℝ
  choice : SlotChoice a i time V W
  left : p.Observed w time I.1 V
  right : p.Observed w time I.2 W
  order : p.StripOrder w I.1 I.2 (a.grid.cell i)

namespace Partition
variable (a : p.Partition w I.1 I.2 E)

def Positive (i : ℕ) := i < a.grid.size ∧ a.grid.cut i < a.grid.cut (i+1)

variable (data : ∀ i, a.Positive (I := I) i → PlacedSlot (I := I) a i)

def spatial (i : ℕ) : Width.Subflight :=
  if hi : a.Positive (I := I) i then (data i hi).choice.d.p
  else ⟨0,fun _ => base,fun _ => 0,fun _ => 0,fun _ => .nonphysical,fun _ => false⟩

theorem spatial_eq (hi : a.Positive (I := I) i) :
    a.spatial data i = (data i hi).choice.d.p :=
  dite_eq_left hi

def cells : p.Cells w I where
  cuts := E
  partition := a
  flight := a.spatial data
  atCuts := p.atCut w I
  slot i hi pos := by
    rw [a.spatial_eq data ⟨hi,pos⟩]
    exact (data i ⟨hi,pos⟩).choice.slot
  ends i hi pos := by
    rw [a.spatial_eq data ⟨hi,pos⟩]
    exact (data i ⟨hi,pos⟩).choice.ends

variable (short : Short I)

include short in
theorem readout (S : Width.TransitRows.Strip a.grid s.chart.cMin
    (sSup ((p.baseRun w).D I '' Icc t e)))
    (left : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) I.1)
    (right : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) I.2) :
    a.clock.Readout (P := Width.GridRegular.grid base w (a.cells data).grid)
      S (h.slabPeriod n e w).travel := by
  constructor
  · intro i hi pos
    have ok : a.Positive (I := I) i := ⟨hi,pos⟩
    let f := data i ok
    change (orient base w (a.spatial data i)).V false = _
    rw [a.spatial_eq data ok]
    exact (f.choice.transverse (I := I) hi f.inside f.left.test f.right.test).1.trans
      (a.moving_total hi f.inside f.order short S left right).symm
  intro i hi pos
  have ok : a.Positive (I := I) i := ⟨hi,pos⟩
  let f := data i ok
  change (orient base w (a.spatial data i)).K = _
  rw [a.spatial_eq data ok]
  exact (f.choice.transverse (I := I) hi f.inside f.left.test f.right.test).2.trans
    (a.stationary_sum hi f.inside f.order short S left right).symm

def slots (short : Short I) : p.Slots w I short where
  cells := a.cells data
  trace := rfl
  read := by
    unfold Cells.Reads
    exact a.readout data short _ (fun _ _ => rfl) (fun _ _ => rfl)
  principal i hi pos := by
    have ok : a.Positive (I := I) i := ⟨hi,pos⟩
    let f := data i ok
    change (orient base w (a.spatial data i)).toRow.net = _ ∧
      (orient base w (a.spatial data i)).toRow.Vw = _
    rw [a.spatial_eq data ok]
    exact f.choice.principal (I := I) hi f.inside

end Partition
end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
