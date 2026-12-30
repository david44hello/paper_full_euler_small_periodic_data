-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandRecord

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Width.WaveRow
set_option autoImplicit false

/-- Only the four scalar observations are used at the isolated time
cuts. Represent them by the positive and negative parts of the principal
packet followed by the two transverse totals. The open time cells use
the full physical state lists. -/
def encode (u : FiniteStrips.Waves) : WaveRow where
  size := 4
  kind
    | 0 | 1 => .w
    | 2 => .z
    | _ => .contact
  state
    | 0 => (0,0,0)
    | 1 => ((u.mass .w + u.net)/2,0,0)
    | 2 => (u.net,0,0)
    | 3 => (u.net + u.mass .z,0,0)
    | _ => (u.net + u.mass .z,0,u.mass .contact)

def values (p : WaveRow) : FiniteStrips.Waves where
  net := p.net
  mass
    | .w => p.Vw
    | .z => p.Vz
    | .contact => p.Kp

theorem decode (u : FiniteStrips.Waves) (bound : |u.net| ≤ u.mass .w)
    (other : 0 ≤ u.mass .z) (fixed : 0 ≤ u.mass .contact) :
    (encode u).values = u := by
  have h₁ : 0 ≤ (u.mass .w + u.net)/2 := by linarith only [(abs_le.mp bound).1]
  have h₂ : u.net - (u.mass .w + u.net)/2 ≤ 0 := by linarith only [(abs_le.mp bound).2]
  refine congrArg₂ FiniteStrips.Waves.mk ?_ (funext ?_)
  · simp [net,partialNet,own,jump,encode,velocity,Finset.sum_range_succ]
  intro a
  cases a <;> simp [Vw,Vz,Kp,own,WaveRow.other,contact,jump,encode,
    velocity,entropy,Finset.sum_range_succ,abs_of_nonneg h₁,abs_of_nonpos h₂,
    abs_of_nonneg other,abs_of_nonneg fixed]
  ring

end Width.WaveRow

open Localize MeasureTheory
open FiniteStrips (Run Short Ends)
open PeriodicLift (Anchor Link Sites)
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {R : Run}

def selected (I : Decay.Piece) (i : ℕ) :=
  ((p.strands w).live i).filter fun j =>
    PeriodicLift.keep (PeriodicLift.canonical (p.division.slabs w) 0 ((p.strands w).anchor j)) I

def total (I : Decay.Piece) (i : ℕ) (F : ℝ → ℝ) :=
  ∑ j ∈ p.selected w I i, F ((p.strands w).strength j)

theorem total_bound (I : Decay.Piece) (i : ℕ) : |p.total w I i id| ≤ p.total w I i abs :=
  Finset.abs_sum_le_sum_abs _ _

theorem stage_first : ((h.run n).stage t).val = 0 := by
  have layout := (h.slabControl n).layout
  by_contra! bad
  have lt := Nat.pos_of_ne_zero bad
  have hi : 0 < (h.run n).last := lt.trans_le (Nat.le_of_lt_succ ((h.run n).stage t).isLt)
  exact (lt_add_of_pos_right t (layout.later hi)).not_ge
    (((h.slabProjection n).time t _ hi).mp lt)

def launchWaves (I : Decay.Piece) :=
  InitialBoundary.readout w p.row (fun i =>
    PeriodicLift.keep (PeriodicLift.canonical (p.division.slabs w) 0
      (p.division.initialNetAnchor p.ordinary.1.1 w p.row i)) I)

/-- At an interior cut the principal packet is read on the post-group
stage. The transverse totals have an ordinary half-open arc convention. -/
def readWaves (I : Decay.Piece) (v : ℝ) : FiniteStrips.Waves :=
  let arc := ArcTransfer.rowWaves (h.rows n v) w (FiniteStrips.mapEnds (p.curve w v) I)
  if v = t then p.launchWaves w I
  else if v = e then ArcTransfer.rowWaves (h.rows n e) w I
  else {
    net := p.total w I ((h.run n).stage v).val id
    mass := fun a => match a with
      | .w => p.total w I ((h.run n).stage v).val abs
      | _ => arc.mass a }

theorem read_first (I : Decay.Piece) :
    p.readWaves w I t = p.launchWaves w I := by rw [readWaves]; simp

theorem read_last (I : Decay.Piece) :
    p.readWaves w I e = ArcTransfer.rowWaves (h.rows n e) w I := by
  have ne : e ≠ t := (sub_pos.mp p.ordinary.1.1).ne'
  simp [readWaves,ne]

theorem read_nonneg (I : Decay.Piece) (v : ℝ) :
    0 ≤ (p.readWaves w I v).mass .z ∧ 0 ≤ (p.readWaves w I v).mass .contact := by
  by_cases ht : v = t
  · rw [ht,p.read_first]
    simp only [launchWaves,InitialBoundary.readout,InitialBoundary.amount]
    constructor <;> apply Finset.sum_nonneg <;> intro j _ <;>
      unfold InitialBoundary.term <;> split <;> first | exact abs_nonneg _ | exact le_rfl
  simp only [readWaves,ite_eq_right ht]
  split <;> simp only [ArcTransfer.rowWaves, ArcTransfer.waves] <;>
    exact ⟨measureReal_nonneg,measureReal_nonneg⟩

theorem record_sum (side : R.right = p.rightSide w) (I : Decay.Piece) (i : ℕ) (v : ℝ)
    (F : ℝ → ℝ) :
    ∑ j ∈ (p.register w).occ.sectionAt R I i v, F ((p.register w).σ j) = p.total w I i F := by
  have eq : (p.register w).occ.sectionAt R I i v = p.selected w I i := by
    unfold StripCharges.Occurrences.sectionAt selected
    refine Finset.filter_congr ?_
    intro j hj
    change PeriodicLift.keep (R.right v j) I ↔ _
    rw [side,rightSide,PeriodicLift.right,p.anchor_live w hj]
  rw [eq]
  rfl

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
