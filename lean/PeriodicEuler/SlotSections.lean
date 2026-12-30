-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotReading
public import PeriodicEuler.MeshSections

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

variable {good : ℝ → Prop}
    (data : ∀ I (hi : tests good I), p.Slots w I hi.1)

def measured : Run := (p.baseRun w).withWidths (P := tests good) (fun I hi => (data I hi).motion)

theorem measured_read (I : Decay.Piece) (hi : tests good I) :
    (p.measured w data).waves I = (data I hi).motion.waves := by
  simp only [measured,Run.withWidths,dite_eq_left hi]

theorem measured_right : (p.measured w data).right = p.rightSide w := rfl

def measuredFirst (clear : ∀ x, good x → p.clear w x) : p.First w good (p.measured w data) where
  label := p.opening
  curve := rfl
  jump := rfl
  sample := rfl
  side i := by rw [measured_right,rightSide,PeriodicLift.right,p.anchor_open]
  observed I hi := by
    rw [p.measured_read w data I hi,(data I hi).first clear hi]
    apply congrArg (InitialBoundary.readout _ _)
    funext i
    change _ = PeriodicLift.keep ((p.measured w data).right t (p.opening i)) I
    rw [measured_right,rightSide,PeriodicLift.right,p.anchor_open]

theorem measured_end (clear : ∀ x, good x → p.clear w x) (I : Decay.Piece) (hi : tests good I) :
    (p.measured w data).waves I e = ArcTransfer.rowWaves (h.rows n e) w I := by
  rw [p.measured_read w data I hi]
  exact (data I hi).last clear hi

def measuredEnd (clear : ∀ x, good x → p.clear w x) :
    StripIncidence.Section (p.measured w data) e
      ((h.slabPeriod n e w).diagram.history.sounds (h.slabPeriod n e w).n) (tests good) :=
  p.sectionAtEnd w (endLabel _) (by
    intro i a
    rw [measured_right,rightSide,PeriodicLift.right,p.anchor_close]) (p.measured_end w data clear) clear

theorem stable {s z : ℝ} {P : Decay.Piece → Prop} (R : Run)
    (runs : ∀ I, P I → Width.Run s z (R.D I)) :
    R.withWidths runs = (R.withWidths runs).withWidths runs := by
  unfold Run.withWidths Run.withWidthTheta
  simp only
  congr 1 <;> funext I <;> by_cases h : P I <;> simp [h]
  all_goals rfl

/-- From positive-slot geometry alone, construct the two full sections,
the incidences and the strip charges at every intervening observation. -/
def measuredStrips (clear : ∀ x, good x → p.clear w x) : p.Strips w good (p.measured w data) where
  first := p.measuredFirst w data clear
  occ := p.occurrences w (p.measured_right w data)
  weight _ _ := rfl
  cells I hi := (data I hi).cells
  transit I hi := (data I hi).read
  aligned := stable (p.baseRun w) (P := tests good) (fun I hi => (data I hi).motion)
  links v _ j hj := by
    change Link (p.division.slabs w) (p.readAnchor w j) ((p.strands w).anchor j)
    rw [p.anchor_live w hj]
    exact .refl _
  net I hi v hv := by
    change ((p.measured w data).waves I v).net = ∑ j ∈
      (p.register w).occ.sectionAt (p.measured w data) I ((p.register w).stage t e v) v,
        id ((p.register w).σ j)
    rw [p.record_sum w (p.measured_right w data),p.register_stage w hv.2,
      p.measured_read w data I hi]
    exact ((data I hi).sums clear hi v).1
  variation I hi v hv := by
    change ((p.measured w data).waves I v).mass .w = ∑ j ∈
      (p.register w).occ.sectionAt (p.measured w data) I ((p.register w).stage t e v) v,
        |(p.register w).σ j|
    rw [p.record_sum w (p.measured_right w data),p.register_stage w hv.2,
      p.measured_read w data I hi]
    exact ((data I hi).sums clear hi v).2
  source _ _ := rfl
  finish := p.measuredEnd w data clear
  read := p.measured_end w data clear

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
