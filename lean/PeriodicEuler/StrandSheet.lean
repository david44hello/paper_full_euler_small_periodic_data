-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandLast
public import PeriodicEuler.StrandAcross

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

/-- A segment name and an oriented site reduced modulo one. -/
abbrev Stamp (D : Run) := AssignedStrips.Segment D × ℝ

def topStamp (f : AssignedStrips.Segment D) : Stamp D := (a.last f, f.top.x)
def footStamp (f : AssignedStrips.Segment D) : Stamp D := (a.last f, f.foot.x)

def doneAt (i : ℕ) (X : Point) := ∃ j : Fin n, j.val < i ∧ a.event j = X

/-- During a simultaneous group, replace only the processed sites.
Every untouched point retains its incoming representative. -/
def sheet (l i : ℕ) : Multiset (Stamp D) :=
  ((segments D).filter fun f => f.top.level = l ∧ ¬ a.doneAt i f.top).map a.topStamp +
  ((segments D).filter fun f => f.foot.level = l ∧ a.doneAt i f.foot).map a.footStamp

def arriving (l : ℕ) :=
  ((segments D).filter fun f => f.top.level = l).map a.topStamp

def departing (l : ℕ) :=
  ((segments D).filter fun f => f.foot.level = l).map a.footStamp

def before (j : Fin n) := a.sheet (a.event j).level j.val
def after (j : Fin n) := a.sheet (a.event j).level (j.val+1)

theorem transit (eq : f.top = g.foot) (away : ¬ a.hit f.top) : a.topStamp f = a.footStamp g := by
  have same := a.last_eq_iff.mpr (a.name_iff.mpr (Or.inl (.single ⟨eq,away⟩)))
  exact Prod.ext same (congrArg Point.x eq)

end Strands.Book

namespace StripProduct

variable {D : AssignedStrips.Run}
/-- The marked position retained at each end of a flight. -/
def stamp (t : ℝ) (f : Mark D) : Strands.Book.Stamp D := (f.1, Int.fract (f.2 t))

def stamps (t : ℝ) (l : List (Mark D)) : Multiset (Strands.Book.Stamp D) :=
  ↑(l.map (stamp t))

end StripProduct

end PeriodicEuler
end
end
