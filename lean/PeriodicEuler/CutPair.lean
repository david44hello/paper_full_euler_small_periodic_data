-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ActualSlots
public import PeriodicEuler.PoolFrame
public import PeriodicEuler.PointBand

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Width Localize
open Backward (Cut)
set_option autoImplicit false
namespace UnitRuns.Full

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k e : ℝ} {n : ℕ} {w : Bool} {x y : Cut} {E : Set ℝ}
    {h : Full s U t b k}

/-- Stop at an actual incoming time layer. The enclosing ordinary
endpoint fixes the physical division even when the layer is an edit. -/
structure CutPair (h : Full s U t b k) (n : ℕ) (e : ℝ) extends h.EndPoint n e where
  level : ℕ
  inside : level < division.grid.size

namespace CutPair
variable (p : h.CutPair n e)

def finish := t + p.division.date p.level

def count : ℕ :=
  ((Finset.range (h.run n).last).filter fun i => (h.scene n).time (i+1) <
    p.division.date p.level).card

theorem count_le : p.count ≤ (h.run n).last :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

def period (w : Bool) : LiveTransit.Period (h.slabFlight n) :=
  ((h.fullPeriod n).truncate p.count_le).orient w

theorem period_diagram (w : Bool) :
    (p.period w).diagram =
      let d := (h.scene n).truncate (h.run n).last p.count s.scale.C
      if w then d else d.mirror := rfl

theorem period_time (w : Bool) : (p.period w).diagram.time = (h.scene n).time := by
  cases w <;> rfl

def split (w : Bool) (v : ℝ) (x : Cut) := p.division.pointSplit w p.level (v-t) x
def curve (w : Bool) (v : ℝ) (x : Cut) := (p.split w v x).x

abbrev Piece := Cut × Cut
def Short (I : Piece) := I.1.Before I.2 ∧ I.2.Before I.1.next

theorem order (w : Bool) {I : Piece} (hs : Short I) (v : ℝ) :
    (p.split w v I.1).Before (p.split w v I.2) ∧
    (p.split w v I.2).Before (p.split w v I.1).next ∧
    p.curve w v I.2 - p.curve w v I.1 ∈ Icc (0:ℝ) 1 :=
  PeriodicLift.strip (p.division.lifted_drop_slabs w p.level) _ hs.1 hs.2

theorem advance (w : Bool) (x : Cut) {v u : ℝ} (hv : t ≤ v) (lt : v < u)
    (hu : u ≤ p.finish) : p.curve w v x < p.curve w u x := by
  apply sub_pos.mp
  have gap := sub_lt_sub_right lt t
  exact (mul_pos s.chart.min_pos (sub_pos.mpr gap)).trans_le
    (p.division.pointSplit_movement w (h.anchor n) (h.chosen n) p.level x
      (sub_nonneg.mpr hv) gap.le (sub_le_iff_le_add'.mpr hu)).1

structure Partition (p : h.CutPair n e) (w : Bool) (x y : Cut) (E : Set ℝ) where
  grid : Grid t p.finish
  clock : LiveTransit.Clock (p.period w).diagram (p.period w).n grid
  clear : ∀ i < grid.size, ∀ z ∈ grid.cell i, z ∉ (h.slabPath n).events ∧ z ∉ E
  affine : ∀ i < grid.size, grid.cut i < grid.cut (i+1) →
    (∃ c v : ℝ, EqOn (fun z => p.curve w z x) (fun z => c + v*z)
      (Icc (grid.cut i) (grid.cut (i+1)))) ∧
    (∃ c v : ℝ, EqOn (fun z => p.curve w z y) (fun z => c + v*z)
      (Icc (grid.cut i) (grid.cut (i+1))))

def StripOrder (p : h.CutPair n e) (w : Bool) (x y : Cut) (I : Set ℝ) : Prop :=
  ∃ j : Fin p.division.grid.size, (∀ u ∈ I, u-t ∈ p.division.grid.cell j) ∧
    ∀ z ∈ ({x,y} : Set Cut), ∀ i ∈ (p.division.cell j).f.F.labels, ∀ k : ℤ,
      let q := fun u => (if w then (p.division.cell j).coord i (u-t)
                         else -(p.division.cell j).coord i (u-t)) + k
      (∀ u ∈ I, q u < p.curve w u z) ∨ (∀ u ∈ I, p.curve w u z < q u) ∨
        (∀ u ∈ I, p.curve w u z = q u)

end CutPair
end UnitRuns.Full

end PeriodicEuler
end
end
