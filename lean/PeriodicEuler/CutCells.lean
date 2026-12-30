-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutPair

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace PeriodicEuler
open Width Localize
open Width.GridRegular (flow)
set_option autoImplicit false

namespace UnitRuns.Full.CutPair

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.CutPair n e) (w : Bool) {I : Piece}

/-- The physical width between the two sided cuts, in oriented coordinates. -/
def width (I : Piece) (v : ℝ) :=
  ∫ x in p.curve w v I.1..p.curve w v I.2, h.runWeight w n v x

private theorem finish_inside : p.finish ∈ Ioo t (t+1) := by
  let q := p.division
  have pos : 0 < q.date p.level := by
    have lt := q.date_strictAntiOn p.inside.le (le_refl q.grid.size) p.inside
    simpa only [Cycle.Driver.End.Division.date, Nat.sub_self, q.grid.first] using lt
  exact ⟨lt_add_of_pos_right t pos,
    add_lt_add_right ((q.point_date_mem p.level).2.trans_lt p.ordinary.1.2) t⟩

theorem width_bounds (hs : Short I) {v : ℝ} (hv : v ∈ Icc t p.finish) :
    p.curve w v I.2 - p.curve w v I.1 ≤ p.width w I v ∧
    p.width w I v ≤ (JointChoice.plan s).weight * (p.curve w v I.2 - p.curve w v I.1) := by
  have time : v ∈ Icc t (t+1) := ⟨hv.1, hv.2.trans p.finish_inside.2.le⟩
  have ord := sub_nonneg.mp (p.order w hs v).2.2.1
  have int : IntervalIntegrable (h.runWeight w n v) volume (p.curve w v I.1) (p.curve w v I.2) :=
    (h.slabRows n).integrable time s.weight w _ _
  constructor
  · calc
      _ = ∫ _x in p.curve w v I.1..p.curve w v I.2, (1 : ℝ) := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on ord intervalIntegrable_const int
        (fun x _ => (h.runWeight_bounds w n time x).1)
  calc
    _ ≤ ∫ _x in p.curve w v I.1..p.curve w v I.2, (JointChoice.plan s).weight :=
      intervalIntegral.integral_mono_on ord int intervalIntegrable_const
        (fun x _ => (h.runWeight_bounds w n time x).2.trans (le_max_left _ _))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The subflights are in physical order. After orientation their two
outer positions agree with the curves on each closed time cell. -/
structure Cells (p : h.CutPair n e) (w : Bool) (I : Piece) where
  cuts : Set ℝ
  partition : p.Partition w I.1 I.2 cuts
  flight : ℕ → Subflight
  atCuts : ℝ → WaveRow
  slot : ∀ i < partition.grid.size, partition.grid.cut i < partition.grid.cut (i+1) →
    GridRegular.Slot (h.slabPath n) w (flight i)
      (partition.grid.cut i) (partition.grid.cut (i+1))
  ends : ∀ i < partition.grid.size, partition.grid.cut i < partition.grid.cut (i+1) →
    ∀ v ∈ Icc (partition.grid.cut i) (partition.grid.cut (i+1)),
      let f := GridRegular.orient base w (flight i)
      p.curve w v I.1 = f.pos v 0 ∧ p.curve w v I.2 = f.pos v (f.n+1)

namespace Cells
variable {p w} (c : p.Cells w I)

def grid : FlightGrid t p.finish := ⟨c.partition.grid,c.flight,c.atCuts⟩

theorem onGrid : GridRegular.OnGrid (h.slabRows n) w c.grid :=
  GridRegular.OnGrid.ofPath p.finish_inside.1 (Icc_subset_Icc le_rfl p.finish_inside.2.le)
    (h.slabPath_box n) c.slot

theorem regular : (GridRegular.grid base w c.grid).Regular (h.slabFlight n)
    (flow base w (h.run n).profile) (p.width w I) := by
  apply c.onGrid.regular (h.slabCap n) h.size.chart
  intro i hi lt v hv
  obtain ⟨hl,hr⟩ := c.ends i hi lt v hv
  rw [width, hl, hr]
  cases w <;> rfl

private theorem movement (x : Backward.Cut) {i : ℕ} (hi : i < c.partition.grid.size) :
    let a := c.partition.grid.cut i
    let b := c.partition.grid.cut (i+1)
    p.curve w b x - p.curve w a x ∈ Icc (s.chart.cMin * (b-a)) (m.J * (b-a)) := by
  let g := c.partition.grid
  have lo := g.first.ge.trans (g.mono (Nat.zero_le i))
  have up := (g.mono hi).trans g.last.le
  have move := p.division.pointSplit_movement w (h.anchor n) (h.chosen n) p.level x
    (sub_nonneg.mpr lo) (sub_le_sub_right (g.step i) t) (sub_le_iff_le_add'.mpr up)
  rw [sub_sub_sub_cancel_right] at move
  exact move

/-- The split paths supply the speed bounds even at repeated grid cuts. -/
def edges (hs : Short I) : LiveTransit.Edges (GridRegular.grid base w c.grid)
    (h.slabFlight n) s.chart.cMin (p.period w).C where
  left v := p.curve w v I.1
  right v := p.curve w v I.2
  speed := s.chart.min_pos
  advance _ hi := by exact (c.movement I.1 hi).1
  forward i hi := by
    exact sub_nonneg.mp ((mul_nonneg s.chart.min_pos.le
      (sub_nonneg.mpr (c.partition.grid.step i))).trans (c.movement I.2 hi).1)
  upper i hi := by
    have bound : m.J ≤ s.scale.C :=
      (le_add_of_nonneg_left ((zero_le_one.trans m.one).trans s.scale.upper)).trans s.scale.relative
    exact (c.movement I.2 hi).2.trans
      (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr (c.partition.grid.step i)))
  short := (p.order w hs t).2.2.2
  ends i hi lt v he := c.ends i hi lt v (by
    rcases he with rfl | rfl
    · exact left_mem_Icc.mpr lt.le
    · exact right_mem_Icc.mpr lt.le)
  ceiling _ hi lt := (c.onGrid.laws (h.slabCap n) h.size.chart hi lt).2.1

def Reads (hs : Short I) : Prop :=
  c.partition.clock.Readout (P := GridRegular.grid base w c.grid)
    ((c.edges hs).strip c.regular c.onGrid.time) (p.period w).travel

def data {hs : Short I} (read : c.Reads hs) :
    LiveTransit.Data (p.period w) (flow base w (h.run n).profile) s.chart.cMin
      t p.finish (p.width w I) where
  grid := GridRegular.grid base w c.grid
  time := c.onGrid.time
  regular := c.regular
  clock := c.partition.clock
  edges := c.edges hs
  read := read

end Cells
end UnitRuns.Full.CutPair
end PeriodicEuler
end
end
