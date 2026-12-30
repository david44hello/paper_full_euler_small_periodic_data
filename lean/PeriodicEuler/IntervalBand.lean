-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ColumnBuild
public import PeriodicEuler.PoolSpeed
public import PeriodicEuler.PoolDisplacement

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace PeriodicEuler
namespace UnitRuns.Full.EndPoint
open Localize JointChoice
open Decay (Piece)
open FiniteStrips (Short Apart)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {line : LineInput G base}
    {fans : LineModels line.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k B : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {I J : Piece}

/-- The two edges in oriented space, with time measured from launch. -/
def L (I : Piece) (r : ℝ) := p.curve w (t+r) I.1

def R (I : Piece) (r : ℝ) := p.curve w (t+r) I.2

/-- The earlier forward time corresponds to the longer backward prefix. -/
theorem curve_movement (x : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ e-t) :
    p.curve w (t+v) x - p.curve w (t+u) x ∈
      Icc (s.chart.cMin * (v-u)) (s.chart.cMax * (v-u)) := by
  simp only [curve, PeriodicLift.curve, zero_add, sub_zero]
  rw [show v-u = (e-(t+u)) - (e-(t+v)) by ring]
  refine PeriodicLift.displacement (p.division.slabs w) _ _ ?_ (AssignedStrips.lo x)
    (by linarith only [hv]) (by linarith only [huv]) ?_
  · intro d hd q a b ha hab hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact (p.division.lifts i.rev w).chosen_movement (h.chosen n) (h.anchor n) q ha hab hb
  rw [p.duration w]
  exact sub_le_sub_left (le_add_of_nonneg_right hu) e

theorem L_movement (I : Piece) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ e-t) :
    p.L w I v - p.L w I u ∈ Icc (s.chart.cMin * (v-u)) (s.chart.cMax * (v-u)) :=
  p.curve_movement w I.1 hu huv hv

theorem R_movement (I : Piece) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ e-t) :
    p.R w I v - p.R w I u ∈ Icc (s.chart.cMin * (v-u)) (s.chart.cMax * (v-u)) :=
  p.curve_movement w I.2 hu huv hv

theorem interval_short (hi : Short I) (r : ℝ) : Short (p.L w I r, p.R w I r) := by
  have lift := p.lift w (t+r)
  refine ⟨lift.mono hi.1, (lift.mono hi.2).trans_eq ?_⟩
  simpa only [L, Int.cast_one] using lift.translate I.1 1

theorem L_le_R (hi : Short I) (r : ℝ) : p.L w I r ≤ p.R w I r :=
  (p.interval_short w hi r).1

/-- The weighted width dominates the separation even at cuts of the clock. -/
theorem R_sub_L_le_stripWidth (hi : Short I) {r : ℝ} (hr : r ∈ Icc 0 (e-t)) :
    p.R w I r - p.L w I r ≤ p.stripWidth w I := by
  have ht : t+r ∈ Icc t e := ⟨le_add_of_nonneg_right hr.1, le_sub_iff_add_le'.mp hr.2⟩
  have time : t+r ∈ Icc t (t+1) :=
    ⟨ht.1, ht.2.trans (h.slabPath_ordinary n p.ordinary).1.2.le⟩
  obtain ⟨a⟩ := p.actual_slots w I hi
  calc
    _ = ∫ _x in p.L w I r..p.R w I r, (1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    _ ≤ (p.baseRun w).D I (t+r) :=
      intervalIntegral.integral_mono_on (p.L_le_R w hi r) intervalIntegrable_const
        ((h.slabRows n).integrable time s.weight w _ _)
        (fun x _ => (h.runWeight_bounds w n time x).1)
    _ ≤ p.stripWidth w I := by
      rw [stripWidth, ← a.motion.Dstar_eq]
      exact a.motion.supD.1 ⟨_, ht, rfl⟩

/-- A short step sweeps strictly less than two periods. -/
theorem interval_span (hi : Short I) (ready : (plan s).ShortReady B b k)
    (near : e ∈ Ioo t (t+(plan s).θ B)) : p.R w I (e-t) - p.L w I 0 < 2 := by
  have move := (p.R_movement w I le_rfl (sub_nonneg.mpr near.1.le) le_rfl).2
  rw [sub_zero] at move
  have travel : s.chart.cMax * (e-t) < 1/4 := calc
    _ ≤ (plan s).speed * (e-t) :=
      mul_le_mul_of_nonneg_right (plan s).speeds.2.2 (sub_nonneg.mpr near.1.le)
    _ ≤ (plan s).speed * (plan s).θ B := mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.mpr near.2.le) (zero_le_one.trans (plan s).speed_one)
    _ < _ := ((plan s).time ready.threshold).2.2
  have width : p.R w I 0 ≤ p.L w I 0 + 1 := (p.interval_short w hi 0).2
  linarith only [move, travel, width]

/-- Every integer translate retains the ordering of the terminal intervals. -/
theorem interval_apart (apart : Apart I J) (r : ℝ) :
    Apart (p.L w I r, p.R w I r) (p.L w J r, p.R w J r) := by
  have lift := p.lift w (t+r)
  intro z
  rcases apart z with left | right
  · exact Or.inl ((lift.mono left).trans_eq (lift.translate _ _))
  exact Or.inr ((lift.translate _ _).symm.trans_le (lift.mono right))

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
