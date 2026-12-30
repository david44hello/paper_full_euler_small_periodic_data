-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagPlan

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight

namespace TagRows

variable {G : Gas} {base : State} {m : GasSolver G base}

/-- A single band works for every tuned launch on every controlled prefix.
The tuning costs at most half the nominal sound gap and fixes contacts. -/
theorem exists_band (A : Clock m) (v C : ℝ)
    (pos : 0 < v) (floor : v ≤ m.M⁻¹) (speed : m.J + v ≤ A.c)
    (mesh : A.ε ≤ v / 2) (limit : A.c + m.J + A.ε ≤ C) (cap : v ≤ m.J) :
    ∃ b : Band, b.v = v / 2 ∧ b.J = m.J + A.ε ∧
      b.J + b.v ≤ A.c ∧ A.c + b.J ≤ C ∧
      ∀ {n t x F s}, A.tracker.Prefix 1 n t x F s →
        A.radius x ≤ Mixed.radius A.D A.B → ∀ {w}, A.tracker.Tuned x F w →
          ∀ i ∈ F.labels, ∀ a, (x.entries i).kind = some a →
            w i ∈ Icc (b.lo a.1) (b.hi a.1) := by
  refine ⟨⟨v / 2, m.J + A.ε, half_pos pos, by linarith only [pos, cap, A.pos]⟩,
    rfl, rfl, ?_, ?_, ?_⟩
  · change m.J + A.ε + v / 2 ≤ A.c
    linarith only [mesh, speed]
  · exact (add_assoc A.c m.J A.ε).symm.le.trans limit
  intro n t x F s prev small w tune
  obtain ⟨_, row⟩ := (Clock.invariant prev).2.2
  have sub : closedBall base (A.radius x) ⊆ closedBall base A.D.d :=
    closedBall_subset_closedBall (small.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have inside : Inside (closedBall base A.D.d) F x.entries := fun i hi =>
    ⟨sub (Clock.inside_radius prev i hi).1, sub (Clock.inside_radius prev i hi).2⟩
  have sound (y) (hy : y ∈ closedBall base A.D.d) :
      G.soundSpeed y ∈ Icc v (A.c - v) :=
    ⟨floor.trans (FanReadout.sound_floor m (closedBall_subset_closedBall A.D.inside hy)),
      (A.D.bounds.sound y hy).2.trans (le_sub_iff_add_le.mpr speed)⟩
  rintro i hi ⟨k, σ⟩ kind
  obtain ⟨hl, hr⟩ := inside i hi
  have fits := (row.legal i hi).fits_nominal (A.D.bounds.strict _ hl _ hr) A.c
  have gap : (x.entries i).SpeedGap A.c v (nominal G A.c x.entries i) :=
    fits.speedGap pos (sound _ hl) (sound _ hr)
  have band := row.band inside A.D.bounds hi kind
  have diff : |w i - nominal G A.c x.entries i| < A.ε := tune.small i hi
  obtain ⟨lower, upper⟩ := abs_lt.mp diff
  cases k with
  | contact =>
    have fixed := (fixed_speeds tune hi).2 σ kind
    exact ⟨fixed.ge, fixed.le⟩
  | fast | slow =>
    simp only [Entry.SpeedGap, kind, LaunchSpeeds.Band, Band.lo, Band.hi, mem_Icc] at gap band ⊢
    constructor <;> linarith only [gap.2, band.1, band.2, lower, upper, mesh]

end TagRows
end Cycle
end PeriodicEuler
end
end
