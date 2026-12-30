-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace PeriodicEuler
open Localize JointChoice
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k B : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {good : ℝ → Prop} {I : Decay.Piece}

/-- The live labels of the acoustic strip give the charge inequality
on every subinterval of the physical clock. -/
theorem acoustic_charges (clear : ∀ x, good x → p.clear w x) (hi : tests good I) :
    (p.acoustic w good).HasCharges I t e := by
  let a := p.acousticStrips w good clear
  have read : (a.occ.record a.first.curve).Read (p.acoustic w good) t e (tests good) := by
    refine ⟨?_,a.net,a.variation,a.source⟩
    intro v hv j hj
    rw [a.occ.right]
    exact (a.links v hv j hj).same (p.division.lifted w) 0
  exact read.charges (h.slabPeriod n e w).control.layout hi

/-- The launch weight is at least one on the entire lifted slice. -/
theorem acoustic_initial_width (hi : tests good I) :
    let R := p.acoustic w good
    (R.slice I t).2 - (R.slice I t).1 ≤ R.D I t := by
  intro R
  have ht : t ∈ Icc t (t+1) := left_mem_Icc.mpr (lt_add_one _).le
  have order : (R.slice I t).1 ≤ (R.slice I t).2 := (p.lift w t).mono hi.1.1
  calc
    _ = ∫ _x in (R.slice I t).1..(R.slice I t).2, (1 : ℝ) := by
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    _ ≤ R.D I t := intervalIntegral.integral_mono_on order intervalIntegrable_const
      ((h.slabRows n).integrable ht s.weight w _ _) (fun x _ => (h.runWeight_bounds w n ht x).1)

/-- Short width for a spatial interval, with the actual launch mass,
the source of the same strip, and the sampling mesh of this drawing. -/
theorem acoustic_short_width (clear : ∀ x, good x → p.clear w x) (hi : tests good I)
    (ready : (plan s).Ready B b k) (near : e ∈ Ioo t (t+(plan s).θ B)) :
    let R := p.acoustic w good
    0 ≤ sSup (R.D I '' Icc t e) ∧
    sSup (R.D I '' Icc t e) ≤ (plan s).L * ((I.2-I.1) + (plan s).θ B *
      ((R.waves I t).mass .w + R.source I + h.mesh.η n)) := by
  intro R
  let a := p.acousticStrips w good clear
  let z := (a.cells I hi).data (a.transit I hi)
  have hd := sub_nonneg.mpr hi.1.1
  have tip : R.D I e ≤ (plan s).weight * (plan s).speed * (I.2-I.1) := by
    have endSlice : R.slice I e = I :=
      Prod.ext (p.terminal w I.1) (p.terminal w I.2)
    obtain ⟨bound,integrable⟩ := ((a.cells I hi).strip a.first.curve a.weight hi.1).weights
      (right_mem_Icc.mpr near.1.le)
    rw [FiniteStrips.Run.D,endSlice,FiniteStrips.width]
    calc
      _ ≤ ∫ _x in I.1..I.2, (plan s).weight :=
        intervalIntegral.integral_mono_on hi.1.1 (integrable _ _) intervalIntegrable_const
          (fun x _ => (le_abs_self _).trans ((bound x).2.trans (le_max_right _ _)))
      _ = (plan s).weight * (I.2-I.1) := by
        rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (plan s).weight_pos.le (plan s).speed_one) hd
  have slopes := s.slopes (h.slabCap n).unit (h.mesh.grid n).grid.positive.le
  rw [← h.slabFlight_eq n] at slopes
  rw [← z.run.Dstar_eq]
  refine ⟨z.run.D_nonneg, (plan s).live_width ready.basic z (le_max_left _ _) rfl rfl
    slopes.2 (h.slabPath_mesh n).le (sub_le_iff_le_add'.mpr near.2.le) hd tip ?_⟩
  have waves : R.waves I = z.run.waves :=
    p.measured_read w (good := good) (fun J hj => (p.actual_slots w J hj.1).some) I hi
  have charge := p.acoustic_charges w clear hi
  intro v hv
  change (z.run.waves v).mass .w ≤ _
  rw [← waves]
  rcases hv.1.eq_or_lt with eq | lt
  · rw [← eq]
    exact le_add_of_nonneg_right ((abs_nonneg _).trans (charge t e le_rfl near.1 le_rfl).1)
  exact (charge t v le_rfl lt hv.2).2

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
