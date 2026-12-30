-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SelectedWindow
public import PeriodicEuler.SlabMiddle
public import PeriodicEuler.SlabRegular
public import PeriodicEuler.SlabUnique

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint
open FiniteStrips (Run Ends Short)
open Width.LiveTransit (Data integrated)
open Width.GridRegular (flow)
open Sound (Tracking Frame Slabs)

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop) {R : Run}

def tests (I : Decay.Piece) := Short I ∧ Ends good I

theorem launch : (p.division.initialCell p.ordinary.1.1).InitialRow p.row :=
  (p.division.initialCell p.ordinary.1.1).initial_row.choose_spec

theorem accuracy (h : Full s U t b k) (n : ℕ) :
    StripSampling.coeff h.mesh * h.mesh.η n ≤ s.coeff.C * h.tolerance n := by
  have small := h.size.grid.trans s.scale.small.le_one
  have le : b+k ≤ 1 := by linarith only [small,h.size.scale.pos,h.size.scale.nonneg,sq_nonneg b]
  exact mul_le_mul (s.initial h.mesh h.coeff ((add_le_add h.cap.1 h.cap.2).trans le))
    (h.mesh_lt_tolerance n).le (h.mesh.grid n).grid.positive.le
    (s.coeff.lower.le.trans s.coeff.upper)

/-- The observations at the launch have the same integer offsets as
the physical fronts. Crossing tests need only be made at this row. -/
structure First (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop) (R : Run) where
  label : Fin p.row.length ↪ ℕ
  curve : R.curve = p.curve w
  jump : R.jump = InitialBoundary.sites w p.row
  sample : R = R.withSampling h.mesh n (h.mesh.η n) w
  side : ∀ i, R.right t (label i) = PeriodicLift.canonical (p.division.slabs w) 0
    (p.division.initialNetAnchor p.ordinary.1.1 w p.row i)
  observed : ∀ I, tests good I →
    R.waves I t = InitialBoundary.readout w p.row (fun i => label i ∈ R.fronts I t)

variable {p w good}

def First.start (a : First p w good R) (clear : ∀ x, good x → p.clear w x)
    (T : Tracking) (ok : T.good t e = good) (eq : T.exact t = StripSampling.exactData h.mesh w) :
    Frame.Start m.F (U t) w (T.pair s.coeff b k t e) 0 (h.tolerance n) R := by
  have curve : R.curve t = p.division.curve w t t := by
    rw [a.curve,Cycle.Driver.End.Division.curve,add_sub_cancel]
    rfl
  refine ⟨G,base,m,rfl,h.mesh,n,h.mesh.η n,(h.mesh.grid n).grid.positive,
    accuracy h n,fun I _ => congrFun eq I,a.sample,p.row,_,_,_,_,p.launch.first,
    p.launch.launch,?_,a.jump.ge,?_⟩
  · change InitialBoundary.IndexedIncidence w p.row (p.division.initialCell p.ordinary.1.1).f.v
      R t (T.good t e)
    rw [ok]
    exact p.division.initialIndexedIncidence p.ordinary.1.1 w p.launch
      (fun x hx => (clear x hx).2) a.label.injective curve a.side (fun I hi hg => a.observed I ⟨hi,hg⟩)
  rw [a.jump]
  exact InitialBoundary.sites_subset_sampleSet p.launch.first w

end UnitRuns.Full.EndPoint

open PrefixLink.CrossingGeometry
namespace InitialBoundary
open LaunchSpeeds (Front stage)

def principal (s : List Front) := Finset.univ.filter
  (fun i : Fin s.length => (s.get i).wave.1 ≠ Family.contact)

theorem principal_roster (s : List Front) :
    (principal s).val.map (fun i => (s.get i).wave.2) =
      roster (stage s .fast) + roster (stage s .slow) := by
  have aux (l : List Front) :
      ((l.filter (fun f => decide (f.wave.1 ≠ Family.contact))).map (fun f => f.wave.2) :
        Multiset ℝ) = roster (stage l .fast) + roster (stage l .slow) := by
    induction l with
    | nil => simp [stage,roster]
    | cons f l ih =>
      have hs (a : Family) : roster (stage (f::l) a) =
          (if f.wave.1 = a then {f.wave.2} else 0) + roster (stage l a) := by
        by_cases he : f.wave.1 = a <;> simp [stage,roster,he]
      have cons (x : ℝ) (a : List ℝ) : (↑(x :: a) : Multiset ℝ) = x ::ₘ (↑a : Multiset ℝ) := rfl
      rw [hs,hs]
      cases hf : f.wave.1 <;> simp only [hf,List.filter_cons,decide_true,decide_false,
        ne_eq,not_false_eq_true,not_true_eq_false,reduceCtorEq,ite_true,ite_false,
        List.map_cons,cons,ih] <;> simp
  rw [← aux s,principal,Finset.filter_val]
  have eq : (Finset.univ.val : Multiset (Fin s.length)) = ↑(List.finRange s.length) := by
    have nd : (↑(List.finRange s.length) : Multiset (Fin s.length)).Nodup := List.nodup_finRange _
    apply (Multiset.Nodup.ext Finset.univ.nodup nd).mpr
    simp
  rw [eq,Multiset.filter_coe,Multiset.map_coe]
  have change := congrArg (fun l : List Front => ((l.filter (fun f => decide (f.wave.1 ≠ Family.contact))).map (fun f => f.wave.2) : Multiset ℝ)) (List.ofFn_get s)
  simpa only [List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def] using change

variable {R : FiniteStrips.Run} {s : List Front} {w : Bool} {t : ℝ}
    {good : ℝ → Prop}

/-- Account for both families at the initial boundary using the
actual injection of launch labels, even for split rarefactions. -/
def launch_section (w : Bool) (label : Fin s.length ↪ ℕ)
    (obs : ∀ I, UnitRuns.Full.EndPoint.tests good I →
      R.waves I t = readout w s (fun i => label i ∈ R.fronts I t)) :
    StripIncidence.Section R t (roster (stage s .fast) + roster (stage s .slow))
      (UnitRuns.Full.EndPoint.tests good) where
  live := (principal s).map label
  σ := Function.extend label (fun i => (s.get i).wave.2) (fun _ => 0)
  row := by
    rw [Finset.map_val,Multiset.map_map,← principal_roster]
    exact Multiset.map_congr rfl fun i _ => label.injective.extend_apply _ _ _
  amount I hi := by
    rw [obs I hi,Finset.sum_filter,Finset.sum_map,principal,Finset.sum_filter]
    rw [FiniteStrips.Waves.V]
    simp only [readout,amount,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [term, List.get_eq_getElem]
    cases w <;> cases ha : s[i.val].wave.1 <;>
      simp [StripSampling.family,label.injective.extend_apply]

end InitialBoundary

namespace UnitRuns.Full.EndPoint.First
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.EndPoint n e} {w : Bool} {good : ℝ → Prop} {R : FiniteStrips.Run}

def sectionAtStart (a : First p w good R) :
    StripIncidence.Section R t ((h.slabPeriod n e w).diagram.history.sounds 0) (tests good) := by
  have eq : (h.slabPeriod n e w).diagram.history.sounds 0 =
      roster (LaunchSpeeds.stage p.row .fast) + roster (LaunchSpeeds.stage p.row .slow) := by
    rw [p.launch.first.stage,p.launch.first.stage,h.slabPeriod_diagram,Diagram.history]
    have init : (h.scene n).stage 0 = h.mesh.initialStage n (h.mesh.η n) :=
      (h.driver n).endState.tracks.start
    cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true,Diagram.mirror_roster,
      Diagram.truncate_stage,Family.mirror,init]
    exact add_comm _ _
  rw [eq]
  exact InitialBoundary.launch_section w a.label a.observed

end UnitRuns.Full.EndPoint.First

end PeriodicEuler
end
end
