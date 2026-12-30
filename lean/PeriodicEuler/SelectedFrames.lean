-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabClock
public import PeriodicEuler.WeightSequence
public import PeriodicEuler.FullDraw
public import PeriodicEuler.SlabInitialNet

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open scoped Topology
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ} (p : h.EndPoint n e)

def row := (p.division.initialCell p.ordinary.1.1).initial_row.choose

def clear (w : Bool) (x : ℝ) :=
  h.offFronts e w x ∧ p.division.initialGood w p.row x

theorem clear_ae (w : Bool) : ∀ᵐ x : ℝ, p.clear w x :=
  (h.offFronts_ae e w).and (p.division.ae_initialGood w p.row)

end UnitRuns.Full.EndPoint

namespace SelectedFrames
open FiniteStrips (Run Short Ends)
open Sound (Tracking Frame)
open UnitRuns (Full)
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {F : RiemannSolver} {A K : ℝ → ℝ} {t e b k c : ℝ} {w : Bool}

def exactAt (F : RiemannSolver) (u : Profile) (w : Bool) (I : Decay.Piece) :
    FiniteStrips.Waves :=
  if h : ∃ B D, F.OnProfile u B D then
    ArcTransfer.waves (Sampling.packet h.choose_spec.choose_spec) w (Sound.SliceLink.arc w I)
  else ⟨0,fun _ => 0⟩

theorem exact_eq {u : Profile} {a k B C : ℝ} (h : RunInput.Exact F u a k B C) (w : Bool)
    (I : Decay.Piece) : exactAt F u w I = ArcTransfer.exactWaves h w I := by
  rw [exactAt,dite_eq_left (show ∃ B D, F.OnProfile u B D from ⟨_,_,h.profile⟩)]
  rfl

theorem mesh_eq {u : Profile} (p : Sampling.Plan F u) (w : Bool) :
    exactAt F u w = StripSampling.exactData p w := by
  funext I
  rw [exactAt,dite_eq_left (show ∃ B D, F.OnProfile u B D from ⟨_,_,p.exact⟩)]
  rfl

/-- All finite data of a single pair of times, prior to taking
subsequences. A frame for one tolerance reads only its own drawing. -/
structure Reading {h : Full s U t b k} {n : ℕ} (p : h.EndPoint n e) (w : Bool)
    (good : ℝ → Prop) where
  run : Run
  curve : run.curve = p.curve w
  weight : ∀ v ∈ Icc t e, run.weight v = h.runWeight w n v
  read : ∀ I, Short I → Ends good I →
    run.waves I e = ArcTransfer.rowWaves (h.rows n e) w I
  frame : ∀ T : Tracking, T.good t e = good →
    Frame s.coeff b k (T.pair s.coeff b k t e) 0 (h.tolerance n) run
  sample : ∀ T : Tracking, T.good t e = good → T.exact t = StripSampling.exactData h.mesh w →
    Frame.Start m.F (U t) w (T.pair s.coeff b k t e) 0 (h.tolerance n) run

structure Pair (s : SoundChoice m fans) (U : Flow) (F : RiemannSolver) (b k t e : ℝ) where
  A : ℝ → ℝ
  K : ℝ → ℝ
  c : ℝ
  d : RunInput L.toLineSolver F U A K t b k c
  retained : JointChoice.Retained s U t b k d.R d.row d.C
  inside : e ∈ Icc t (t+1)
  z : d.Selected e inside
  point : ∀ n, retained.full.EndPoint n e

namespace Pair

variable (p : Pair s U F b k t e)
abbrev full := p.retained.full
def ends (x : ℝ) := p.full.goodAt p.z x ∧ ∀ w n, (p.point n).clear w x

theorem full_ends : ∀ᵐ x : ℝ, p.ends x :=
  (p.full.goodAt_ae p.z).and (ae_all_iff.mpr fun w => ae_all_iff.mpr fun n =>
    (p.point n).clear_ae w)
abbrev eps := p.full.selectedTolerance p.z id
abbrev Section (w : Bool) (n : ℕ) := Reading (p.point (p.z.index n)) w p.ends

theorem injective : Function.Injective p.eps :=
  p.full.tolerance_anti.injective.comp p.z.increasing.injective

def run (sec : ∀ n, p.Section w n) (ε : ℝ) : Run :=
  (sec (Function.invFun p.eps ε)).run

theorem run_eq (sec : ∀ n, p.Section w n) (n : ℕ) :
    p.run sec (p.eps n) = (sec n).run := by
  rw [run,Function.leftInverse_invFun p.injective]

structure Agrees (sec : ∀ n, p.Section w n) (T : Tracking) : Prop where
  mesh : T.mesh t e = range p.eps
  initial : ∀ᵐ x : ℝ, T.initial t x
  good : T.good t e = p.ends
  exact : ∀ v, T.exact v = exactAt F (U v) w
  weight : ∀ v, T.weight v = RunInput.view s.weight w (U v)
  drawing : ∀ n, T.run t e (p.eps n) = (sec n).run

variable {p} {sec : ∀ n, p.Section w n} {T : Tracking}

def Agrees.frame (h : p.Agrees sec T) (n : ℕ) :
    Frame s.coeff b k (T.pair s.coeff b k t e) 0 (p.eps n) (T.run t e (p.eps n)) := by
  rw [h.drawing n]
  exact (sec n).frame T h.good

def Agrees.sample (h : p.Agrees sec T) (eq : F = m.F) (n : ℕ) :
    Frame.Start F (U t) w (T.pair s.coeff b k t e) 0 (p.eps n) (T.run t e (p.eps n)) := by
  subst F
  rw [h.drawing n]
  exact (sec n).sample T h.good ((h.exact t).trans (mesh_eq p.full.mesh w))

/-- Both orientations use the supplied signed selection. The inverse
tolerance lookup is exact, including when the original mesh repeats. -/
def Agrees.sequence (h : p.Agrees sec T) (eq : F = m.F) :
    Sound.Sequence s.coeff T w p.z := by
  refine p.full.weightSequence p.z p.retained.run p.retained.row p.retained.cost w T id
    tendsto_id h.mesh h.frame (h.sample eq) h.initial h.good p.full_ends (fun _ hx => hx.1) ?_ ?_ ?_ ?_
  · intro I
    rw [h.exact,exact_eq (p.d.exactSlice e p.inside)]
  · intro I hi he
    exact Eventually.of_forall fun n => by
      rw [h.drawing n]
      exact (sec n).read I hi he
  · intro v _ x
    rw [h.weight]
    rfl
  intro n v hv x
  rw [h.drawing n,(sec n).weight v hv]
  rfl

end Pair

/-- A total tracking function. Only eligible pairs use the drawing.
Outside those pairs the mesh is empty and no readout is required. -/
def unused : Run :=
  ⟨fun _ x => x,fun _ _ _ => False,fun _ _ => 1,fun _ _ => ⟨0,fun _ => 0⟩,
   fun _ _ => 0,fun _ => 0,∅,∅,fun _ => ⟨0,fun _ => 0⟩,fun _ => 0⟩

variable {P : ℝ → ℝ → Prop}
    (pairs : ∀ t e, P t e → Pair s U F b k t e)
    (sec : ∀ t e, ∀ valid : P t e, ∀ w n, (pairs t e valid).Section w n)

def tracking (w : Bool) : Tracking where
  initial _ _ := True
  good t e := if ok : P t e then (pairs t e ok).ends else fun _ => False
  exact v := exactAt F (U v) w
  weight v := RunInput.view s.weight w (U v)
  mesh t e := if ok : P t e then range (pairs t e ok).eps else ∅
  run t e := if ok : P t e then (pairs t e ok).run (sec t e ok w) else fun _ => unused

theorem agrees (ok : P t e) (w : Bool) :
    (pairs t e ok).Agrees (sec t e ok w) (tracking pairs sec w) := by
  refine ⟨dite_eq_left ok,Eventually.of_forall fun _ => trivial,dite_eq_left ok,
    fun _ => rfl,fun _ => rfl,?_⟩
  intro n
  simp only [tracking,dite_eq_left ok,Pair.run_eq]

end SelectedFrames

end PeriodicEuler
end
end
