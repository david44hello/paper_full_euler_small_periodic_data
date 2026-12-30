-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SelectedFrames
public import PeriodicEuler.SlabSchedule

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
set_option autoImplicit false

namespace SelectedFrames
open JointChoice UnitRuns
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {F : RiemannSolver} {t e b k c : ℝ} {P : ℝ → Prop}

/-- A physical choice at each permitted restart, before choosing the
observation or the spatial cuts. -/
structure Starts (s : SoundChoice m fans) (U : Flow) (F : RiemannSolver) (b k c : ℝ)
    (P : ℝ → Prop) where
  d : ∀ t, P t → RunInput L.toLineSolver F U (soundMass (F.W U)) (F.K U) t b k c
  data : ∀ t (ht : P t), Retained s U t b k (d t ht).R (d t ht).row (d t ht).C

namespace Starts
variable (a : Starts s U F b k c P)

structure Valid (t e : ℝ) : Prop where
  start : P t
  inside : e ∈ Icc t (t+1)
  selected : Nonempty ((a.d t start).Selected e inside)
  stop : ∀ n, Nonempty ((a.data t start).full.EndPoint n e)

def pair (t e : ℝ) (h : a.Valid t e) : Pair s U F b k t e :=
  ⟨_,_,_,a.d t h.start,a.data t h.start,h.inside,h.selected.some,fun n => (h.stop n).some⟩

theorem available (ht : P t) :
    ∀ᵐ e : ℝ, ∀ he : e ∈ Icc t (t+1),
      Nonempty ((a.d t ht).Selected e he) → a.Valid t e := by
  filter_upwards [(a.data t ht).full.endpoints] with e he
  exact fun h pick => ⟨ht,h,pick,he h⟩

/-- The proof identifying the selected pair does not choose a second
subsequence. Two proofs of nonemptiness yield the same selection. -/
theorem sequences (eq : F = m.F)
    (read : ∀ t e, ∀ ok : a.Valid t e, ∀ w n, Nonempty ((a.pair t e ok).Section w n)) :
    ∃ r : Bool → Sound.Tracking, ∀ t (ht : P t), ∀ᵐ e : ℝ, ∀ he : e ∈ Icc t (t+1),
      ∀ pick : Nonempty ((a.d t ht).Selected e he), ∀ w,
        Nonempty (Sound.Sequence s.coeff (r w) w pick.some) := by
  let sec := fun t e ok w n => (read t e ok w n).some
  refine ⟨tracking a.pair sec,?_⟩
  intro t ht
  filter_upwards [a.available ht] with e he
  intro inside pick w
  exact ⟨(agrees a.pair sec (he inside pick) w).sequence eq⟩

end Starts

/-- The outstanding short flight construction for the acoustic
comparison. In particular the good points already avoid every
ordinary terminal front of every mesh. -/
def Frames (s : SoundChoice m fans) : Prop :=
  ∀ {U : Flow} {t e b k : ℝ} (h : Full s U t b k) (n : ℕ) (p : h.EndPoint n e)
    (w : Bool) (good : ℝ → Prop), (∀ x, good x → p.clear w x) →
      Nonempty (Reading p w good)

theorem pairs {d A H T : ℝ} {q : Scheme L d A H}
    {work : Working G base q.solver q.p.domain q.p.c}
    (track : SelectedDraw s q U work) (eq : q.solver = m.F) (frame : Frames s)
    (g : Graphs G U q.p.domain 0 T) :
    Sound.Pairs s.coeff track.draw b k T g := by
  intro f ready
  let a : Starts s U q.solver b k q.p.c₁ (Sound.Capped q U b k T) :=
    ⟨fun x hx => (ready x hx).runs f track.draw,
      fun x hx => (track.retain (ready x hx) f).some⟩
  obtain ⟨r,hr⟩ := a.sequences eq (fun x y ok w n =>
    frame _ _ _ w _ (fun _ good => good.2 w _))
  refine ⟨r true,r false,?_⟩
  intro x hx _
  filter_upwards [hr x hx] with y hy
  intro _ hxy _ pick
  exact ⟨hy (Ioo_subset_Icc_self hxy) pick true,hy (Ioo_subset_Icc_self hxy) pick false⟩

end SelectedFrames

end PeriodicEuler
end
end
