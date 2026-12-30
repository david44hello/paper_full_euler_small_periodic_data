-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GapTrace

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace PeriodicEuler
open Localize RunInput FrontConvergence

/-- The line input fixes a single family of standard local Riemann
problems. All comparisons in both uses of the algorithm share it. -/
structure LineModels {G : Gas} {base : State} (L : LineSolver G base) where
  models : LineFans L
  radius : ℝ
  cone : ℝ
  height : ℝ
  standard : FanReadout.Standard models radius cone height

variable {G : Gas} {base : State} {L : LineSolver G base}

/-- Physical row projections along a piecewise linear path. Only
the local laws and the motions appear. The height and speed bounds
for matching the line solution follow from the standard fan model. -/
structure PhysicalPath (fans : LineModels L) (r : OneStep.Run)
    (row : ℝ → Row) (s C ε : ℝ) where
  m : GasSolver G base
  coeff : FrozenFront.Box m
  region : Set State
  speed : ℝ
  δ : ℝ
  room : FanReadout.bound coeff fans.cone fans.height speed ≤ C
  sub : region ⊆ closedBall base (min fans.radius coeff.radius)
  tolerance : δ ≤ ε
  anchor : ∀ t ∈ Icc s (s+1), r.profile t 0 ∈ region
  small : ∀ t ∈ Icc s (s+1), C * r.sound t + r.contacts t + δ ≤ L.smallRadius
  history : FlightHistory.History r row C s (s+1)
  events : Finset ℝ
  special : ∀ t ∈ insert s (insert (s+1) events), t ∈ Icc s (s+1) →
    FanReadout.RowData fans.models region fans.cone speed δ r t (row t) ∧
      Function.Periodic (r.profile t) 1
  source : ∀ t ∈ Ioo s (s+1), t ∉ events → ∀ i,
    FanReadout.Source fans.models fans.cone speed δ ((row t).family i) ((row t).front i)
  states : ∀ t ∈ Ioo s (s+1), t ∉ events → ∀ i,
    ((row t).front i).left ∈ region ∧ ((row t).front i).right ∈ region
  lifts : ∀ t ∈ Ioo s (s+1), t ∉ events → ∀ i,
    ((row t).front i).x ∈ Ico (start L) (start L + 1)
  sound : ∀ t ∈ Ioo s (s+1), t ∉ events → ∑ i, ((row t).front i).sound = r.sound t
  contactMass : ∀ t ∈ Ioo s (s+1), t ∉ events → ∑ i, contact ((row t).front i) = r.contacts t
  extra : ∀ t ∈ Ioo s (s+1), t ∉ events → ∑ i, ((row t).front i).extra ≤ δ
  gaps : ∀ t ∈ Ioo s (s+1), t ∉ events →
    LocalFans.Ordinary (row t) (fun h => r.profile (t+h))

namespace PhysicalPath
variable {fans : LineModels L} {r : OneStep.Run} {row : ℝ → Row}
  {s C ε t : ℝ} (h : PhysicalPath fans r row s C ε)

theorem row_at (t : ℝ) (ht : t ∈ Icc s (s+1)) :
    FanReadout.RowData fans.models h.region fans.cone h.speed h.δ r t (row t) ∧
      Function.Periodic (r.profile t) 1 := by
  by_cases exc : t ∈ insert s (insert (s+1) h.events)
  · exact h.special t exc ht
  simp only [Finset.mem_insert,not_or] at exc
  have hi : t ∈ Ioo s (s+1) := ⟨ht.1.lt_of_ne (Ne.symm exc.1),ht.2.lt_of_ne exc.2.1⟩
  have no := exc.2.2
  have ord := h.gaps t hi no
  refine ⟨FanReadout.RowData.ofOrdinary ord (h.source t hi no) (h.states t hi no)
    (h.lifts t hi no) (h.sound t hi no) (h.contactMass t hi no) (h.extra t hi no),?_⟩
  simpa only [add_zero] using ord.periodic

theorem data (t : ℝ) (ht : t ∈ Icc s (s+1)) :
    FanReadout.RowData fans.models h.region fans.cone h.speed h.δ r t (row t) :=
  (h.row_at t ht).1

include h in
theorem periodic (t : ℝ) (ht : t ∈ Icc s (s+1)) : Function.Periodic (r.profile t) 1 :=
  (h.row_at t ht).2

def resolved : ResolvedPath L fans.models r row s C ε :=
  fans.standard.resolved h.coeff h.room h.sub h.data h.tolerance h.periodic h.anchor h.small
    h.history h.events h.gaps

include h in
theorem path : RunInput.Path L r row s C ε := h.resolved.path

include h in
theorem injective (ht : t ∈ Ioo s (s+1)) (avoid : t ∉ h.events) :
    Function.Injective (fun i => ((row t).front i).x) :=
  (h.gaps t ht avoid).distinct

theorem distinct (ht : t ∈ Ioo s (s+1)) (avoid : t ∉ h.events) :
    Function.Injective (fun i => (((row t).front i).x : Circle)) := by
  have rep (i : Fin (row t).m) :
      (AddCircle.equivIco (1:ℝ) (start L) (((row t).front i).x : Circle) : ℝ) = ((row t).front i).x :=
    AddCircle.equivIco_coe_of_mem ((h.data t (Ioo_subset_Icc_self ht)).lifts i)
  intro i j he
  apply h.injective ht avoid
  change ((row t).front i).x = ((row t).front j).x
  change (((row t).front i).x : Circle) = (((row t).front j).x : Circle) at he
  rw [← rep i,← rep j,he]

variable {F : RiemannSolver} {box : MeasuredBox F base} (law : PressureChart G box)

def Fits (law : PressureChart G box) : Prop :=
  h.region ⊆ closedBall base box.radius ∧ law.A * h.δ ≤ ε

theorem reading (fit : h.Fits law) (ht : t ∈ Ioo s (s+1)) (avoid : t ∉ h.events) :
    RowReading law r (row t) t (start L) C ε := by
  have he := Ioo_subset_Icc_self ht
  have d := h.data t he
  refine ⟨fun x => fit.1 (d.inside (h.periodic _ he) (h.anchor _ he) x),h.distinct ht avoid,
    fun i => ⟨fit.1 (d.states i).1,fit.1 (d.states i).2⟩,?_,h.δ,h.tolerance,fit.2,?_⟩
  · intro i
    exact (d.certify fans.standard h.coeff h.room h.sub i).physical
  exact d.represents fans.standard h.coeff h.room h.sub le_rfl

theorem ordinary (fit : h.Fits law) :
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) → RowReading law r (row t) t (start L) C ε := by
  have skip (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
  filter_upwards [skip s,skip (s+1),h.events.countable_toSet.ae_notMem volume]
    with t lo hi clear
  exact fun hmem => h.reading law fit ⟨hmem.1.lt_of_ne lo.symm,hmem.2.lt_of_ne hi⟩ clear

end PhysicalPath
end PeriodicEuler
end
end
