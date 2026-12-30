-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortLabel
public import PeriodicEuler.WallProvides

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice SelectedFrames
set_option autoImplicit false
namespace UnitRuns.Full
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ}
    {h : Full s U t b k} {ready : (plan s).ShortReady B b k}

namespace ShortLabel
open Cycle.Driver.End
variable (o : h.Observation ready n) {J : Finset (h.ShortLabel ready n)}

def direction (i : (h.ShortLabel ready n)) : Bool := by
  cases i with
  | interval _ w _ | competitor _ w _ _ => exact w

/-- Only labels for this particular observation can be read as competitors.
The reversed dates on the other labels fail the order condition. -/
def shape (i : (h.ShortLabel ready n)) : Compete.End := by
  cases i with
  | interval => exact ⟨0,1,0⟩
  | competitor p _ E _ => exact if p = o then E else ⟨0,1,0⟩

theorem shape_of (w : Bool) (E : Compete.End) (ok : o.frame.Valid w E) :
    shape o (competitor o w E ok) = E := by
  change (if o = o then E else _) = _
  rw [ite_eq_left rfl]

theorem active (w : Bool) (i : (h.ShortLabel ready n)) (fam : direction i = w)
    (good : (shape o i).Good (o.frame.mesh w) 0) :
    o.frame.Valid w (shape o i) ∧ (readings h ready n).D i = o.frame.width w (shape o i) ∧
      (readings h ready n).V i = o.frame.initial w (shape o i) ∧ (readings h ready n).S i = o.frame.source w (shape o i) := by
  have ord := good.order
  cases i with
  | interval => exact (zero_lt_one.not_ge (show (1:ℝ) ≤ 0 from ord)).elim
  | competitor p f E ok =>
    by_cases hp : p = o
    · subst p
      change f = w at fam
      subst f
      rw [shape_of]
      exact ⟨ok,rfl,rfl,rfl⟩
    change (if p = o then E else (⟨0,1,0⟩ : Compete.End)).a ≤
      (if p = o then E else (⟨0,1,0⟩ : Compete.End)).b at ord
    rw [ite_eq_right hp] at ord
    exact (zero_lt_one.not_ge (show (1:ℝ) ≤ 0 from ord)).elim

def tag : (h.ShortLabel ready n) := interval o true (0,0)

abbrev comparisonScene (g : SourceSplit.Survey (h.scene n) o.frame.n s.chart.cMin (run h ready n) J) : Compete.Scene
    (g.window ((h.driver n).endState.prefix_layout t (o.e-t)) (tag o)
      (2*b) (2*k+b^2) s.scale.C (plan s).duration) :=
  PoolFrame.scene (ι := (h.ShortLabel ready n)) (v := (run h ready n)) (J := J) (c := s.chart.cMin) o.frame
    (fun i => direction i) (shape o) g (tag o) (2*b) (2*k+b^2) s.scale.C (plan s).duration

/-- In the comparison diagram every separated set of reading labels
has a survey and a joint allocation, even below the density threshold. -/
theorem accepts (g : SourceSplit.Survey (h.scene n) o.frame.n s.chart.cMin (run h ready n) J) : (comparisonScene o g).Accepts (run h ready n) := by
  intro w I read sep
  have each (i : (h.ShortLabel ready n)) (hi : i ∈ I) := active o w i (read i hi).family (read i hi).good
  have apart : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ k r : ℤ,
      Compete.End.Apart (o.frame.mesh w) w (shape o i) (shape o l) k r :=
    fun i hi l hl ne k r => sep i hi l hl k r (fun eq => ne (congrArg Prod.fst eq))
  refine ⟨⟨o,⟨o.frame.survey w (h.chosen n) (readings h ready n) I (shape o) (fun i hi => (each i hi).1)
    apart (fun i hi => (each i hi).2.1) (fun i hi => (each i hi).2.2.2)⟩⟩,?_⟩
  exact o.frame.wallSections w (readings h ready n) rfl I (shape o) (fun i hi => (each i hi).1)
    apart (fun i hi => (each i hi).2.1) (fun i hi => (each i hi).2.2.1)

theorem provides (g : SourceSplit.Survey (h.scene n) o.frame.n s.chart.cMin (run h ready n) J) : Division.Provides (comparisonScene o g) (run h ready n) := by
  refine o.frame.provides direction (shape o) g (tag o) _ _ _ _ (accepts o g) ?_
  intro w E valid
  let r := competitor o w E valid
  have eq : shape o r = E := shape_of o w E valid
  refine ⟨r,eq,o.frame.reads w direction (shape o) g (tag o) _ _ _ _ (r := r) rfl ?_ ?_ ?_ ?_⟩
  · rwa [eq]
  all_goals rw [eq]; rfl

def compare (g : SourceSplit.Survey (h.scene n) o.frame.n s.chart.cMin (run h ready n) J) : h.Comparison n (run h ready n) J where
  b' := o.e-t
  endTime := o.p.ordinary
  q := o.p.division
  mesh := o.frame.mesh
  speed _ := rfl
  family := direction
  shape := shape o
  survey := g
  fallback := tag o
  provide := provides o g

def data (h : Full s U t b k) (ready : (plan s).ShortReady B b k) (n : ℕ) :
    h.FamilyData ready n where
  ι := h.ShortLabel ready n
  run := run h ready n
  same := rfl
  compare J hj := by
    have joint : Joint h ready n J := hj
    obtain ⟨o,⟨g⟩⟩ := joint.1
    exact ⟨compare o (g.reuse (Joint h ready n) (empty h ready n) (linear h ready n))⟩
  allocate := allocate h ready n false

end ShortLabel
end UnitRuns.Full

end PeriodicEuler
end
end
