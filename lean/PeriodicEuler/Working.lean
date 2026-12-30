-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RestartRun
public import PeriodicEuler.WindowSlicing

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace PeriodicEuler
open EntropySlice (Curves Diffuse BVChain augment lift)

/-- The measure and physical jump estimates refer to one solver and
a prescribed domain. The primitive and all approximate
states use the same box on which inverse speed is Lipschitz. -/
structure Working (G : Gas) (base : State) (F : RiemannSolver) (Ω : Set State) (c : ℝ) where
  box : MeasuredBox F base
  pressure : PressureChart G box
  covers : Ω ⊆ closedBall base box.radius
  C : ℝ
  B : ℝ
  J : ℝ
  M : ℝ
  D : ℝ
  laws : PhysicalTimes.Local G F Ω c C B J M D

variable {G : Gas} {base : State} {F : RiemannSolver} {U : Flow}
  {Ω : Set State} {p : Parameters} {x T : ℝ}

def GasSolver.working (m : GasSolver G base) {r c : ℝ} (hr : r ≤ m.frozenBox.radius)
    (eq : F = m.F) (dom : Ω = closedBall base r) (hc : c = m.c) :
    Working G base F Ω c := by
  subst F Ω c
  exact ⟨m.frozenBox.measured,m.frozenBox.chart,closedBall_subset_closedBall hr,
    m.C,m.B,m.J,m.M,m.D,m.estimates.restrict (zero_lt_one.trans_le m.one) isClosed_closedBall
      (closedBall_subset_closedBall (hr.trans m.frozenBox.inside))⟩

/-- Common indexing of the BV data and their subinterval restrictions.
Thermodynamic identities and admissibility are supplied separately by
the gas law and the weak equations. -/
structure Graphs (G : Gas) (U : Flow) (Ω : Set State) (x T : ℝ) where
  speed : ScalarField
  curves : Curves
  D : Diffuse
  slicing : PhysicalTimes.Slicing (augment G U) U curves speed D (x+T)
  range : D.range ⊆ lift G '' Ω
  subinterval : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∃ D' : Diffuse,
    D'.range ⊆ lift G '' Ω ∧ BVChain (augment G U) curves speed D' (x+s) (x+t)

def Graphs.window (g : Graphs G U Ω x T) (w : Working G base F Ω p.c) :
    WindowSlicing G F U Ω p x T :=
  ⟨w.C,w.B,w.J,w.M,w.D,w.laws,g.speed,g.curves,g.D,g.slicing,g.range,g.subinterval⟩

/-- The cap in the unit-step argument is allowed to be larger than
the one used for the repeated short steps. Here the distance to the
base state has already been controlled from the conserved means. -/
theorem LocalInput.restart_at {L : LineInput G base} {d A H δ s b l : ℝ}
    {q : Scheme L d A H} {u : Profile} {R : Set ℝ} (h : LocalInput q)
    (mx : MaximalFlow L u U R) (hu : Small base u δ) (hd : δ ≤ q.p.d₀)
    (hs : 0 ≤ s) (hv : RegularTime G U s) (close : ∀ x, dist (U s x) base ≤ q.p.R)
    (room : 3*b + (3*l + 2*b^2) ≤ q.p.R)
    (cap : WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b l s) :
    Small base (U s) L.smallRadius ∧ L.Patched (U s) (fun r => U (s+r)) := by
  have hR := q.p.initial.le.trans q.p.smallData
  have hJ : 1 ≤ 2*q.J+1 := by linarith [h.one]
  have le : b+l ≤ q.p.R := by linarith only [hR,room,sq_nonneg b]
  have hw := (add_le_add cap.1 cap.2).trans le
  let S := (h.profile mx hu hd).slices
  have size : VarLe (U s) ((2*q.J+1) * (soundMass (q.solver.W U) s + q.solver.K U s)) :=
    (S.slice s hs hv).size (zero_le_one.trans q.p.hD) S.positive q.cubic hw
      (S.vy s hs hv) (S.py s hs hv)
  have small : Small base (U s) L.smallRadius :=
    ⟨hv.1,fun x => (close x).trans ((le_mul_of_one_le_left hR hJ).trans q.localSize),
      size.weaken ((mul_le_mul_of_nonneg_left hw (zero_le_one.trans hJ)).trans q.localSize)⟩
  exact ⟨small,(mx.graph.restart ((mx.domain _).mp hv.1) small le_rfl).2⟩

end PeriodicEuler
end
end
