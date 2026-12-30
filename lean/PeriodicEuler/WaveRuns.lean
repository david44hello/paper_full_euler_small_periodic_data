-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripSequence
public import PeriodicEuler.MeasuredSound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
namespace PeriodicEuler
open Localize FrontConvergence

variable {G : Gas} {base : State} {L : LineInput G base} {d A H : ℝ}
  {U : Flow} {q : Scheme L d A H} {w : Working G base q.solver q.p.domain q.p.c}
  {models : LineModels L.toLineSolver} {b k s t T : ℝ}

/-- Place the sound threshold inside the radius for the finite-step
construction. The smaller continuation radius need not be comparable. -/
def Scheme.room (q : Scheme L d A H) : Prop :=
  q.p.ρ ≤ OneStep.radius q.p.R q.p.c₁ (A^2*(2*q.J+1)) ∧ q.p.d₀ ≤ q.p.ρ

namespace Sound
def Capped (q : Scheme L d A H) (U : Flow) (b k T s : ℝ) :=
  s ∈ Icc 0 T ∧ WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b k s

/-- An application of the local line result at a selected start. -/
structure Ready (q : Scheme L d A H) (U : Flow)
    (w : Working G base q.solver q.p.domain q.p.c) (b k s : ℝ) : Prop where
  nonneg : 0 ≤ s
  close : ∀ x, dist (U s x) base ≤ q.p.R
  valid : ∀ t ∈ Icc s (s+1), RegularTime G U t
  scale : OneStep.Scale b k q.p.c₁
  small : 3*b + (3*k + 2*b^2) ≤ q.p.R
  cap : WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b k s
  input : Small base (U s) L.smallRadius
  patch : L.Patched (U s) (fun r => U (s+r))
  inside : ∀ t ∈ Icc s (s+1), ∀ x, U t x ∈ closedBall base w.box.radius
  simple : ∀ᵐ t : ℝ, t ∈ Icc s (s+1) → PhysicalTimes.Simple G q.solver (U t)

/-- Choose the same approximation for both orientations, before choosing
the end time. It is also used to supply the direct growth estimates. -/
abbrev Draw (q : Scheme L d A H) (U : Flow)
    (w : Working G base q.solver q.p.domain q.p.c) (models : LineModels L.toLineSolver) :=
  ∀ s : ℝ, 0 ≤ s → (∀ x, dist (U s x) base ≤ q.p.R) →
    (∀ t ∈ Icc s (s+1), RegularTime G U t) →
    ∀ b k : ℝ, OneStep.Scale b k q.p.c₁ → 3*b + (3*k + 2*b^2) ≤ q.p.R →
      WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b k s →
      RestartRun L.toLineSolver models w.pressure U s b k q.p.c₁

structure Formula (L : LineSolver G base) where
  K : ℝ
  nonneg : 0 ≤ K
  law : LineErrorFormula L K

def Ready.runs (h : Ready q U w b k s) (f : Formula L.toLineSolver)
    (r : Draw q U w models) :
    RunInput L.toLineSolver q.solver U (soundMass (q.solver.W U)) (q.solver.K U) s b k q.p.c₁ :=
  (r s h.nonneg h.close h.valid b k h.scale h.small h.cap).input f.law f.nonneg h.cap
    h.simple h.input h.patch h.valid h.inside

/-- A choice of front and strip diagrams on the selected rows. This
does not assume that a good subsequence exists. The same sequence of
row indices is used in both directions before individual refinements. -/
def Pairs (p : Coefficients) (r : Draw q U w models) (b k T : ℝ)
    (g : Graphs G U q.p.domain 0 T) :=
  ∀ (f : Formula L.toLineSolver) (ready : ∀ x, Capped q U b k T x → Ready q U w b k x),
    ∃ left right : Tracking, ∀ x, ∀ hx : Capped q U b k T x,
      PhysicalTimes.Ordinary G q.solver q.p.domain U g.speed x →
        ∀ᵐ y : ℝ, y ∈ Icc 0 T → ∀ hy : y ∈ Ioo x (x+1),
          PhysicalTimes.Ordinary G q.solver q.p.domain U g.speed y →
          ∀ pick : Nonempty (((ready x hx).runs f r).Selected y (Ioo_subset_Icc_self hy)),
            Nonempty (Sequence p left true pick.some) ∧ Nonempty (Sequence p right false pick.some)

theorem Pairs.measured {p : Coefficients} {r : Draw q U w models} {g : Graphs G U q.p.domain 0 T}
    (h : Pairs p r b k T g) (one : 1 ≤ p.L) (size : w.box.fits p.L)
    (room : w.pressure.room p.L)
    (f : Formula L.toLineSolver) (ready : ∀ x, Capped q U b k T x → Ready q U w b k x) :
    Nonempty (MeasuredTracking w p U b k T g) := by
  obtain ⟨l,z,frames⟩ := h f ready
  let good (x y : ℝ) := Capped q U b k T x →
    PhysicalTimes.Ordinary G q.solver q.p.domain U g.speed x →
    y ∈ Icc 0 T → y ∈ Ioo x (x+1) →
    PhysicalTimes.Ordinary G q.solver q.p.domain U g.speed y →
    l.SolverEdge p b k x y q.solver U true ∧ z.SolverEdge p b k x y q.solver U false
  have available (x : ℝ) : ∀ᵐ y : ℝ, good x y := by
    by_cases start : Capped q U b k T x
    · by_cases ord : PhysicalTimes.Ordinary G q.solver q.p.domain U g.speed x
      · have selected := ((ready x start).runs f r).selected start.2.1 start.2.2
        filter_upwards [selected,frames x start ord] with y select two
        intro _ _ hy hxy endPoint
        obtain ⟨⟨a⟩,⟨b'⟩⟩ := two hy hxy endPoint (select (Ioo_subset_Icc_self hxy))
        exact ⟨a.edge start.2.1 start.2.2 hxy.1 ord.simple,
          b'.edge start.2.1 start.2.2 hxy.1 ord.simple⟩
      exact Eventually.of_forall fun _ _ bad => (ord bad).elim
    exact Eventually.of_forall fun _ bad => (start bad).elim
  exact ⟨⟨fun _ _ => 0,fun _ _ => 0,good,available,one,size,room,fun _ _ =>
    ⟨l,z,fun _ _ hx cap ord _ hy hxy endpoint ok _ _ => ok ⟨hx,cap⟩ ord hy hxy endpoint⟩⟩⟩

end Sound
end PeriodicEuler
end
end
