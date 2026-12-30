-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LiveTransit
public import PeriodicEuler.StripIncidence
public import PeriodicEuler.BoundaryOffset
public import PeriodicEuler.PeriodicLift
public import PeriodicEuler.BinaryChoice

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
namespace PeriodicEuler
namespace Sound
open Width.LiveTransit
open FiniteStrips (Model Run Ends Short Clear Lift Upper)
open Decay (Piece)

/-- Geometric incidences on the covering line, with one observation
per front lifetime. Each site identifies the adjacent free flights
and each live occurrence is connected back to its anchor. -/
structure Slabs (d : PrefixLink.CrossingGeometry.Diagram) (n : ℕ) (a b : ℝ)
    (R : Run) where
  slabs : List Backward.Slab
  length : Backward.elapsed slabs = b-a
  L : ℝ
  H : ℝ
  M : ℝ
  lifted : Backward.Lifted slabs (AssignedStrips.lo 0) L H M
  origin : ℝ
  curve : R.curve = PeriodicLift.curve slabs origin b
  anchors : ℕ → PeriodicLift.Anchor
  row : ℝ → ℕ → PeriodicLift.Anchor
  right : R.right = PeriodicLift.right slabs origin row
  live : ℕ → Finset ℕ
  sites : PeriodicLift.Sites slabs live anchors n
  ε : ℝ
  positive : 0 < ε
  output : ∀ i < n, d.output i (d.primary i) = UnitInteractions.front (d.event i).u ∧
    d.output i (d.secondary i) = InitialFans.outgoing ε |(d.event i).z| (d.event i).v
  σ : ℕ → ℝ
  arrives : ∀ i < n, ((live i \ live (i+1)).val.map σ) = d.input i .fast
  leaves : ∀ i < n, ((live (i+1) \ live i).val.map σ) = d.output i .fast

namespace Slabs
variable {d : PrefixLink.CrossingGeometry.Diagram} {n : ℕ} {a b : ℝ}
  {R : Run} (s : Slabs d n a b R)

def events (labels : ∀ i < n, d.Labels i) : StripIncidence.Record d n :=
  PeriodicLift.record s.lifted s.sites s.origin .fast (.inl rfl) s.ε s.positive
    labels s.output s.σ s.arrives s.leaves

include s in
theorem order (t : ℝ) : Lift (R.curve t) := by
  rw [s.curve]; exact PeriodicLift.lift s.lifted _ _ _

include s in
theorem side (t : ℝ) (f : ℕ) : Antitone (R.right t f) := by
  rw [s.right]; exact PeriodicLift.right_mono s.lifted _ _ _ _

include s in
theorem terminal (x : ℝ) : R.curve b x = x := by
  rw [s.curve]; exact PeriodicLift.terminal _ _ _ _

end Slabs

/-- One orientation on a closed short strip. The observed wave
sums, flights, times, interaction sites and the two endpoint sections
are taken from one diagram. The interval tests do not enter its
periodic speed, contact or mass bounds. -/
structure Frame (p : Coefficients) (b k : ℝ) (X : Model) (i : ℕ) (e : ℝ) (R : Run) where
  flight : Width.FlightBounds
  period : Period flight
  profile : Flow
  floor : ℝ
  sound : flight.A = 2*b
  contact : period.K = 2*k + b^2
  solver : period.C = p.solver
  lower : X.c ≤ flight.c
  upper : flight.C ≤ X.C
  amount : flight.A ≤ X.A
  mesh : flight.ε ≤ e
  budget : 2 * ((copies period.C : ℝ) * 2) / floor * (period.K + X.A ^ 2) ≤ X.ρ * X.κ
  time : X.T i < X.T (i+1)
  family : FamilyData period profile floor X i R
  aligned : R = integrated family
  slabs : Slabs period.diagram period.n (X.T i) (X.T (i+1)) R
  links : ∀ t ∈ Icc (X.T i) (X.T (i+1)),
    ∀ j ∈ slabs.live ((slabs.events period.control.labels).stage (X.T i) (X.T (i+1)) t),
      PeriodicLift.Link slabs.slabs (slabs.row t j) (slabs.anchors j)
  net : ∀ I, eligible X i I → ∀ t ∈ Icc (X.T i) (X.T (i+1)),
    let h := slabs.events period.control.labels
    (R.waves I t).net = ∑ f ∈ h.occ.sectionAt R I (h.stage (X.T i) (X.T (i+1)) t) t, slabs.σ f
  variation : ∀ I, eligible X i I → ∀ t ∈ Icc (X.T i) (X.T (i+1)),
    let h := slabs.events period.control.labels
    (R.waves I t).mass .w = ∑ f ∈ h.occ.sectionAt R I (h.stage (X.T i) (X.T (i+1)) t) t, |slabs.σ f|
  source : ∀ I, eligible X i I → R.source I =
    ((slabs.events period.control.labels).strip (X.T i) (X.T (i+1)) I).source period.n
  first : StripIncidence.Section R (X.T i) (period.diagram.history.sounds 0) (eligible X i)
  last : StripIncidence.Section R (X.T (i+1)) (period.diagram.history.sounds period.n) (eligible X i)
  bounded : ∀ x, |R.weight (X.T i) x| ≤ X.W
  integrable : ∀ x y, IntervalIntegrable (R.weight (X.T i)) volume x y
  bounded_end : ∀ x, R.weight (X.T (i+1)) x ≤ X.W

variable {p : Coefficients} {b k e : ℝ} {X : Model} {i : ℕ} {R : Run}

namespace Frame

variable (h : Frame p b k X i e R)

theorem read : (h.slabs.events h.period.control.labels).Read R
    (X.T i) (X.T (i+1)) (eligible X i) := by
  refine ⟨?_,h.net,h.variation,h.source⟩
  intro t ht j hj
  rw [h.slabs.right]
  exact (h.links t ht j hj).same h.slabs.lifted h.slabs.origin

def fronts : Fronts p b k R (X.T i) (X.T (i+1)) (eligible X i) :=
  StripIncidence.Record.fronts (v := h.period.u) h.read
    (by rw [← h.sound,← h.contact,← h.solver]; exact h.period.control) h.slabs.side h.first h.last

include h in
theorem fields :
    (∀ I, Short I → Ends (X.good (i+1)) I → FiniteStrips.Bounds X i R I e) ∧
    (∀ I, Short I → Ends (X.good (i+1)) I → 0 ≤ R.source I ∧
      0 ≤ (R.waves I (X.T i)).V ∧ 0 ≤ (R.waves I (X.T (i+1))).V) ∧
    (∀ I, eligible X i I → RegularStrip R I (X.T i) (X.T (i+1))) := by
  have charges : ∀ I, eligible X i I → R.HasCharges I (X.T i) (X.T (i+1)) :=
    fun _ hi => h.read.charges h.period.control.layout hi
  have all := width_fields h.family h.time h.lower h.upper h.amount h.mesh h.budget
    (by rw [← h.aligned]; exact charges)
  rw [← h.aligned] at all
  exact all

/-- Actual initial data are read from the signed sample before
applying the terminal curve tests. The only allowed choice of sign
on an end piece concerns fronts at that cut. -/
structure Start (F : RiemannSolver) (u : Profile) (w : Bool)
    (X : Model) (i : ℕ) (e : ℝ) (R : Run) where
  gas : Gas
  base : State
  m : GasSolver gas base
  same : m.F = F
  plan : Sampling.Plan m.F u
  n : ℕ
  δ : ℝ
  positive : 0 < δ
  accuracy : StripSampling.coeff plan * plan.η n ≤ X.C * e
  read : ∀ I, Short I → X.exact i I = StripSampling.exactData plan w I
  sample : R = R.withSampling plan n δ w
  row : List LaunchSpeeds.Front
  V : ℕ → ℝ
  radius : ℝ
  speed : ℝ
  error : ℝ
  first : LaunchSpeeds.Initial m plan n δ radius row
  launch : LaunchSpeeds.Launch gas row m.J speed error V
  ends : InitialBoundary.IndexedIncidence w row V R (X.T i) (X.good (i+1))
  marked : InitialBoundary.sites w row ⊆ R.jump
  cover : R.jump ⊆ StripSampling.sampleSet plan n w

variable {F : RiemannSolver} {u : Profile} {w : Bool}

include h in
theorem localData (s : Start F u w X i e R)
    (noAtoms : NoAtoms (SliceLink.wave w (F.sounds u)).toJordanDecomposition.posPart)
    (zero : ∀ x, X.atom i x = 0) : FiniteStrips.Local X i e R := by
  have hs : NoAtoms (SliceLink.wave w (s.m.F.sounds u)).toJordanDecomposition.posPart := by
    rw [s.same]; exact noAtoms
  have sampling := StripSampling.fields s.plan s.n R s.positive w s.accuracy s.read
    (fun _ x => by rw [StripSampling.positive_zero hs, zero])
  have hlocal := s.ends.toLocal s.first s.launch s.marked s.cover sampling h.slabs.order
    h.slabs.side (fun x _ => h.slabs.terminal x) h.bounded h.integrable h.bounded_end
    h.fields.1 h.fields.2.1
  rwa [← s.sample] at hlocal

end Frame
end Sound
end PeriodicEuler
end
end
