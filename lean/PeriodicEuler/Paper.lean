-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FromLine
public import PeriodicEuler.ProfileData

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace PeriodicEuler

/-- The estimates on the local line solver and Riemann data are fixed
before the small periodic profile. The measurements are computed from
the solver on the actual profile of the maximal trajectory. -/
structure Scheme {G : Gas} {base : State} (L : LineInput G base) (d A H : ℝ) where
  p : Uniform
  solver : RiemannSolver
  B : ℝ
  J : ℝ
  M : ℝ
  inside : p.domain ⊆ closedBall base d
  initial : closedBall base p.d₀ ⊆ p.domain
  small : p.d₀ ≤ d
  line : p.d₀ ≤ L.smallRadius
  scale : p.chart = A
  cost : H * (A * (2*J+1))^2 ≤ p.D
  localSize : (2*J+1) * p.R ≤ L.smallRadius
  cubic : p.D * p.R^2 ≤ 1

variable {G : Gas} {base : State} {L : LineInput G base} {d A H : ℝ}
  {U : Flow} {u : Profile} {δ : ℝ} {R : Set ℝ}

/-- Open front-tracking obligations. All clauses concern a fixed trajectory.
The approximations must satisfy the quantitative estimates, including sharp
limits and the disjoint strip budgets. The local line input alone does not
supply these clauses. -/
structure FrontProof (q : Scheme L d A H) (U : Flow) : Prop where
  profile : ProfileData q.solver G U q.p q.B q.J q.M
  domain : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ q.p.domain
  waves : ∀ b l T, Sound.WaveInputs G U (soundMass (q.solver.W U))
    (q.solver.K U) q.p.M q.p.ρ b l T
  fronts : FrontWindows G U (q.solver.W U) (q.solver.K U) q.p
  runs : ∀ s : ℝ, 0 ≤ s → (∀ x, dist (U s x) base ≤ q.p.R) →
    (∀ t ∈ Icc s (s+1), RegularTime G U t) →
    ∀ b l : ℝ, OneStep.Scale b l q.p.c₁ → 3*b + (3*l + 2*b^2) ≤ q.p.R →
      WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b l s →
      Nonempty (LocalRuns U (soundMass (q.solver.W U)) (q.solver.K U) s b l q.p.c₁)

def FrontProof.tracking {q : Scheme L d A H} (h : FrontProof q U) :
    TrackingData L q.p U (q.solver.W U) (q.solver.K U) :=
  ⟨fun t _ => q.solver.K_nonneg U t,h.domain,h.waves,h.profile.slices,
    q.localSize,q.cubic,h.fronts,h.runs⟩

def Adequate {G : Gas} {base : State} {L : LineInput G base} {d A H : ℝ}
    (q : Scheme L d A H) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ q.p.d₀ → ∀ u : Profile, Small base u δ →
    ∀ U R, MaximalFlow L u U R → FrontProof q U

/-- The local Cauchy problem supplies the trajectory. For the nonzero
case the remaining assumption is a proof about its measured fronts. -/
theorem Adequate.construct {q : Scheme L d A H} (hq : Adequate q)
    (hd : 0 < δ) (hd' : δ ≤ q.p.d₀) (hu : Small base u δ) :
    ∃ V, ∃ h : Representation G base q.p δ u V (q.solver.W V) (q.solver.K V),
      H * (A * (2*h.slices.B+1))^2 ≤ q.p.D := by
  obtain ⟨V,S,mx⟩ := L.maximal hu (hd'.trans q.line)
  have h := hq _ hd hd' _ hu _ _ mx
  have hi := h.profile.init (base := base) (δ := δ) (by rw [mx.graph.initial]; exact hu) hd'
  exact ⟨V,h.tracking.representation mx hi,q.cost⟩

/-- Theorem 1.1 in the mass coordinate, conditional on the line solver and
the periodic front estimates. The implication gives one trajectory with
all of the bounds in Theorems 5.4 and 5.5. -/
theorem main_conditional (gas : G.Regular base) (line : LineInput G base)
    (fronts : ∀ d A H : ℝ, 0 < d → 0 < A → 0 < H → ChartBounds G (closedBall base d) A →
        ∃ q : Scheme line d A H, Adequate q) :
    CombinedClaim G base := by
  apply periodic_euler gas
  intro d A H hd hA hH hc
  obtain ⟨q,hq⟩ := fronts d A H hd hA hH hc
  refine ⟨q.p,q.inside,q.initial,q.scale,q.small,?_⟩
  intro δ hδ hs u hu
  obtain ⟨V,h,hcost⟩ := hq.construct hδ hs hu
  exact ⟨V,q.solver.W V,q.solver.K V,h,hcost⟩

end PeriodicEuler
end
end
