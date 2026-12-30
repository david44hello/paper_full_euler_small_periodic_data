-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RestartDraw

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory

namespace JointChoice
variable {G : Gas} {base : State} {m : GasSolver G base}
  {L : LineInput G base} {fans : LineModels L.toLineSolver}
  {d A H : ℝ}

/-- The section data for a reached slab. The
trajectory and its approximation for the sound limits are already
fixed here. Two further fields specify short sources and histories. -/
structure Sections (s : SoundChoice m fans) (q : Scheme L d A H) (U : Flow)
    (w : Working G base q.solver q.p.domain q.p.c)
    (track : Sound.Draw q U w fans) where
  pairs : ∀ b k T : ℝ, Physical s b k → 2*b + (2*k+b^2) ≤ q.p.ρ → 0 < T →
    (∀ t ∈ Icc 0 T, RegularTime G U t) → ∀ g, Sound.Pairs s.coeff track b k T g
  models : ∀ x a k T : ℝ, 0 ≤ x → Physical s a k → (plan s).Ready q.p.B a k →
    a + k ≤ q.p.r → 0 < T → (∀ t ∈ Icc 0 T, RegularTime G U (x+t)) →
    WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k x →
    (∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k (x+t)) →
    (∀ t ∈ Icc (0:ℝ) T, WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k (x+t) →
      Launch s U (x+t)) →
    ∀ g : Graphs G U q.p.domain x T, WindowAssembly.Models (g.window (p := q.p.toParameters) w)
      a k ((plan s).θ q.p.B) ((plan s).long q.p.B) s.coeff
  short : ∀ x y b k : ℝ, 0 ≤ x → 0 ≤ y → Physical s b k →
    ∀ h : (plan s).Ready q.p.B b k, Launch s U (x+y) →
    WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k (x+y) →
    Nonempty (Histories (plan s) fans (shift U x) y h.basic)

/-- The uniformity of the initial neighbourhood is asked before the
threshold. The numerical choices of every scheme and the construction
of the approximating unit runs have been made separately. -/
def ShortConstruction (gas : G.Regular base) (line : LineTheory G base) : Prop :=
  let m := gas.solver
  ∃ r₁ > (0:ℝ), ∀ (r : ℝ) (hr : 0 < r), r ≤ r₁ → ∀ hr₀ : r ≤ m.frozenBox.radius,
    let L := line.solver r hr
    let s := (SoundChoice.choose m (line.fans r hr)).boost
    ∃ γ > (0:ℝ), ∀ u : Profile, Small base u γ → ∀ U S, MaximalFlow L u U S →
      ∀ (d A H : ℝ) (q : Scheme L d A H), LocalInput q → ChartBounds G (closedBall base d) A →
      ∀ (eq : q.solver = m.F) (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c),
      ∀ gain : q.p.c₁ = s.c₁, (plan s).longPlan.B₀ ≤ q.p.B → q.p.ρ ≤ s.ρ →
      ∀ room : q.p.R ≤ min (radius s) s.ρ,
        Nonempty (Sections s q U (m.working hr₀ eq dom hc)
          (draw m (line.fans r hr) hr₀ eq dom hc gain room U))

theorem ShortConstruction.finite {gas : G.Regular base} {line : LineTheory G base}
    (h : ShortConstruction gas line) : FiniteConstruction gas line := by
  apply finiteConstruction
  obtain ⟨r₁,h₁,build⟩ := h
  refine ⟨r₁,h₁,?_⟩
  intro r hr le small
  obtain ⟨γ,hγ,sectionData⟩ := build r hr le small
  refine ⟨γ,hγ,?_⟩
  intro u hu U S mx d A H q loc chart eq dom hc gain large cap room
  obtain ⟨a⟩ := sectionData u hu U S mx d A H q loc chart eq dom hc gain large cap room
  exact ⟨⟨draw gas.solver (line.fans r hr) small eq dom hc gain room U,a.pairs,a.models,a.short⟩⟩

end JointChoice

variable {G : Gas} {base : State}

/-- The common periodic trajectory with the unit constructions removed
from the hypotheses. The short signed sections remain conditional. -/
theorem periodic_from_short_sections (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (short : JointChoice.ShortConstruction gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ :=
  periodic_common_trajectory gas line slice short.finite

end PeriodicEuler
end
end
