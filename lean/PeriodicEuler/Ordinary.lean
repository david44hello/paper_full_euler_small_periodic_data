-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Paper

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace PeriodicEuler

/-- Local estimates on a Riemann solver between two states. Neither the
formation of the wave measures nor a bound on the variation of the
solution is part of this condition. -/
structure SolverEstimates (R : RiemannSolver) (V : Set State) (B J M D : ℝ) : Prop where
  closed : IsClosed V
  continuous : ContinuousOn R.speed V
  positive : ∃ c > 0, ∀ x ∈ V, c ≤ R.speed x
  lower : ∀ x ∈ V, J⁻¹ ≤ (R.speed x)⁻¹
  upper : ∀ x ∈ V, (R.speed x)⁻¹ ≤ M
  linear : ∀ x ∈ V, ∀ y ∈ V, |R.β x y| ≤ B * dist y x
  pressure : ∀ x ∈ V, ∀ y ∈ V, |PeriodicEuler.pressure y - PeriodicEuler.pressure x| ≤
    J * (|R.β x y| + |R.α x y|)
  z : ∀ x ∈ V, ∀ y ∈ V, RiemannSolver.Increment D (R.α x y) (R.sz x y)
  w : ∀ x ∈ V, ∀ y ∈ V, RiemannSolver.Increment D (R.β x y) (R.sw x y)
  nonneg : 0 ≤ B

variable {G : Gas} {base : State} {L : LineInput G base} {u : Profile}
  {U : Flow} {R : Set ℝ} {δ d A H : ℝ} {q : Scheme L d A H}

theorem SolverEstimates.traces {V : Set State} {f : Profile} (hc : IsClosed V)
    (hf : PeriodBV f) (h : ∀ x, f x ∈ V) (x : ℝ) : Function.leftLim f x ∈ V :=
  hc.mem_of_tendsto (Acoustic.tendsto_left hf x) (Eventually.of_forall h)

theorem SolverEstimates.onProfile {V : Set State} {B J M D : ℝ} {solver : RiemannSolver}
    (e : SolverEstimates solver V B J M D) (hd : 0 ≤ D) (hb : PeriodBV u)
    (hv : ∀ x, u x ∈ V) : solver.OnProfile u B D := by
  have hl := traces e.closed hb hv
  obtain ⟨c,hc,hpos⟩ := e.positive
  exact ⟨hb,e.continuous.mono (range_subset_iff.mpr hv),⟨c,hc,fun x => hpos _ (hv x)⟩,
    e.nonneg,fun x _ => e.linear _ (hl x) _ (hv x),hd,
    fun x _ => e.z _ (hl x) _ (hv x),fun x _ => e.w _ (hl x) _ (hv x)⟩

/-- The line solver is chosen for a sufficiently small range of states.
Only the states reached by the line problems are subject to this condition. -/
def LineRange (L : LineInput G base) (V : Set State) : Prop :=
  ∀ F, L.line F → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, F t x ∈ V

theorem MaximalFlow.range (mx : MaximalFlow L u U R) {V : Set State}
    (localRange : LineRange L V) (hu : ∀ x, u x ∈ V) (t : ℝ)
    (ht : PeriodBV (U t)) : ∀ x, U t x ∈ V := by
  apply mx.graph.induction_on (P := fun z => ∀ x, U z x ∈ V) _ _ ((mx.domain t).mp ht)
  · rw [mx.graph.initial]
    exact hu
  · intro s _ _ ε hε hb patch r hr x
    obtain ⟨F,hF,_,_,_,_,hval⟩ := patch _ hr x
    change U (s+r) x = F r x at hval
    rw [hval]
    exact localRange F hF _ hr x

structure LocalInput {G : Gas} {base : State} {L : LineInput G base} {d A H : ℝ}
    (q : Scheme L d A H) : Prop where
  states : LineRange L q.p.domain
  solver : SolverEstimates q.solver q.p.domain q.B q.J q.M q.p.D
  one : 1 ≤ q.J
  fits : 2*q.J + 1 ≤ q.p.C
  sound : 2 + 2*q.B + q.M ≤ q.p.L
  contact : 1 + q.p.D * (1 + 2*q.B)^3 * q.p.d₀^2 ≤ q.p.L

theorem LocalInput.profile (h : LocalInput q) (mx : MaximalFlow L u U R)
    (hu : Small base u δ) (hd : δ ≤ q.p.d₀) :
    ProfileData q.solver G U q.p q.B q.J q.M := by
  have h0 : ∀ x, u x ∈ q.p.domain :=
    fun x => q.initial (mem_closedBall.mpr ((hu.2.1 x).trans hd))
  have h1 := mx.range h.states h0
  have hd' := zero_le_one.trans q.p.hD
  refine ⟨?_,fun t _ ht => h.solver.onProfile hd' ht.1 (h1 t ht.1),?_,
    fun t _ ht x => h.solver.lower _ (h1 t ht.1 x),?_,h.one,h.fits,h.sound,h.contact⟩
  · rw [mx.graph.initial]
    exact h.solver.onProfile hd' hu.1 h0
  · intro t _ ht x _
    exact h.solver.pressure _ (SolverEstimates.traces h.solver.closed ht.1 (h1 t ht.1) x)
      _ (h1 t ht.1 x)
  · rw [mx.graph.initial]
    exact fun x => h.solver.upper _ (h0 x)

/-- These three inputs still require the construction of compatible
sampled approximations, sources and strips on the localized flow. -/
structure Geometry {G : Gas} {base : State} {L : LineInput G base}
    {d A H : ℝ} (q : Scheme L d A H) (U : Flow) : Prop where
  waves : ∀ b l T, Sound.WaveInputs G U (soundMass (q.solver.W U))
    (q.solver.K U) q.p.M q.p.ρ b l T
  fronts : FrontWindows G U (q.solver.W U) (q.solver.K U) q.p
  runs : ∀ s : ℝ, 0 ≤ s → (∀ x, dist (U s x) base ≤ q.p.R) →
    (∀ t ∈ Icc s (s+1), RegularTime G U t) →
    ∀ b l : ℝ, OneStep.Scale b l q.p.c₁ → 3*b + (3*l + 2*b^2) ≤ q.p.R →
      WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b l s →
      Nonempty (LocalRuns U (soundMass (q.solver.W U)) (q.solver.K U) s b l q.p.c₁)

theorem adequate_of_geometry (h : LocalInput q)
    (geometry : ∀ δ : ℝ, 0 < δ → δ ≤ q.p.d₀ → ∀ u, Small base u δ →
        ∀ U R, MaximalFlow L u U R → Geometry q U) : Adequate q := by
  intro δ hp hd u hu U R mx
  have h0 : ∀ x, u x ∈ q.p.domain :=
    fun x => q.initial (mem_closedBall.mpr ((hu.2.1 x).trans hd))
  have g := geometry _ hp hd _ hu _ _ mx
  exact ⟨h.profile mx hu hd,fun t _ hr => mx.range h.states h0 t hr.1,
    g.waves,g.fronts,g.runs⟩

/-- The threshold is chosen after the line problem and the small chart.
The remaining geometry is explicitly separate from the local inputs. -/
theorem periodic_from_geometry (gas : G.Regular base)
    (analysis : ∀ d A H : ℝ, 0 < d → 0 < A → 0 < H → ChartBounds G (closedBall base d) A →
      ∃ (L : LineInput G base) (q : Scheme L d A H), LocalInput q ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ q.p.d₀ → ∀ u, Small base u δ →
          ∀ U R, MaximalFlow L u U R → Geometry q U) :
    CombinedClaim G base := by
  apply periodic_euler gas
  intro d A H hd hA hH hc
  obtain ⟨line,q,hl,hgeom⟩ := analysis d A H hd hA hH hc
  have hq := adequate_of_geometry hl hgeom
  refine ⟨q.p,q.inside,q.initial,q.scale,q.small,?_⟩
  intro δ hδ hs u hu
  obtain ⟨V,h,hcost⟩ := hq.construct hδ hs hu
  exact ⟨V,q.solver.W V,q.solver.K V,h,hcost⟩

end PeriodicEuler
end
end
