-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Choose
public import PeriodicEuler.LocalProfile

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler

/-- Line Cauchy theory restricted to a prescribed neighbourhood.
The line solver supplies weak balance, finite propagation and local
resumption. The hypothesis has no periodic initial data. -/
structure LineTheory (G : Gas) (base : State) where
  solver : ∀ r : ℝ, 0 < r → LineInput G base
  confined : ∀ r hr, LineRange (solver r hr) (closedBall base r)
  fans : ∀ r hr, LineModels (solver r hr).toLineSolver
  bounds : ∀ r hr, LineBounds (solver r hr)
  error : ∀ r hr, ∃ K : ℝ, 0 ≤ K ∧
    FrontConvergence.LineErrorFormula (solver r hr).toLineSolver K

/-- Parameters of the finite-strip argument. -/
structure StripConstants where
  B : ℝ
  τ : ℝ
  θ : ℝ
  X : ℝ
  Y : ℝ
  P : ℝ
  H : ℝ
  c₁ : ℝ
  ampl : ℝ
  ρ : ℝ
  hτ : 0 < τ
  short : 2*τ ≤ 1
  hθ : 0 < θ
  hH : 0 ≤ H
  c₁ge : 1 ≤ c₁
  pos : 0 < ampl
  radius : 0 < ρ
  sign : 0 ≤ sourceFactor X Y * P

/-- The construction is quantified uniformly over sufficiently small
caps. The radius, initial-data threshold and continuation factors are
chosen in Lean after the strip constants. Both physical wave families,
their solver, its sampling chart and entropy production constant are
constructed from the gas law before the finite runs are requested. -/
def FiniteConstruction {G : Gas} {base : State} (gas : G.Regular base)
    (line : LineTheory G base) : Prop :=
  let m := gas.solver
  ∃ r₁ > (0:ℝ), ∀ (r : ℝ) (hr : 0 < r), r ≤ r₁ → ∀ hr₀ : r ≤ m.frozenBox.radius,
    let L := line.solver r hr
    ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ), ∀ B ≥ B₀, ∃ v : StripConstants, v.B = B ∧
    ∃ ε > (0:ℝ), ∀ (d A H : ℝ) (q : Scheme L d A H),
      LocalInput q → ChartBounds G (closedBall base d) A →
      ∀ (eq : q.solver = m.F) (dom : q.p.domain = closedBall base r),
      q.p.B = v.B → q.p.τ = v.τ → q.p.θ = v.θ → ∀ hc : q.p.c = m.c,
      q.p.X = v.X → q.p.Y = v.Y → q.p.P = v.P → q.p.H = v.H →
      q.p.M = v.ampl → q.p.ρ ≤ v.ρ → q.p.c₁ = v.c₁ →
      q.p.R ≤ ε → q.p.r ≤ ε → q.p.d₀ ≤ ε →
      ∀ u : Profile, Small base u γ →
        ∀ U S, MaximalFlow L u U S → Nonempty (Observations q U (m.working hr₀ eq dom hc) (line.fans r hr))

variable {G : Gas} {base : State}

/-- The threshold may vary without changing the line solver or the
state neighbourhood. The cap, clock and estimates can depend on it. -/
structure Prepared (L : LineInput G base) (F : RiemannSolver) (d A H r B : ℝ) where
  q : Scheme L d A H
  solver : q.solver = F
  domain : q.p.domain = closedBall base r
  threshold : q.p.B = B
  localData : LocalInput q
  adequate : Adequate q

/-- A common initial neighbourhood for the time windows even when
the continuation parameters are chosen separately for each B. -/
structure Neighbourhood {L : LineInput G base} {F : RiemannSolver} {d A H r B : ℝ}
    (p : Prepared L F d A H r B) (γ : ℝ) where
  bounds : LineBounds L
  domain : γ ≤ r
  chart : γ ≤ d
  fit : A^2*(γ+γ) ≤ L.smallRadius
  sign : 0 ≤ sourceFactor p.q.p.X p.q.p.Y * p.q.p.P
  loss : 6 * (sourceFactor p.q.p.X p.q.p.Y * p.q.p.P * p.q.p.r^3) ≤ 1
  working : Working G base p.q.solver p.q.p.domain p.q.p.c
  models : LineModels L.toLineSolver
  error : Sound.Formula L.toLineSolver
  diagrams : ∀ u : Profile, Small base u γ → ∀ U S, MaximalFlow L u U S →
    Nonempty (Observations p.q U working models)

theorem FiniteConstruction.prepare_all {gas : G.Regular base} {line : LineTheory G base}
    (finite : FiniteConstruction gas line) (slice : CylinderSlicing)
    {d A H : ℝ} (hd : 0 < d) (chart : ChartBounds G (closedBall base d) A) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ), ∀ B ≥ B₀,
        ∃ p : Prepared (line.solver r hr) gas.solver.F d A H r B, Nonempty (Neighbourhood p γ) := by
  let m := gas.solver
  obtain ⟨r₁,hr₁,construct⟩ := finite
  let r₀ := m.frozenBox.radius
  have hr₀ := m.frozenBox.positive
  let R := m.F
  let J := m.J
  let D := m.D
  have hJ := m.one
  have hD := m.cube
  have solver := m.estimates.solver
  let r := min d (min r₀ r₁)
  have hr := lt_min hd (lt_min hr₀ hr₁)
  have hr0 : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  let L := line.solver r hr
  have hL := line.confined r hr
  obtain ⟨γ₀,hγ₀,B₀,hB₀,pick⟩ := construct r hr hr1 hr0
  let γ := min (min r γ₀) (L.smallRadius / (2*(A^2+1)))
  have hl := L.toLineSolver.smallRadius_pos
  have hγ : 0 < γ := lt_min (lt_min hr hγ₀) (by positivity)
  have band : γ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have sub : γ ≤ γ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have fit : A^2*(γ+γ) ≤ L.smallRadius := by
    have le : γ ≤ L.smallRadius / (2*(A^2+1)) := min_le_right _ _
    linarith only [hγ,(le_div_iff₀ (by positivity)).mp le]
  refine ⟨r,hr,hr0,γ,hγ,B₀,hB₀,?_⟩
  intro B hB
  obtain ⟨v,exactB,ε,hε,supply⟩ := pick B hB
  let D' := max D (H * (A * (2*J+1))^2)
  let P : Parameters := {
    B := v.B, τ := v.τ, θ := v.θ, c := m.c, X := v.X, Y := v.Y,
    P := v.P, D := D', H := v.H, hτ := v.hτ, hshort := v.short,
    hθ := v.hθ, hc := m.estimates.law.positive, hD := hD.trans (le_max_left _ _), hH := v.hH }
  let u : Setup L d A H := {
    param := P, solver := R, V := closedBall base r,
    small := closedBall_subset_closedBall (min_le_left _ _)
    near := closedBall_mem_nhds base hr
    states := hL, B := m.B, J := J, M := m.M, one := hJ
    localEst := solver.mono isClosed_closedBall (closedBall_subset_closedBall (hr0.trans m.frozenBox.inside))
      (zero_lt_one.trans_le hJ) le_rfl le_rfl le_rfl (le_max_left _ _)
    cost := le_max_right _ _
    c₁ := v.c₁, ampl := v.ampl, ρ := v.ρ, solverSize := v.c₁ge,
    pos := v.pos, radius := v.radius, sign := v.sign }
  obtain ⟨q,localInput,⟨hpar,hdom,hsolver,hamp,hρ,hc⟩,room,hR,hq,hδ,hsgn,hloss⟩ :=
    u.choose (lt_min hε hγ)
  have hpar' : q.p.toParameters = P := hpar
  have available := supply d A H q localInput chart hsolver hdom
    (congrArg Parameters.B hpar') (congrArg Parameters.τ hpar')
    (congrArg Parameters.θ hpar') (congrArg Parameters.c hpar')
    (congrArg Parameters.X hpar') (congrArg Parameters.Y hpar')
    (congrArg Parameters.P hpar') (congrArg Parameters.H hpar') hamp hρ hc (hR.trans (min_le_left _ _)) (hq.trans (min_le_left _ _))
    (hδ.trans (min_le_left _ _))
  have compact : IsCompact q.p.domain := by
    change q.p.domain = closedBall base r at hdom
    rw [hdom]
    exact isCompact_closedBall _ _
  have threshold : q.p.B = B := (congrArg Parameters.B hpar').trans exactB
  obtain ⟨K,hK,formula⟩ := line.error r hr
  let w := m.working hr0 hsolver hdom (congrArg Parameters.c hpar')
  have adequacy : Adequate q := by
    apply adequate_of_geometry localInput
    intro δ _ hsmall f hf U S hflow
    obtain ⟨data⟩ := available f (hf.mono (hsmall.trans
      (hδ.trans ((min_le_right _ _).trans sub)))) U S hflow
    let stages : Diagrams q U w (line.fans r hr) := ⟨data,room,hsgn,hloss⟩
    exact stages.toGeometry (line.bounds r hr) slice compact localInput chart hK formula
      hflow hf hsmall
  refine ⟨⟨q,hsolver,hdom,threshold,localInput,adequacy⟩,
    ⟨⟨line.bounds r hr,band,band.trans (min_le_left _ _),fit,hsgn,hloss,
      w,line.fans r hr,⟨K,hK,formula⟩,?_⟩⟩⟩
  exact fun u hu => available u (hu.mono sub)

theorem FiniteConstruction.prepare {gas : G.Regular base} {line : LineTheory G base}
    (finite : FiniteConstruction gas line) (slice : CylinderSlicing)
    {d A H : ℝ} (hd : 0 < d) (chart : ChartBounds G (closedBall base d) A) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ B₀ ≥ (1:ℝ), ∀ B ≥ B₀, Nonempty (Prepared (line.solver r hr) gas.solver.F d A H r B) := by
  obtain ⟨r,hr,inside,_,_,B₀,hB₀,pick⟩ := finite.prepare_all slice (H := H) hd chart
  exact ⟨r,hr,inside,B₀,hB₀,fun B hB => ⟨(pick B hB).choose⟩⟩

/-- Conditional mass-coordinate form of Theorem 1.1. The finite
construction assumed here is proved in PeriodicData. -/
theorem full_euler_periodic (gas : G.Regular base)
    (line : LineTheory G base) (slice : CylinderSlicing) (finite : FiniteConstruction gas line) :
    CombinedClaim G base := by
  apply periodic_euler gas
  intro d A H hd _ _ chart
  obtain ⟨r,hr,_,B₀,_,family⟩ := finite.prepare slice (H := H) hd chart
  obtain ⟨p⟩ := family B₀ le_rfl
  refine ⟨p.q.p,p.q.inside,p.q.initial,p.q.scale,p.q.small,?_⟩
  intro δ hδ hs u hu
  obtain ⟨V,h,hcost⟩ := p.adequate.construct hδ hs hu
  exact ⟨V,p.q.solver.W V,p.q.solver.K V,h,hcost⟩

end PeriodicEuler
end
end
