-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WindowAssembly
public import PeriodicEuler.ShortChoice
public import PeriodicEuler.TagExecution
public import PeriodicEuler.Theorem

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
namespace PeriodicEuler
namespace JointChoice

set_option autoImplicit false

/-! Use the same physical grid for sound, short histories and both long
clocks. The line solver and the ball for the conserved mean are fixed
before B. The size allowed for restarting the drawings can shrink with B. -/

variable {G : Gas} {base : State} {m : GasSolver G base}
  {L : LineInput G base} {fans : LineModels L.toLineSolver}
  {U : Flow} {u : Profile} {S : Set ℝ} {P : Parameters}
  {x y T a b k B γ r d A H : ℝ}

def plan (s : SoundChoice m fans) : ShortChoice.Plan m :=
  ⟨s.scale, s.coeff, s.chart, rfl⟩

/-- Local strip data at one mesh. The coefficients of the source
estimate will be computed from the actual passage counts and times. -/
structure Tests (p : ShortChoice.Plan m) (b k : ℝ) {ι : Type} (labels : Type)
    (v : Dense.Run ι) (Y : Waves) where
  window : Finset ι → SourceSplit.Window ι labels
  account : ∀ I, v.disjoint I → (window I).Accounting v I
  place : ∀ I, v.disjoint I → (window I).Placement v I
  bounds : ∀ I, v.disjoint I → (window I).A ≤ 2*b ∧ (window I).K ≤ 2*k+b^2 ∧
    (window I).c ≤ p.grid.C ∧ (window I).count ≤ p.passages ∧ (window I).H ∈ Icc 0 p.duration
  pool : ∀ I, v.disjoint I → ∃ scene : Compete.Scene (window I), scene.Pool v I
  sections : ∀ I, v.Eligible I →
    Nonempty (Dense.Sections v (ShortLink.arcSample Y) (v.initial I))

/-- The strips, the initial sections and the two observed rows refer to
one physical sequence. The equality in `same` identifies the run with
the prescribed scale on its actual sampling mesh. -/
structure Histories (p : ShortChoice.Plan m) (fans : LineModels L.toLineSolver)
    (U : Flow) (y : ℝ) (h : p.ShortReady B b k) where
  seq : ShortSequence L.toLineSolver fans m.F U y
  ι : ℕ → Type
  labels : ℕ → Type
  run : ∀ n, Dense.Run (ι n)
  same : ∀ n, ∃ he : seq.runs.mesh.η n ∈ Ioc (0:ℝ) 1,
    (run n).toScale = p.scale h.threshold h.dense he
  tests : ∀ᶠ n in atTop, Nonempty (Tests p b k (labels n) (run n) (m.F.sounds (seq.V n y)).waves)
  history : ∀ᵐ t : ℝ, t ∈ Ioo y (y + p.θ B) → ∀ᶠ n in atTop,
    Nonempty (StripHistory.Observed m.F p.factors (run n) (seq.V n y) (seq.V n t))

def Histories.diagrams {p : ShortChoice.Plan m} {h : p.ShortReady P.B b k}
    (f : Histories p fans U y h) (time : P.θ = p.θ P.B) (cost : p.H ≤ P.H) :
    ShortDiagrams L.toLineSolver fans m.F U y P := by
  refine p.diagrams h time cost f.seq (labels := f.labels) f.run f.same ?_ f.history
  filter_upwards [f.tests] with n hn
  obtain ⟨w⟩ := hn
  exact ⟨⟨h.windows (f.same n).choose_spec w.window w.account w.place w.bounds w.pool⟩,
    w.sections⟩

/-- The lag choice and the step count are uniform over all ordinary
pairs of the slab. Use the physical times of this maximal trajectory. -/
theorem strips {F : RiemannSolver} {Ω : Set State} (p : ShortChoice.Plan m)
    (w : WindowSlicing G F U Ω P x T)
    (mx : MaximalFlow L u U S) (states : LineRange L Ω) (initial : ∀ z, u z ∈ Ω)
    (hx : 0 ≤ x) (hT : 0 < T) (valid : ∀ t ∈ Icc 0 T, RegularTime G U (x+t))
    (caps : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (x+t))
    (ha : 0 < a) (h : p.Ready P.B a k)
    (time : P.τ = p.longPlan.τ P.B) (cost : P.P = (p.long P.B).coeff)
    (hX : P.X = p.longPlan.K) (hY : P.Y = p.longPlan.A)
    (models : WindowAssembly.Models w a k (p.θ P.B) (p.long P.B) p.p) :
    LongWindow.Strips w a k (a+1) := by
  have bound : WindowAssembly.Bounds (WindowAssembly.slab F U P x T a k) (p.long P.B) p.p :=
    ⟨ha,h.contact,h.small,h.back,p.back_bound _⟩
  have step := p.time h.threshold
  refine WindowAssembly.strips w bound ⟨step.1,step.2.1⟩ (fun {_} hn => p.count h.threshold hn)
    ?_ (lt_add_one a) (w.ordinary mx states initial hx hT valid) caps models
  intro lag hl
  rw [time] at hl
  unfold WindowAssembly.Choice
  rw [time,cost,hX,hY]
  exact h.lags lag hl

/-- The starting state must fit the line solver and the physical
drawing. This radius is independent of the density threshold. -/
def radius (s : SoundChoice m fans) := min s.scale.launchBall L.smallRadius

theorem radius_pos (s : SoundChoice m fans) : 0 < radius s :=
  lt_min s.scale.launchBall_pos L.toLineSolver.smallRadius_pos

structure Launch (s : SoundChoice m fans) (U : Flow) (t : ℝ) : Prop where
  small : Small base (U t) (radius s)
  patch : L.Patched (U t) (fun z => U (t+z))
  valid : ∀ z ∈ Icc t (t+1), RegularTime G U z
  profile : m.F.OnProfile (U t) m.B m.D

def cap (m : GasSolver G base) (γ : ℝ) := min (γ/(2*m.J+1)) (1/m.D)

theorem cap_pos (m : GasSolver G base) (hγ : 0 < γ) : 0 < cap m γ :=
  lt_min (div_pos hγ (by linarith only [m.one])) (one_div_pos.mpr (zero_lt_one.trans_le m.cube))

/-- A cap on the measured waves controls the variation with the fixed
gas solver's J. Use the conserved mean in a fixed chart, since neither
the scheme's chart constant nor its initial radius is uniform in B. -/
theorem launch (s : SoundChoice m fans) {V : Set State}
    (chart : ChartBounds G V A) (hr : 0 < r) (sub : closedBall base r ⊆ V)
    (inside : r ≤ m.radius) (mx : MaximalFlow L u U S) (hu : Small base u γ)
    (range : ∀ t, PeriodBV (U t) → ∀ z, U t z ∈ closedBall base r)
    (size : γ ≤ radius s) (fit : A^2*(γ+γ) ≤ radius s)
    (ht : 0 ≤ y) (valid : RegularTime G U y)
    (mass : soundMass (m.F.W U) y + m.F.K U y ≤ cap m γ) :
    Launch s U y := by
  have states := range y valid.1
  have mem (z : ℝ) := closedBall_subset_closedBall inside (states z)
  have est := m.estimates.solver
  have hD := zero_lt_one.trans_le m.cube
  have profile := est.onProfile hD.le valid.1 mem
  have jumps : m.F.PressureJumps (U y) m.J :=
    fun z _ => est.pressure _ (SolverEstimates.traces est.closed valid.1 mem z) _ (mem z)
  obtain ⟨v,p⟩ := profile.acoustic_varLe m.one (fun z => est.lower _ (mem z)) jumps
  have cube : m.D * (1/m.D)^2 ≤ 1 := by
    rw [sq,← mul_assoc,show m.D * (1/m.D) = 1 by rw [mul_one_div,div_self hD.ne'],one_mul]
    exact (div_le_one hD).mpr m.cube
  rw [soundMass,profile.W_eq,profile.K_eq] at mass
  obtain ⟨low,high⟩ := le_min_iff.mp mass
  have tv : VarLe (U y) γ :=
    ((MeasuredSlice.ofRiemann profile).size hD.le (zero_le_one.trans m.one) cube high v p).weaken
      ((le_div_iff₀' (by linarith only [m.one] : 0 < 2*m.J+1)).mp low)
  have zero : Small base (U 0) γ := mx.graph.initial.symm ▸ hu
  have small : Small base (U y) (radius s) := by
    refine ⟨valid.1,fun z => ?_,tv.weaken size⟩
    exact (state_near chart (sub (mem_closedBall_self hr.le)) zero
      (fun i => sub (range _ zero.1 i)) ht valid (fun i => sub (states i)) tv z).trans fit
  have reached := (mx.domain _).mp valid.1
  have allow : radius s ≤ L.smallRadius := min_le_right _ _
  exact ⟨small,(mx.graph.restart reached small allow).2,mx.extend reached small allow,profile⟩

/-- Bounds handed to each physical construction at a positive sound
allowance. The working gas chart and the grid use the same state. -/
structure Physical (s : SoundChoice m fans) (b k : ℝ) : Prop where
  scale : OneStep.Scale b k s.c₁
  small : 2*b + (2*k+b^2) ≤ s.ρ
  grid : 2*b + (2*k+b^2) ≤ s.scale.Δ
  chart : 2*b ≤ s.chart.δ

/-- The physical data still needed on one trajectory. The sound pair
selection uses the drawing above it. The two orientations in the long
argument use one window. The short history starts in relative time. -/
structure Geometry (s : SoundChoice m fans) (q : Scheme L d A H) (U : Flow)
    (w : Working G base q.solver q.p.domain q.p.c) where
  draw : Sound.Draw q U w fans
  pairs : ∀ b k T : ℝ, Physical s b k → 2*b + (2*k+b^2) ≤ q.p.ρ → 0 < T →
    (∀ t ∈ Icc 0 T, RegularTime G U t) → ∀ g, Sound.Pairs s.coeff draw b k T g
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

variable {q : Scheme L d A H} {w : Working G base q.solver q.p.domain q.p.c}
  {s : SoundChoice m fans}

/-- A zero sound cap only needs the short comparison. Its positive
allowance can be larger than the cap. On the long branch it is exactly
the original cap, so the cubic error and the window peak are unchanged. -/
theorem Geometry.window (f : Geometry s q U w)
    (eq : q.solver = m.F) (mx : MaximalFlow L u U S) (states : LineRange L q.p.domain)
    (initial : ∀ z, u z ∈ q.p.domain)
    (time : q.p.τ = (plan s).longPlan.τ q.p.B) (step : q.p.θ = (plan s).θ q.p.B)
    (hX : q.p.X = (plan s).longPlan.K) (hY : q.p.Y = (plan s).longPlan.A)
    (cost : q.p.P = ((plan s).long q.p.B).coeff) (entropy : (plan s).H ≤ q.p.H)
    (hx : 0 ≤ x) (small : a + k ≤ q.p.r) (hT : 0 < T)
    (valid : ∀ t ∈ Icc 0 T, RegularTime G U (x+t))
    (start : WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k x)
    (caps : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k (x+t))
    (restart : ∀ t ∈ Icc (0:ℝ) T,
      WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k (x+t) → Launch s U (x+t))
    (le : a ≤ b) (same : 0 < a → b = a)
    (ready : (plan s).Ready q.p.B b k) (phys : Physical s b k)
    (g : Graphs G U q.p.domain x T) :
    Nonempty (WindowInput L.toLineSolver fans q.solver U q.p.domain q.p.toParameters x a k T w g) := by
  refine ⟨⟨a+1,?_,?_⟩⟩
  · intro pos
    have exactCap := same pos
    subst b
    exact strips (plan s) (g.window w) mx states initial hx hT valid caps pos ready
      time cost hX hY (f.models x a k T hx phys ready small hT valid start caps restart g)
  · intro t ht ha hk
    have bound : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k (x+t) := by
      rw [← eq]
      exact ⟨ha.trans le,hk⟩
    obtain ⟨run⟩ := f.short x t b k hx ht.1 phys ready (restart t ht ⟨ha,hk⟩) bound
    rw [eq]
    exact ⟨run.diagrams step entropy⟩

/-- Supply the physical constructions for one initial ball, uniformly
over the thresholds. No strip constants, tolerances or ordinary-time
sets are selected by this hypothesis. -/
def Constructions (gas : G.Regular base) (line : LineTheory G base) : Prop :=
  let m := gas.solver
  ∃ r₁ > (0:ℝ), ∀ (r : ℝ) (hr : 0 < r), r ≤ r₁ → ∀ hr₀ : r ≤ m.frozenBox.radius,
    let L := line.solver r hr
    let s := (SoundChoice.choose m (line.fans r hr)).boost
    ∃ γ > (0:ℝ), ∀ u : Profile, Small base u γ → ∀ U S, MaximalFlow L u U S →
      ∀ (d A H : ℝ) (q : Scheme L d A H), LocalInput q → ChartBounds G (closedBall base d) A →
      ∀ (eq : q.solver = m.F) (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c),
      q.p.c₁ = s.c₁ → (plan s).longPlan.B₀ ≤ q.p.B → q.p.ρ ≤ s.ρ →
      q.p.R ≤ min (radius s) s.ρ → Nonempty (Geometry s q U (m.working hr₀ eq dom hc))

/-- B95. Fix the mean chart and the common initial ball first. For each
large B use the explicit strip constants and one tolerance for every
scheme, profile, reached window, and pair of sound and contact caps. -/
theorem finiteConstruction {gas : G.Regular base} {line : LineTheory G base}
    (build : Constructions gas line) : FiniteConstruction gas line := by
  let m := gas.solver
  obtain ⟨V,hV,C,chart⟩ := gas.exists_chartBounds
  obtain ⟨r₀,hr₀,sub⟩ := nhds_basis_closedBall.mem_iff.mp hV
  obtain ⟨r₁,hr₁,supply⟩ := build
  refine ⟨min r₀ r₁,lt_min hr₀ hr₁,?_⟩
  intro r hr hsub box
  let s := (SoundChoice.choose m (line.fans r hr)).boost
  let p := plan s
  obtain ⟨γ₀,hγ₀,draw⟩ := supply r hr (hsub.trans (min_le_right _ _)) box
  -- The initial state and the variation at every capped restart share this ball.
  let γ := min (min r γ₀) (radius s / (2*(C^2+1)))
  have positive := radius_pos s
  have hγ : 0 < γ := lt_min (lt_min hr hγ₀) (by positivity)
  have domain : γ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have data : γ ≤ γ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have le : γ ≤ radius s / (2*(C^2+1)) := min_le_right _ _
  have bound := (le_div_iff₀ (by positivity)).mp le
  have size : γ ≤ radius s := by
    linarith only [bound,hγ,mul_nonneg hγ.le (sq_nonneg C)]
  have fit : C^2*(γ+γ) ≤ radius s := by linarith only [bound,hγ]
  refine ⟨γ,hγ,p.longPlan.B₀,p.longPlan.one,?_⟩
  intro B hB
  obtain ⟨δ,hδ,physical⟩ := p.choose_physical hB s.radius s.constants.gain
  let ε := min (min (radius s) s.ρ) (min δ (cap m γ))
  have he : 0 < ε := lt_min (lt_min positive s.radius) (lt_min hδ (cap_pos m hγ))
  refine ⟨p.strip hB s.c₁ge s.radius,rfl,ε,he,?_⟩
  intro d A H q localData hc eq dom eB time step speed hX hY cost entropy ampl limit
    gain hR hsmall _ u hu U S mx
  change q.p.B = B at eB
  subst B
  obtain ⟨f⟩ := draw u (hu.mono data) U S mx d A H q localData hc eq dom speed
    gain hB limit (hR.trans (min_le_left _ _))
  have init (z : ℝ) : u z ∈ q.p.domain := by
    rw [dom]
    exact mem_closedBall.mpr ((hu.2.1 z).trans domain)
  have range : ∀ t, PeriodBV (U t) → ∀ z, U t z ∈ closedBall base r := by
    rw [← dom]
    exact mx.range localData.states init
  have inner : closedBall base r ⊆ V :=
    (closedBall_subset_closedBall (hsub.trans (min_le_left _ _))).trans sub
  refine ⟨s.observations box eq dom speed ampl limit f.draw ?_ ?_⟩
  · intro b k T hb hk small
    have mass := small.trans (show q.p.ρ ≤ s.ρ from limit)
    obtain ⟨scale,grid,_,state⟩ := s.caps hb hk mass
    exact f.pairs b k T ⟨scale,mass,grid,state⟩ small
  · intro x a k T hx ha hk small hT valid start caps g
    have tests : a+k ≤ min δ (cap m γ) :=
      small.trans (hsmall.trans (min_le_right _ _))
    obtain ⟨_,b,le,same,ready,scale,_,mass,grid,state⟩ :=
      physical a k ha hk (tests.trans (min_le_left _ _))
    refine f.window eq mx localData.states init time step hX hY cost entropy.ge
      hx small hT valid start caps ?_ le same ready ⟨scale,mass,grid,state⟩ g
    intro t ht hw
    refine launch s chart hr inner (box.trans m.frozenBox.inside) mx hu range size fit
      (add_nonneg hx ht.1) (valid t ht) ?_
    rw [← eq]
    exact (add_le_add hw.1 hw.2).trans (tests.trans (min_le_right _ _))

/-- The conditional mass-coordinate conclusion with the geometric inputs above. -/
theorem full_euler_periodic {gas : G.Regular base} {line : LineTheory G base}
    (slice : CylinderSlicing) (build : Constructions gas line) : CombinedClaim G base :=
  PeriodicEuler.full_euler_periodic gas line slice (finiteConstruction build)

end JointChoice
end PeriodicEuler
end
end
