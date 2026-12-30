-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RestartDraw

@[expose] public section
noncomputable section
open Set MeasureTheory Metric
namespace PeriodicEuler

set_option autoImplicit false

variable {G : Gas} {base : State} {L : LineInput G base} {u : Profile}
  {U : Flow} {S : Set ℝ} {x y t : ℝ}

/-- A positive reached time witnesses a first line patch, including its
initial trace. Thus confinement also holds at zero. -/
theorem MaximalFlow.initial_range_of_pos {Ω : Set State} (mx : MaximalFlow L u U S)
    (states : LineRange L Ω) (ht : 0 < t) (reached : t ∈ S) : ∀ z, u z ∈ Ω := by
  refine mx.graph.induction_on (P := fun a => 0 < a → ∀ z, u z ∈ Ω)
    (fun h => (lt_irrefl _ h).elim) ?_ reached ht
  intro a ha ih _ _ _ patch _ _ _
  rcases (mx.graph.nonneg ha).eq_or_lt with zero | pos
  · subst a
    intro z
    have start : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    obtain ⟨V,hV,_,_,_,_,same⟩ := patch 0 start z
    change U (0+0) z = V 0 z at same
    rw [add_zero,mx.graph.initial] at same
    rw [same]
    exact states V hV 0 start z
  exact ih pos

/-- Restart weak balance at x along any reached prefix. If the last
patch straddles x, the patch from x already covers its endpoint. Later
patches join in the translated clock. -/
theorem MaximalFlow.regular_shift (mx : MaximalFlow L u U S)
    (small : Small base (U x) L.smallRadius) (ht : 0 ≤ t)
    (reached : x+t ∈ S) : RegularTime G (shift U x) t := by
  have hx := (mx.domain x).mp small.1
  have first : ∀ r ∈ Icc (0:ℝ) 1, RegularTime G (shift U x) r :=
    (mx.graph.periodic_patch L.weak hx small le_rfl).2.2
  suffices h : ∀ a ∈ S, x ≤ a → RegularTime G (shift U x) (a-x) by
    simpa only [add_sub_cancel_left] using h (x+t) reached (le_add_of_nonneg_right ht)
  intro a ha
  refine mx.graph.induction_on (P := fun b => x ≤ b → RegularTime G (shift U x) (b-x))
    (fun h => first _ ⟨sub_nonneg.mpr h,by linarith only [mx.graph.nonneg hx]⟩) ?_ ha
  intro b hb ih _ data size _ r hr endTime
  rcases le_total b x with before | after
  · exact first _ ⟨sub_nonneg.mpr endTime,by linarith only [hr.2,before]⟩
  rw [show b+r-x = b-x+r by ring]
  apply RegularTime.join (sub_nonneg.mpr after) hr.1 (ih after)
  have same : shift (shift U x) (b-x) = shift U b := by
    funext z
    simp only [shift,← add_assoc,add_sub_cancel]
  rw [same]
  exact (mx.graph.periodic_patch L.weak hb data size).2.2 r hr

namespace JointChoice

variable {m : GasSolver G base} {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
  {r a k T d A H : ℝ} {q : Scheme L d A H}

theorem Launch.lineSmall (h : Launch s U x) : Small base (U x) L.smallRadius :=
  h.small.mono (min_le_right _ _)

/-- At a window start x and a later capped start x+y, the latter
patch has precisely the line data for the relative time y. -/
theorem Launch.shifted (h : Launch s U (x+y)) (mx : MaximalFlow L u U S)
    (origin : Launch s U x) (hy : 0 ≤ y) : Launch s (shift U x) y := by
  refine ⟨h.small,?_,?_,h.profile⟩
  · simpa only [shift,add_assoc] using h.patch
  intro t ht
  have mem : x+t ∈ Icc (x+y) (x+y+1) := by
    rw [add_assoc]
    exact ⟨add_le_add_right ht.1 _,add_le_add_right ht.2 _⟩
  exact mx.regular_shift origin.lineSmall (hy.trans ht.1) ((mx.domain _).mp (h.valid _ mem).1)

/-- Exact data on the whole unit interval, including the part beyond
the observation window. Keep the actual line range for later tests. -/
structure ShiftReady (s : SoundChoice m fans) (U : Flow) (y r : ℝ) : Prop
    extends Launch s U y where
  box : r ≤ m.frozenBox.radius
  range : ∀ t ∈ Icc y (y+1), ∀ z, U t z ∈ closedBall base r
  simple : ∀ᵐ t : ℝ, t ∈ Icc y (y+1) → PhysicalTimes.Simple G m.F (U t)

theorem ShiftReady.inside (h : ShiftReady s U y r) (t : ℝ) (ht : t ∈ Icc y (y+1)) (z : ℝ) :
    U t z ∈ closedBall base m.frozenBox.radius :=
  closedBall_subset_closedBall h.box (h.range t ht z)

/-- Slice through x+y+1 on the original trajectory and pull the
exceptional set back by translation. Only the simple-jump proposition
needs the identification of the two Riemann solvers. -/
theorem Launch.shiftReady (h : Launch s U (x+y)) (origin : Launch s U x) (hy : 0 ≤ y)
    (mx : MaximalFlow L u U S) (line : LineBounds L) (slice : CylinderSlicing)
    (states : LineRange L q.p.domain) (box : r ≤ m.frozenBox.radius)
    (eq : q.solver = m.F) (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c) :
    ShiftReady s (shift U x) y r := by
  have hx := mx.graph.nonneg ((mx.domain _).mp origin.small.1)
  have start := add_nonneg hx hy
  have last := h.valid _ (right_mem_Icc.mpr (lt_add_one _).le)
  have initial := mx.initial_range_of_pos states (add_pos_of_nonneg_of_pos start zero_lt_one)
    ((mx.domain _).mp last.1)
  have inside := mx.range states initial
  have compact : IsCompact q.p.domain := by rw [dom]; exact isCompact_closedBall _ _
  have simple := Observations.simple (q := q) (m.working box eq dom hc) line slice compact
    mx start last (fun t _ ht => inside t ht.1)
  rw [eq] at simple
  have launch := h.shifted mx origin hy
  refine ⟨launch,box,?_,?_⟩
  · intro t ht z
    rw [← dom]
    exact inside (x+t) (launch.valid t ht).1 z
  filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae simple] with t ht
  intro mem
  exact ht ⟨add_le_add_right mem.1 _,by rw [add_assoc]; exact add_le_add_right mem.2 _⟩

/-- Retain the sampled grid and the chosen drivers along with the
line comparison. Both directions can use the same selected rows. -/
structure ShiftLaunch (s : SoundChoice m fans) (U : Flow) (y a k r : ℝ) where
  ready : ShiftReady s U y r
  formula : Sound.Formula L.toLineSolver
  mesh : Sampling.Plan m.F (U y)
  coeff : mesh.coeff = 2*m.L*m.K^2
  fine : ∀ n, mesh.η n ≤ 1
  runs : UnitRuns s U y a k mesh

namespace ShiftLaunch

/-- The run, error envelope and observed rows are definitionally
those of the chosen physical execution. -/
def input (h : ShiftLaunch s U y a k r) :
    RunInput L.toLineSolver m.F U (soundMass (m.F.W U)) (m.F.K U) y a k s.c₁ :=
  h.runs.restart.input h.formula.law h.formula.nonneg h.runs.cap h.ready.simple
    h.ready.toLaunch.lineSmall h.ready.patch h.ready.valid h.ready.inside

theorem selected (h : ShiftLaunch s U y a k r) :
    ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc y (y+1), Nonempty (h.input.Selected t ht) :=
  h.input.selected h.runs.cap.1 h.runs.cap.2

theorem chosen (m : GasSolver G base) (fans : LineModels L.toLineSolver)
    (formula : Sound.Formula L.toLineSolver) :
    let s := (SoundChoice.choose m fans).boost
    ShiftReady s U y r → Physical s a k →
    WaveBounds (soundMass (m.F.W U)) (m.F.K U) a k y →
    Nonempty (ShiftLaunch s U y a k r) := by
  intro s ready size cap
  have close (z : ℝ) : U y z ∈ closedBall base s.scale.launchBall :=
    mem_closedBall.mpr ((ready.small.2.1 z).trans (min_le_left _ _))
  obtain ⟨p,coeff,fine,⟨runs⟩⟩ := UnitRuns.chosen (U := U) (t := y) m fans
    ready.small.1 close size.scale.pos size.scale.nonneg size.grid cap
  exact ⟨⟨ready,formula,p,coeff,fine,runs⟩⟩

/-- Apply the launch hypothesis of the long window first at its origin,
then at any capped time y. In `Models.of_sequences` the latter cap is
`ord.2.1` and the run is `h.input` for the witness h supplied here. -/
theorem of_window (m : GasSolver G base) (line : LineTheory G base)
    {hr : 0 < r} {q : Scheme (line.solver r hr) d A H}
    (slice : CylinderSlicing) (mx : MaximalFlow (line.solver r hr) u U S)
    (box : r ≤ m.frozenBox.radius) (eq : q.solver = m.F)
    (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c) (hT : 0 < T) :
    let s := (SoundChoice.choose m (line.fans r hr)).boost
    Physical s a k →
    WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k x →
    (∀ t ∈ Icc (0:ℝ) T, WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k (x+t) →
      Launch s U (x+t)) →
    ∀ y ∈ Icc (0:ℝ) T, WaveBounds (soundMass (m.F.W U)) (m.F.K U) a k (x+y) →
      Nonempty (ShiftLaunch s (shift U x) y a k r) := by
  intro s size start launch
  have states : LineRange (line.solver r hr) q.p.domain := by
    rw [dom]
    exact line.confined r hr
  have origin : Launch s U x := by
    have atZero := launch 0 (left_mem_Icc.mpr hT.le)
    rw [add_zero] at atZero
    exact atZero start
  obtain ⟨K,hK,law⟩ := line.error r hr
  intro y hy cap
  have h := launch y hy (by rw [eq]; exact cap)
  exact chosen m (line.fans r hr) ⟨K,hK,law⟩
    (h.shiftReady origin hy.1 mx (line.bounds r hr) slice states box eq dom hc) size cap

/-- Move the entire model goal to the gas solver once, before introducing
the run and the selections that depend on it. -/
theorem models_iff {F : RiemannSolver} {P : Parameters} {Ω : Set State}
    {θ : ℝ} {c : CompressionLink.Constants} {p : Sound.Coefficients}
    (box : r ≤ m.frozenBox.radius) (eq : F = m.F) (dom : Ω = closedBall base r)
    (hc : P.c = m.c) (g : Graphs G U Ω x T) :
    WindowAssembly.Models (g.window (p := P) (m.working box eq dom hc)) a k θ c p ↔
      WindowAssembly.Models (g.window (p := P) (m.working box rfl dom hc)) a k θ c p := by
  subst F
  rfl

end ShiftLaunch
end JointChoice
end PeriodicEuler
end
end
