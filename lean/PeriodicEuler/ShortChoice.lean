-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BothFamilies
public import PeriodicEuler.DriverScale
public import PeriodicEuler.SqrtChart
public import PeriodicEuler.BackData
public import PeriodicEuler.LongChoice
public import PeriodicEuler.Theorem

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology
namespace PeriodicEuler
namespace ShortChoice

set_option autoImplicit false

/-! Numerical choices for the short strips of Section 4. The physical
grid, width bounds and chart are fixed before B. The density multiplier,
passage bounds and entropy coefficient are independent of B and of the
mesh. The number of steps enters only in the long estimates. -/

variable {G : Gas} {base : State} {m : GasSolver G base}

/-- For a SoundChoice s use ⟨s.scale, s.coeff, s.chart, rfl⟩. -/
structure Plan (m : GasSolver G base) where
  grid : Cycle.Scale m
  p : Sound.Coefficients
  chart : Width.PhysicalChart G base
  solver : p.solver = grid.C

namespace Plan

variable (q : Plan m) {B a k ε κ : ℝ}

theorem one : 1 ≤ q.grid.C := q.solver ▸ q.p.one

theorem pos : 0 < q.grid.C := zero_lt_one.trans_le q.one

/-- The two product estimates use A,K ≤ 1. All disjoint strips of
one family together have mass at most 2A. -/
def factors : EntropyStep.Factors where
  contact := 128 * q.grid.C ^ 2 + 2
  opposite := 8 * q.grid.C + 2
  massCap := 2
  jump := max m.D q.grid.C
  defect := 1 / 2
  dense := 864
  contact_nonneg := by positivity
  opposite_nonneg := by have := q.pos; positivity
  jump_nonneg := q.pos.le.trans (le_max_right _ _)
  dense_nonneg := by norm_num

def H := q.factors.coeff

theorem H_pos : 0 < q.H := by
  have jump : 0 < q.factors.jump := q.pos.trans_le (le_max_right _ _)
  have hc := q.factors.contact_nonneg
  have ho := q.factors.opposite_nonneg
  have hd := q.factors.dense_nonneg
  unfold H EntropyStep.Factors.coeff
  positivity

theorem H_nonneg : 0 ≤ q.H := q.H_pos.le

theorem hd : 864 ≤ q.factors.dense := le_rfl

theorem cost : q.factors.coeff ≤ q.H := le_rfl

theorem defect : 1/2 ≤ q.factors.defect := le_rfl

theorem large : 44 * q.grid.D.p.L ^ 2 ≤ q.factors.jump :=
  q.grid.physical.trans (le_max_right _ _)

/-- The solver and local replacement estimates in StripHistory.Observed
use a single cubic coefficient, even on a smaller closed state ball. -/
theorem observed {r : ℝ} (hr : r ≤ m.radius) :
    SolverEstimates m.F (closedBall base r) m.B m.J m.M q.factors.jump ∧
    Interaction.Scale q.grid.D.p.L (2 * q.grid.D.p.d) ∧
    44 * q.grid.D.p.L ^ 2 ≤ q.factors.jump ∧ 1/2 ≤ q.factors.defect :=
  ⟨m.estimates.solver.mono isClosed_closedBall (closedBall_subset_closedBall hr)
    (zero_lt_one.trans_le m.one) le_rfl le_rfl le_rfl (le_max_left _ _),
    q.grid.D.p.scale, q.large, q.defect⟩

theorem products {A K : ℝ} (ha : A ≤ 1) (hk : K ≤ 1) :
    64 * q.grid.C ^ 2 * (K + A ^ 3) + 2 * K ≤ q.factors.contact ∧
    8 * q.grid.C * A + 2 * A ≤ q.factors.opposite ∧ 2 * A ≤ q.factors.massCap := by
  have cube : A ^ 3 ≤ 1 := by
    simpa using (show Odd (3 : ℕ) from by decide).strictMono_pow.monotone ha
  simp only [factors]
  refine ⟨?_, ?_, by linarith only [ha]⟩
  · linarith only [hk, mul_le_mul_of_nonneg_left (add_le_add hk cube) (sq_nonneg q.grid.C)]
  · linarith only [ha, mul_le_mul_of_nonneg_left ha q.pos.le]

/-- Discharge both coefficient fields of StripProduct.Geometry from
the period control, without any assumptions on the selected strips. -/
theorem crossing {d : PrefixLink.CrossingGeometry.Diagram} {n : ℕ} {A K v : ℝ}
    (h : StripProduct.Control d n A K v q.grid.C) :
    64 * q.grid.C ^ 2 * (K + A ^ 3) + 2 * K ≤ q.factors.contact ∧
    8 * q.grid.C * A + 2 * A ≤ q.factors.opposite := by
  have a0 := (add_nonneg (Crossings.mass_nonneg _)
    (Crossings.mass_nonneg _)).trans (h.caps 0 (Nat.zero_le _)).1
  have k0 := (Crossings.mass_nonneg _).trans (h.caps 0 (Nat.zero_le _)).2
  have sub : A + K ≤ 1 := by
    linarith only [h.small, mul_le_mul_of_nonneg_right (one_le_pow₀ h.one (n := 2))
      (add_nonneg a0 k0)]
  obtain ⟨hc,ho,_⟩ := q.products ((le_add_of_nonneg_right k0).trans sub)
    ((le_add_of_nonneg_left a0).trans sub)
  exact ⟨hc,ho⟩

theorem massCap {ι ℓ : Type*} {w : SourceSplit.Window ι ℓ} {u : Dense.Run ι}
    {I : Finset ι} (h : w.Accounting u I) : 2 * w.A ≤ q.factors.massCap := by
  change 2 * w.A ≤ 2
  linarith only [h.A_bounds.2]

/-- A common upper speed for fronts and characteristics, and an upper
weight valid for both the chart and the sound model. -/
def speed := max q.grid.C q.chart.cMax
def weight := max q.p.W (Real.sqrt (q.chart.cMax / q.chart.cMin))
def passages := Width.LiveTransit.copies q.speed
def duration := 1 / q.chart.cMin
def rate := max q.p.rate (2 * ((q.passages : ℝ) * 2) / q.chart.cMin)

theorem speed_one : 1 ≤ q.speed := q.one.trans (le_max_left _ _)
theorem speeds : q.grid.c ≤ q.speed ∧ m.J ≤ q.speed ∧ q.chart.cMax ≤ q.speed := by
  have upper := q.grid.relative.trans (show q.grid.C ≤ q.speed from le_max_left _ _)
  exact ⟨(le_add_of_nonneg_right (zero_le_one.trans m.one)).trans upper,
    by linarith only [upper,q.grid.excess,q.grid.gap,m.one],le_max_right _ _⟩

theorem weight_pos : 0 < q.weight := q.p.weight.trans_le (le_max_left _ _)
theorem duration_pos : 0 < q.duration := one_div_pos.mpr q.chart.min_pos
theorem rate_nonneg : 0 ≤ q.rate := q.p.crossing.trans (le_max_left _ _)

/-- A contact passage of duration d has end width at most W times
the speed bound times d. This also covers a spatial interval of length
d and a point with d = 0. -/
def L := max q.speed (max (2 * q.weight * q.speed) (4 * q.p.C))
def Cstar := 24 * q.L
def c₀ := 1 / (48 * q.L)
def θ (B : ℝ) := q.c₀ / B

theorem L_one : 1 ≤ q.L := q.speed_one.trans (le_max_left _ _)
theorem L_pos : 0 < q.L := zero_lt_one.trans_le q.L_one
theorem star_pos : 0 < q.Cstar := by unfold Cstar; have := q.L_pos; positivity
theorem c₀_pos : 0 < q.c₀ := by unfold c₀; have := q.L_pos; positivity

theorem narrow : 12 * q.L * (1 / q.Cstar + 2 * q.c₀) ≤ 1 := by
  have := q.L_pos
  unfold Cstar c₀
  apply le_of_eq
  field_simp
  ring

theorem time (hb : 1 ≤ B) : 0 < q.θ B ∧ q.θ B ≤ 1 ∧ q.speed * q.θ B < 1 / 4 := by
  have hp := zero_lt_one.trans_le hb
  have ht := div_pos q.c₀_pos hp
  have bound : q.L * q.θ B ≤ 1 / 48 := calc
    _ ≤ q.L * q.c₀ := mul_le_mul_of_nonneg_left
      (div_le_self q.c₀_pos.le hb) q.L_pos.le
    _ = 1 / 48 := by have := q.L_pos; unfold c₀; field_simp
  exact ⟨ht, (le_mul_of_one_le_left ht.le q.L_one).trans
    (bound.trans (by norm_num)), (mul_le_mul_of_nonneg_right
      (le_max_left _ _) ht.le).trans_lt (bound.trans_lt (by norm_num))⟩

/-- The shortness field of Compete.Mesh, for every terminal prefix. -/
theorem short (hb : 1 ≤ B) {M : ℝ} (hm : M ≤ q.speed)
    {ds : List Backward.Slab} (ht : Backward.elapsed ds ≤ q.θ B) :
    M * Backward.elapsed ds < 1 / 2 :=
  (mul_le_mul hm ht (Backward.elapsed_nonneg _) (zero_le_one.trans q.speed_one)).trans_lt
    ((q.time hb).2.2.trans (by norm_num))

/-- Four rows per passage, plus the two-sound interactions. -/
def C := 4 * (q.passages : ℝ) * (2 + 256 * q.grid.C ^ 2) + 128 * q.grid.C
def C₁ := 8 * q.grid.C * q.C * q.duration

theorem C_pos : 0 < q.C := by unfold C; have := q.pos; positivity

/-- These tests on κ are independent of the density threshold. -/
structure Small (κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  trigger : q.C₁ * q.Cstar * κ ≤ 6
  absorb : 32 * q.C ^ 6 * κ ^ 3 ≤ 1
  transit : q.p.C * (q.rate * (5 * κ)) ≤ 1 / 2

private theorem small {f : ℝ → ℝ} {y : ℝ} (hf : ContinuousAt f 0) (hy : f 0 < y) :
    ∀ᶠ x in 𝓝[≥] (0:ℝ), f x ≤ y :=
  ((hf.tendsto.eventually_lt_const hy).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds

theorem eventually_small : ∀ᶠ x in 𝓝[≥] (0 : ℝ), q.Small x := by
  have h₁ : ∀ᶠ x in 𝓝[≥] (0:ℝ), q.C₁ * q.Cstar * x ≤ 6 :=
    small (f := fun x => q.C₁ * q.Cstar * x) (by fun_prop) (by norm_num)
  have h₂ : ∀ᶠ x in 𝓝[≥] (0:ℝ), 32 * q.C ^ 6 * x ^ 3 ≤ 1 :=
    small (f := fun x => 32 * q.C ^ 6 * x ^ 3) (by fun_prop) (by norm_num)
  have h₃ : ∀ᶠ x in 𝓝[≥] (0:ℝ), q.p.C * (q.rate * (5*x)) ≤ 1/2 :=
    small (f := fun x => q.p.C * (q.rate * (5*x))) (by fun_prop) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃] with x hx h₁ h₂ h₃ using ⟨hx,h₁,h₂,h₃⟩

def scale (hb : 1 ≤ B) (h : q.Small κ) (he : ε ∈ Ioc (0 : ℝ) 1) : Dense.Scale where
  B := B
  L := q.L
  c₀ := q.c₀
  Cstar := q.Cstar
  C₁ := q.C₁
  C := q.C
  κ := κ
  ε := ε
  hB := zero_lt_one.trans_le hb
  hL := q.L_pos.le
  hc := q.c₀_pos.le
  hstar := q.star_pos
  hC := q.C_pos.le
  hk := h.nonneg
  he := he.1
  he' := he.2
  narrow := q.narrow
  trigger := h.trigger
  absorb := h.absorb

/-- A run can be read on the local scales at arbitrary positive mesh.
The split only uses inequalities on the passage count and duration. -/
theorem constants {ι ℓ : Type*} {w : SourceSplit.Window ι ℓ} {u : Dense.Run ι}
    {I : Finset ι} (h : w.Accounting u I)
    {hb : 1 ≤ B} {hs : q.Small (k + a^2)} {he : ε ∈ Ioc (0 : ℝ) 1}
    (eq : u.toScale = q.scale hb hs he) (hk : 0 ≤ k)
    (sound : w.A ≤ 2*a) (contact : w.K ≤ 2*k + a^2)
    (solver : w.c ≤ q.grid.C) (count : w.count ≤ q.passages)
    (duration : w.H ∈ Icc 0 q.duration) : w.Constants u := by
  have hc := zero_le_one.trans h.hc
  have hC : u.C = q.C := congrArg Dense.Scale.C eq
  apply SourceSplit.Window.Constants.of_scale h hk (congrArg Dense.Scale.κ eq)
    sound contact duration.1
  · rw [hC]
    unfold C
    have hcount : (w.count : ℝ) ≤ q.passages := by exact_mod_cast count
    gcongr
  · rw [hC, show u.C₁ = q.C₁ from congrArg Dense.Scale.C₁ eq]
    unfold C₁
    have hpos := q.pos
    have hCpos := q.C_pos
    have hH := duration.1
    gcongr
    exact duration.2

/-- Uniform passage length bound from the minimum propagation speed. -/
theorem passage {t D : ℝ} (travel : q.chart.cMin * t ≤ D) :
    t ≤ q.duration * D := by
  rw [duration, div_mul_eq_mul_div, one_mul, le_div_iff₀' q.chart.min_pos]
  exact travel

/-- The same comparison handles the truncated contact strip up to its
first end. At later times the bound on the end width alone suffices. -/
theorem width (hb : 1 ≤ B) (h : q.Small (k + a^2)) (hk : 0 ≤ k)
    {s t d M : ℝ} {D : ℝ → ℝ} (r : Width.Run s t D)
    (span : t-s ≤ q.θ B) (hd : 0 ≤ d) (tip : D t ≤ q.weight * q.speed * d)
    (mass : r.Vstar ≤ M) (mesh : r.ε ≤ ε) (slope : r.C ≤ q.p.C)
    (budget : r.rate * r.κ ≤ q.rate * Sound.runScale a k) :
    r.Dstar ≤ q.L * (d + q.θ B * (M + ε)) := by
  have sub : Sound.runScale a k ≤ 5 * (k+a^2) := by
    unfold Sound.runScale
    linarith only [hk]
  have small : r.C * (r.rate * r.κ) ≤ 1/2 := calc
    _ ≤ q.p.C * (q.rate * (5 * (k+a^2))) :=
      mul_le_mul slope (budget.trans (mul_le_mul_of_nonneg_left sub q.rate_nonneg))
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) r.budget) r.speed.le)
          (add_nonneg r.contact (sq_nonneg _))) (q.p.lower.le.trans q.p.upper)
    _ ≤ _ := h.transit
  have h₀ : 0 ≤ t-s := sub_nonneg.mpr r.grid.time
  have h₁ := add_nonneg r.V_nonneg r.mesh
  have h₂ : 2 * q.weight * q.speed ≤ q.L :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 4 * q.p.C ≤ q.L := (le_max_right _ _).trans (le_max_right _ _)
  refine (r.backward small).trans ?_
  rw [mul_add q.L, ← mul_assoc q.L]
  refine add_le_add ?_ (mul_le_mul (mul_le_mul
    ((mul_le_mul_of_nonneg_left slope (by norm_num : (0:ℝ) ≤ 4)).trans h₃)
    span h₀ q.L_pos.le) (add_le_add mass mesh) h₁ (mul_nonneg q.L_pos.le (q.time hb).1.le))
  linarith only [tip, mul_le_mul_of_nonneg_right h₂ hd]

/-- The short-run density multiplier and split constants fix both
thresholds used by the two directions of the long estimate. -/
def back := max 1 (BackEvolution.coefficient q.p.c q.p.C q.p.W)
def front := LongChoice.forwardBound q.p.c q.p.C q.p.W
def longPlan : LongChoice.Plan := ⟨q.back, q.front, 1, zero_lt_one⟩

def M (B : ℝ) := 5 * (2 * max B 1 / q.c₀ + 1)

theorem M_nonneg (B : ℝ) : 0 ≤ q.M B := by
  have hc := q.c₀_pos
  have : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  unfold M
  positivity

def long (B : ℝ) := LongBudget.constants (q.M B) q.back (q.Cstar * B) B q.C₁ q.C
  (q.M_nonneg B) (le_max_left _ _)

theorem back_bound (B : ℝ) :
    BackEvolution.coefficient q.p.c q.p.C q.p.W ≤ (q.long B).H :=
  le_max_right _ _

theorem longScale {ι : Type*} {u : Dense.Run ι}
    {hb : 1 ≤ B} {hs : q.Small κ} {he : ε ∈ Ioc (0 : ℝ) 1}
    (eq : u.toScale = q.scale hb hs he) : LongBudget.Scale u (q.long B) κ := by
  have hB : u.B = B := congrArg Dense.Scale.B eq
  exact LongBudget.Scale.of_bounds (q.M_nonneg B) (le_max_left _ _)
    (congrArg Dense.Scale.κ eq) (by rw [hB, show u.Cstar = q.Cstar from
      congrArg Dense.Scale.Cstar eq]) hB.le (congrArg Dense.Scale.C₁ eq).le
      (congrArg Dense.Scale.C eq).le

theorem count (hb : 1 ≤ B) {N : ℕ} (hn : (N : ℝ) ≤ 2 / q.θ B + 1) :
    5 * (N : ℝ) ≤ (q.long B).M := by
  change 5 * (N : ℝ) ≤ q.M B
  rw [M, max_eq_left hb]
  rw [θ, div_div_eq_mul_div] at hn
  exact mul_le_mul_of_nonneg_left hn (by norm_num)

/-- Each step except possibly the last has length at least θ/2.
The same count works for chains of any duration up to one. -/
theorem count_steps (hb : 1 ≤ B) {N : ℕ} {T : ℕ → ℝ}
    (elapsed : T (N+1) - T 0 ≤ 1) (last : T N ≤ T (N+1))
    (steps : ∀ i < N, q.θ B / 2 ≤ T (i+1) - T i) :
    5 * ((N+1 : ℕ) : ℝ) ≤ (q.long B).M := by
  have length : (N : ℝ) * (q.θ B / 2) ≤ T N - T 0 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub]
      using (Finset.sum_le_sum (s := Finset.range N) fun i hi =>
        steps i (Finset.mem_range.mp hi))
  apply q.count hb
  rw [Nat.cast_add, Nat.cast_one, add_le_add_iff_right, le_div_iff₀ (q.time hb).1]
  linarith only [elapsed,last,length]

/-- A mesh from any physical sampling plan is eventually admissible.
For a positive sound cap it is simultaneously fine enough for the
prefix bootstrap and for all resolutions of the initial fans. -/
theorem fine {F : RiemannSolver} {v : Profile} (plan : Sampling.Plan F v)
    {cut e : ℝ} (ha : 0 < a) (hc : 0 < cut) (he : 0 < e) :
    ∀ᶠ n in atTop, plan.η n ∈ Ioc (0:ℝ) 1 ∧ plan.η n ≤ a^2 / 2 ∧
      Real.sqrt (plan.η n) ≤ cut ∧ ∀ (hist : PrefixLink.History) (fans : plan.Fans n hist),
        (LongBudget.Sample.ofPlan plan fans).cost ≤ e := by
  filter_upwards [plan.vanish.eventually (eventually_le_nhds zero_lt_one),
    plan.vanish.eventually (eventually_le_nhds (by positivity : 0 < a^2 / 2)),
    LongBudget.Sample.eventually_fine plan hc he] with n hn hs h
  exact ⟨⟨(plan.grid n).grid.positive,hn⟩,hs,h⟩

/-- The short and long parameters supplied to FiniteConstruction.
The sound construction supplies c₁ and ρ before B is chosen. -/
def strip (hb : q.longPlan.B₀ ≤ B) {c₁ ρ : ℝ} (h₁ : 1 ≤ c₁) (hρ : 0 < ρ) :
    StripConstants where
  B := B
  τ := q.longPlan.τ B
  θ := q.θ B
  X := q.longPlan.K
  Y := q.longPlan.A
  P := (q.long B).coeff
  H := q.H
  c₁ := c₁
  ampl := q.p.bound
  ρ := ρ
  hτ := (q.longPlan.time hb).1
  short := (q.longPlan.time hb).2.1
  hθ := (q.time (q.longPlan.one.trans hb)).1
  hH := q.H_nonneg
  c₁ge := h₁
  pos := q.p.bound_pos
  radius := hρ
  sign := q.longPlan.sign (c := q.long B) le_rfl

abbrev Lag (B κ t : ℝ) :=
  LongChoice.Data (q.long B) q.front B (q.longPlan.τ B) (q.long B).coeff
    q.longPlan.K q.longPlan.A κ t

/-- A single short entropy step needs no bound on the number of steps
in a unit interval and no choice of a forward lag. -/
structure ShortReady (B a k : ℝ) : Prop where
  threshold : 1 ≤ B
  sound : 0 ≤ a
  contact : 0 ≤ k
  dense : q.Small (k+a^2)
  small : 2*a + (2*k+a^2) ≤ q.p.radius

/-- Tests needed simultaneously at a pair of initial caps. The last
two smallness tests account for all the short steps up to unit time. -/
structure Ready (B a k : ℝ) : Prop where
  threshold : 1 ≤ B
  sound : 0 ≤ a
  contact : 0 ≤ k
  dense : q.Small (k+a^2)
  small : 2*a + (2*k+a^2) ≤ q.p.radius
  back : (q.long B).M * (k+a^2) ≤ q.p.radius
  front : (q.long B).M * (k+a^2) ≤
    Composite.Runs.threshold (5*q.p.rate) q.p.c q.p.C
  lags : ∀ t ∈ Icc (q.longPlan.τ B) (2*q.longPlan.τ B),
    Nonempty (q.Lag B (k+a^2) t)

/-- The positive cap is uniform in the lag, the sampling plans, the
test families and both orientations. The extra bound ρ can for instance
be the smaller physical cap used by the sound construction. -/
theorem choose (hb : q.longPlan.B₀ ≤ B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0:ℝ), ∀ a k : ℝ, 0 ≤ a → 0 ≤ k → a+k ≤ r →
      2*a + (2*k+a^2) ≤ ρ ∧ q.Ready B a k := by
  have ht := Composite.Runs.threshold_pos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) q.p.crossing) q.p.lower q.p.upper
  have admissible : ∀ᶠ x in 𝓝[≥] (0:ℝ),
      x ≤ 1 ∧ 3*x ≤ min ρ q.p.radius ∧
      (q.long B).M * x ≤ min q.p.radius (Composite.Runs.threshold (5*q.p.rate) q.p.c q.p.C) := by
    simp only [eventually_and]
    refine ⟨?_,?_,?_⟩
    all_goals
      apply small
      · fun_prop
      · simp [hρ,q.p.radius_pos,ht]
  have lags := q.longPlan.eventually (c := q.long B) hb le_rfl le_rfl le_rfl
  obtain ⟨d,hd,h⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (admissible.and (q.eventually_small.and lags))
  refine ⟨d/2, half_pos hd, ?_⟩
  intro a k ha hk hab
  have bound := hab.trans_lt (half_lt_self hd)
  obtain ⟨⟨one,cap,_⟩,_⟩ := h (show a+k ∈ Ico 0 d from ⟨add_nonneg ha hk,bound⟩)
  have sq : a^2 ≤ a := by
    simpa only [sq, mul_one] using
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hk).trans one) ha
  have κ : k+a^2 ∈ Ico 0 d := ⟨by positivity, by linarith only [sq,bound]⟩
  obtain ⟨⟨_,_,both⟩,dense,all⟩ := h κ
  have wide : 2*a + (2*k+a^2) ≤ min ρ q.p.radius :=
    (show 2*a + (2*k+a^2) ≤ 3*(a+k) by linarith only [sq,hk]).trans cap
  exact ⟨(le_min_iff.mp wide).1, q.longPlan.one.trans hb, ha, hk, dense,
    (le_min_iff.mp wide).2, (le_min_iff.mp both).1, (le_min_iff.mp both).2, all⟩

namespace ShortReady
variable {q} (h : q.ShortReady B a k)
include h

theorem unit : 32 * q.grid.C^2 * (2*a + (2*k+a^2)) ≤ 1 := by
  rw [← q.solver]
  exact q.p.small h.small

theorem amount : 2*a ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (by norm_num) h.sound, (le_add_of_nonneg_right
    (add_nonneg (mul_nonneg (by norm_num) h.contact) (sq_nonneg a))).trans
    (h.small.trans (min_le_left _ _))⟩

end ShortReady

namespace Ready
variable {q} (h : q.Ready B a k)
include h

theorem basic : q.ShortReady B a k :=
  ⟨h.threshold,h.sound,h.contact,h.dense,h.small⟩

theorem unit : 32 * q.grid.C^2 * (2*a + (2*k+a^2)) ≤ 1 := h.basic.unit

theorem amount : 2*a ∈ Icc (0:ℝ) 1 := h.basic.amount

theorem steps {N : ℕ} (hn : 5 * (N : ℝ) ≤ (q.long B).M) :
    N * Sound.runScale a k ≤ q.p.radius ∧
    N * (k+a^2) ≤ Composite.Runs.threshold (5*q.p.rate) q.p.c q.p.C := by
  have sub : Sound.runScale a k ≤ 5 * (k+a^2) := by
    unfold Sound.runScale
    linarith only [h.contact]
  have big := (mul_le_mul_of_nonneg_right hn h.dense.nonneg).trans h.back
  refine ⟨(mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg N)).trans ?_,
    (mul_le_mul_of_nonneg_right (by linarith only [hn,Nat.cast_nonneg (α := ℝ) N] :
      (N:ℝ) ≤ (q.long B).M) h.dense.nonneg).trans h.front⟩
  rw [← mul_assoc,mul_comm (N:ℝ)]
  exact big

theorem scale {ι : Type*} {u : Dense.Run ι} {he : ε ∈ Ioc (0:ℝ) 1}
    (eq : u.toScale = q.scale h.threshold h.dense he) :
    LongBudget.Scale u (q.long B) (k+a^2) := q.longScale eq

end Ready

/-- A positive sound allowance is needed for the sampled prefix even
when a = 0. In that case reserve half the admissible radius for it.
At positive a the exact cap is kept for all the long budgets. -/
theorem choose_physical (hb : q.longPlan.B₀ ≤ B) {ρ c₁ : ℝ} (hρ : 0 < ρ)
    (gain : 64 * q.grid.C^2 ≤ c₁) :
    ∃ r > (0:ℝ), ∀ a k : ℝ, 0 ≤ a → 0 ≤ k → a+k ≤ r →
      q.Ready B a k ∧ ∃ b, a ≤ b ∧ (0 < a → b = a) ∧ q.Ready B b k ∧
      OneStep.Scale b k c₁ ∧ PrefixLink.Constants q.grid.D.p.L (2*q.grid.D.p.d) q.grid.C c₁ ∧
      2*b + (2*k+b^2) ≤ ρ ∧ 2*b + (2*k+b^2) ≤ q.grid.Δ ∧ 2*b ≤ q.chart.δ := by
  have num : PrefixLink.Constants q.grid.D.p.L (2*q.grid.D.p.d) q.grid.C c₁ :=
    ⟨q.grid.D.p.scale, q.grid.physical, gain⟩
  have one := num.one.trans num.le
  have pos := zero_lt_one.trans_le one
  obtain ⟨d,hd,size⟩ := q.choose hb (lt_min hρ
    (lt_min q.grid.mass (lt_min q.chart.small_pos (by positivity : (0:ℝ) < 1/(132*c₁)))))
  refine ⟨d/2,half_pos hd,?_⟩
  intro a k ha hk h
  have sub := h.trans (half_le_self hd.le)
  let b := if 0 < a then a else d/2
  have data : a ≤ b ∧ 0 < b ∧ b+k ≤ d := by
    unfold b
    split
    · exact ⟨le_rfl,by assumption,sub⟩
    · exact ⟨(le_add_of_nonneg_right hk).trans h,half_pos hd,by linarith only [h,ha]⟩
  obtain ⟨cap,ready⟩ := size b k data.2.1.le hk data.2.2
  simp only [le_min_iff] at cap
  refine ⟨(size a k ha hk sub).2,b,data.1,fun h => ite_eq_left h,ready,
    ⟨data.2.1,hk,one,?_⟩,num,cap.1,cap.2.1,?_⟩
  · apply (le_div_iff₀' (by positivity : 0 < 132*c₁)).mp
    exact (show b+k ≤ 2*b+(2*k+b^2) by
      linarith only [data.2.1,hk,sq_nonneg b]).trans cap.2.2.2
  · linarith only [cap.2.2.1,hk,sq_nonneg b]

namespace ShortReady
variable {q}

/-- The window is supplied by the incidences and competitors in
Compete. Only the local count, duration and physical caps are read. -/
def windows (h : q.ShortReady B a k) {ι ℓ : Type*} {u : Dense.Run ι}
    {he : ε ∈ Ioc (0:ℝ) 1} (eq : u.toScale = q.scale h.threshold h.dense he)
    (w : Finset ι → SourceSplit.Window ι ℓ)
    (account : ∀ I, u.disjoint I → (w I).Accounting u I)
    (place : ∀ I, u.disjoint I → (w I).Placement u I)
    (bounds : ∀ I, u.disjoint I → (w I).A ≤ 2*a ∧ (w I).K ≤ 2*k+a^2 ∧
      (w I).c ≤ q.grid.C ∧ (w I).count ≤ q.passages ∧ (w I).H ∈ Icc 0 q.duration)
    (geometry : ∀ I, u.disjoint I → ∃ d : Compete.Scene (w I), d.Pool u I) :
    LongBudget.Windows ℓ u where
  window := w
  account := account
  place := place
  constants I hi := by
    obtain ⟨ha,hk,hc,hn,ht⟩ := bounds I hi
    exact q.constants (account I hi) eq h.contact ha hk hc hn ht
  geometry := geometry

end ShortReady

namespace Ready
variable {q}

/-- Use the same local source accounting on the long branch. -/
def windows (h : q.Ready B a k) {ι ℓ : Type*} {u : Dense.Run ι}
    {he : ε ∈ Ioc (0:ℝ) 1} (eq : u.toScale = q.scale h.threshold h.dense he)
    (w : Finset ι → SourceSplit.Window ι ℓ)
    (account : ∀ I, u.disjoint I → (w I).Accounting u I)
    (place : ∀ I, u.disjoint I → (w I).Placement u I)
    (bounds : ∀ I, u.disjoint I → (w I).A ≤ 2*a ∧ (w I).K ≤ 2*k+a^2 ∧
      (w I).c ≤ q.grid.C ∧ (w I).count ≤ q.passages ∧ (w I).H ∈ Icc 0 q.duration)
    (geometry : ∀ I, u.disjoint I → ∃ d : Compete.Scene (w I), d.Pool u I) :
    LongBudget.Windows ℓ u :=
  h.basic.windows eq w account place bounds geometry

variable {w : LongWindow.Window} {N : ℕ}

/-- After choosing the ordinary starts the numerical fields of the
backward construction hold for every terminal family. -/
theorem backward (h : q.Ready w.B w.a w.k) {X : FiniteStrips.Model}
    (ha : 0 < w.a) (last : X.T N = w.t) (duration : w.t - X.T 0 ∈ Ico (1/2) 1)
    (domain : Icc (X.T 0) w.t ⊆ w.domain)
    (ordinary : ∀ i < N, LongBudget.Ordinary w.W w.B w.domain (X.T i))
    (count : 5 * (N : ℝ) ≤ (q.long w.B).M) :
    BackData.Control w (q.long w.B) q.p X N :=
  ⟨last,duration,domain,ordinary,count,ha,h.contact,h.small,(h.steps count).1,q.back_bound _⟩

/-- A lag supplied by Ready.lags works for the forward physical model
on every admissible clock and at every subsequent mesh refinement. -/
def forward (h : q.Ready w.B w.a w.k) {t : ℝ} (d : q.Lag w.B w.κ t)
    (tr : Sound.Tracking) (T : ℕ → ℝ)
    (first : T 0 = w.t) (duration : T N - T 0 = t)
    (domain : Icc (T 0) (T N) ⊆ w.domain)
    (ordinary : ∀ i < N, LongBudget.Ordinary w.W w.B w.domain (T i))
    (count : 5 * (N : ℝ) ≤ (q.long w.B).M) :
    ForwardPartition.Control w d.coefficients (q.long w.B) (tr.model q.p w.a w.k T) N := by
  obtain ⟨width,decay,weight⟩ := d.control (lo := q.p.c) (C := q.p.C) (W := q.p.W) le_rfl
  refine ⟨first,duration.trans d.lag.symm,domain,ordinary,count,True.intro,rfl,?_,
    q.p.lower,5*q.p.rate,mul_nonneg (by norm_num) q.p.crossing,?_,(h.steps count).2,
    width,decay,weight⟩
  · simpa only [LongWindow.Window.A,one_pow] using pow_le_pow_left₀ h.amount.1 h.amount.2 2
  · exact ForwardPartition.runScale_le (X := tr.model q.p w.a w.k T) w h.contact
      q.p.crossing rfl

end Ready

/-- Upper bound for the end of a spatial strip or for the part after
the first end of a contact strip. For a point the gap vanishes. -/
theorem weighted {l r d : ℝ} {f : ℝ → ℝ} (hl : l ≤ r) (gap : r-l ≤ q.speed*d)
    (states : ∀ x ∈ Icc l r, f x ∈ Icc q.chart.cMin q.chart.cMax)
    (integral : IntervalIntegrable (fun x => Real.sqrt (q.chart.cMax / f x))
      MeasureTheory.volume l r) :
    Width.weighted q.chart.cMax f l r ≤ q.weight * q.speed * d := by
  rw [mul_assoc]
  exact (Width.weighted_bounds hl q.chart.min_pos states integral).2.trans
    (mul_le_mul (le_max_right _ _) gap (sub_nonneg.mpr hl) q.weight_pos.le)

/-- In the physical width run the transit budget follows from its
period, and the mass bound need only be checked on individual slices. -/
theorem live_width (h : q.ShortReady B a k)
    {s t d M : ℝ} {D : ℝ → ℝ} {U : Flow} {f : Width.FlightBounds}
    {period : Width.LiveTransit.Period f}
    (z : Width.LiveTransit.Data period U q.chart.cMin s t D)
    (solver : period.C ≤ q.speed) (sound : f.A = 2*a) (contact : period.K = 2*k+a^2)
    (slope : f.C ≤ q.p.C) (mesh : f.ε ≤ ε) (span : t-s ≤ q.θ B) (hd : 0 ≤ d)
    (tip : D t ≤ q.weight * q.speed * d) (mass : ∀ x ∈ Icc s t, z.run.Vw x ≤ M) :
    z.run.Dstar ≤ q.L * (d + q.θ B * (M + ε)) := by
  refine q.width h.threshold h.dense h.contact z.run span hd tip ?_ mesh slope ?_
  · apply z.run.supV.2
    rintro _ ⟨x,hx,rfl⟩
    exact mass x hx
  · have count : Width.LiveTransit.copies period.C ≤ q.passages := by
      unfold passages Width.LiveTransit.copies
      exact Nat.add_le_add_right (Nat.floor_mono (by linarith only [solver])) _
    have budget : z.run.rate ≤ q.rate := by
      change 2 * ((Width.LiveTransit.copies period.C : ℝ) * 2) / q.chart.cMin ≤ _
      apply le_trans _ (le_max_right _ _)
      have := q.chart.min_pos
      gcongr
    have scale : z.run.κ = Sound.runScale a k := by
      change period.K + f.A^2 = _
      rw [contact,sound]
      rfl
    rw [scale]
    have hk := h.contact
    exact mul_le_mul_of_nonneg_right budget (by unfold Sound.runScale; positivity)

/-- Assemble the short diagrams on the chosen mesh. The scale gives
both numerical identifications. The run and its histories must still
come from the same sequence of physical drawings. -/
def diagrams {line : Localize.LineSolver G base} {models : LineModels line}
    {U : Flow} {s : ℝ} {p : Parameters}
    (h : q.ShortReady p.B a k) (time : p.θ = q.θ p.B) (cost : q.H ≤ p.H)
    (seq : ShortSequence line models m.F U s)
    {ι labels : ℕ → Type} (u : ∀ n, Dense.Run (ι n))
    (same : ∀ n, ∃ he : seq.runs.mesh.η n ∈ Ioc (0:ℝ) 1,
      (u n).toScale = q.scale h.threshold h.dense he)
    (strips : ∀ᶠ n in atTop, Nonempty (LongBudget.Windows (labels n) (u n)) ∧
      ∀ I, (u n).Eligible I → Nonempty (Dense.Sections (u n)
        (ShortLink.arcSample (m.F.sounds (seq.V n s)).waves) ((u n).initial I)))
    (history : ∀ᵐ t : ℝ, t ∈ Ioo s (s + q.θ p.B) → ∀ᶠ n in atTop,
      Nonempty (StripHistory.Observed m.F q.factors (u n) (seq.V n s) (seq.V n t))) :
    ShortDiagrams line models m.F U s p where
  factors := q.factors
  seq := seq
  ι := ι
  labels := labels
  u := u
  time := time.le.trans (q.time h.threshold).2.1
  hd := q.hd
  cost := q.cost.trans cost
  size n := congrArg Dense.Scale.ε (same n).choose_spec
  strips := strips.mono fun n hn => ⟨congrArg Dense.Scale.B (same n).choose_spec,hn⟩
  history := by rw [time]; exact history

end Plan

namespace Sites
open PrefixLink.CrossingGeometry Family Crossings
open Width.LiveTransit (site site_sum)
open scoped Classical

/-! Reading the numerical fields of the short source account from the
period diagram. Use one contact label per stationary circular position.
An edit can include creation or cancellation at that position. -/

variable {D : Diagram} {n i : ℕ} {v : ℝ}

def signed (l : List Front) (x : ℝ) :=
  (l.map fun f => if Int.fract f.x = x then f.σ else 0).sum

theorem abs_signed (l : List Front) (x : ℝ) : |signed l x| ≤ site l x := by
  induction l with
  | nil => simp [signed,site]
  | cons f l ih =>
    simp only [signed,site,List.map_cons,List.sum_cons] at *
    exact (abs_add_le _ _).trans (add_le_add (by split <;> simp [Front.weight]) ih)

theorem signed_same {l r : List Front} (h : Same l r) (x : ℝ) :
    signed l x = signed r x := by
  simpa only [signed,List.map_map,Function.comp_def,Front.rep] using!
    (List.Perm.map (fun f : Front => if f.x = x then f.σ else 0) h).sum_eq

private theorem total {l : List ℝ} {k : ℝ}
    (h : (l : Multiset ℝ) = UnitInteractions.front k) : l.sum = k := by
  change Multiset.sum (l : Multiset ℝ) = k
  rw [h,UnitInteractions.front]
  split <;> simp_all

private theorem signed_packet (l : List Front) (x y : ℝ) {p : List ℝ} {k : ℝ}
    (h : (p : Multiset ℝ) = UnitInteractions.front k) :
    signed (packet y p ++ l) x = (if Int.fract y = x then k else 0) + signed l x := by
  by_cases e : Int.fract y = x <;>
    simp [signed,packet,Function.comp_def,e,total h]

private theorem flight (fixed : ContactRoster.Fixed D n) (hi : i < n) :
    D.start i contact = D.finish i contact := by
  apply List.map_congr_left
  intro f hf
  simp only [snapshot,fixed i hi f hf]

theorem edit (layout : D.Layout n) (fixed : ContactRoster.Fixed D n)
    (hi : i < n) (lab : D.Labels i) (x : ℝ) :
    signed (D.stage (i+1) contact) x - signed (D.stage i contact) x =
      if Int.fract (D.site i) = x then (D.event i).l - (D.event i).k else 0 := by
  rw [← signed_same (layout.after hi contact),signed_same (layout.launch i hi contact).same,
    flight fixed hi,signed_same (D.before i contact),Change.before,Change.after,
    signed_packet _ _ _ lab.l,signed_packet _ _ _ lab.k]
  split <;> ring

theorem incoming (layout : D.Layout n) (fixed : ContactRoster.Fixed D n)
    (hi : i < n) (lab : D.Labels i) :
    signed (D.stage i contact) (Int.fract (D.site i)) = (D.event i).k := by
  have read (l : List Front) (x : ℝ) : signed l (Int.fract x) = (localSigns x l).sum := by
    induction l with
    | nil => simp [signed,localSigns]
    | cons f l ih =>
      by_cases e : Int.fract f.x = Int.fract x <;>
        simp [signed,localSigns,atSite,e] at ih ⊢ <;> exact ih
  rw [signed_same (layout.launch i hi contact).same,flight fixed hi,read]
  exact total lab.k

/-- Only the identifications of the rosters, charges and disjoint cuts
remain. Both unit estimates, including the contact change bound, use
the physical schedule of the very same run. -/
theorem accounting {ι : Type*} {w : SourceSplit.Window ι ℝ} {u : Dense.Run ι}
    {J : Finset ι} (ctrl : StripProduct.Control D w.n w.A w.K v w.c)
    (fixed : ContactRoster.Fixed D w.n) (book : StripIncidence.Record D w.n)
    (events : w.event = D.event) (sound : w.sound = D.history.sounds)
    (contacts : ∀ i ≤ w.n, ∀ x ∈ w.contacts, w.k i x = signed (D.stage i contact) x)
    (vertex : w.r.vertex = book.vertex)
    (source : ∀ j ∈ J, u.S j = (w.P j).source w.n)
    (cuts : ∀ i < w.n, Charge.Strip.DisjointAt J w.P i) : w.Accounting u J := by
  let r := D.toRun w.n (fun _ => 0) 0
  have read : D.Reads r := D.reads_toRun _ _ _
  have fits : ∀ i ≤ r.last, r.Fits w.A w.K i := ctrl.caps
  have phys := Diagram.physical ctrl.layout ctrl.labels read
  have schedules := Diagram.schedules ctrl.layout read (le_refl w.n) fits ctrl.labels
    (ctrl.positive.trans_le ctrl.speed) (fun i hi _ => ⟨v,ctrl.positive,ctrl.motion i hi⟩)
  have cap := (ctrl.caps 0 (Nat.zero_le _)).2
  refine ⟨?_,?_,(mass_nonneg _).trans cap,ctrl.one,ctrl.small,?_,?_,?_,source,cuts⟩
  · rw [events,sound]
    exact phys.unitPrefix le_rfl fits ctrl.solver
  · rw [events]
    exact schedules.crossings
  · refine le_trans (Finset.sum_le_sum fun x hx => ?_) ((site_sum _ w.contacts).trans cap)
    rw [contacts 0 (Nat.zero_le _) x hx]
    exact abs_signed _ _
  · intro i hi
    rw [events]
    refine le_trans (Finset.sum_le_sum (g := fun x =>
      if Int.fract (D.site i) = x then (D.event i).M else 0) fun x hx => ?_) ?_
    · rw [contacts _ hi x hx,contacts _ hi.le x hx,edit ctrl.layout fixed hi (ctrl.labels i hi)]
      split <;> simp [UnitInteractions.Event.M]
    · rw [Finset.sum_ite_eq]
      split <;> first | exact le_rfl | exact abs_nonneg _
  · intro i hi
    rw [events,vertex]
    exact book.matchesEvent hi

/-- Reading the incoming contact and converting the geometric travel
bound to time leaves only the assignment of cuts to passages. -/
theorem placement (q : Plan m) {ι : Type*} {w : SourceSplit.Window ι ℝ}
    {u : Dense.Run ι} {J : Finset ι}
    (layout : D.Layout w.n) (fixed : ContactRoster.Fixed D w.n)
    (labels : ∀ i < w.n, D.Labels i)
    (events : w.event = D.event)
    (contacts : ∀ i ≤ w.n, ∀ x ∈ w.contacts, w.k i x = signed (D.stage i contact) x)
    (hit : ∀ x ∈ w.contacts, ∀ i ∈ w.hits x, Int.fract (D.site i) = x)
    (locate : ∀ j ∈ J, ∀ i < w.n, (w.P j).cut i ≠ ∅ → (w.event i).k ≠ 0 →
      ∃ p ∈ w.passages, i ∈ w.hits p.1 ∧ (w.inside p j i ∨ ∃ s, w.tip p s j = i))
    (duration : w.H = q.duration)
    (travel : ∀ p ∈ w.passages, ∀ j ∈ J, q.chart.cMin * w.length p j ≤ u.D j) :
    w.Placement u J where
  incoming x hx i hi := by
    have lt : i < w.n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [contacts i lt.le x hx,← hit x hx i hi,events]
    exact incoming layout fixed lt (labels i lt)
  locate := locate
  duration p hp j hj := by
    rw [duration]
    exact q.passage (travel p hp j hj)

end Sites

end ShortChoice
end PeriodicEuler
end
end
