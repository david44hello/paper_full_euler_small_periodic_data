-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.DiagonalSolver
public import PeriodicEuler.SolverLip
public import PeriodicEuler.PhysicalCurves
public import PeriodicEuler.MeasuredRun
public import PeriodicEuler.RestartMesh

@[expose] public section
noncomputable section
open Metric Set MeasureTheory Filter
open scoped Topology ContDiff
namespace PeriodicEuler

/-- The same physical solver supplies the jump laws, the pressure
slopes, the signed sampling estimates, and the trace classification.
All statements are local, including agreement with the sound speed. -/
structure GasSolver (G : Gas) (base : State) where
  curves : LocalProfile.Curves G base
  hugoniot : PhysicalTimes.HugoniotCurves curves
  rare : ∀ᶠ q : ℝ × State in 𝓝 (0,base), 0 ≤ q.1 →
    (∫ p in pressure q.2..pressure q.2 + curves.z.dp q,
      (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = -q.1 ∧
    (∫ p in pressure q.2 - curves.w.dp q..pressure q.2,
      (G.soundSpeed (velocity base,p,entropy q.2))⁻¹) = q.1
  tangent : curves.Tangents
  smooth : curves.SmoothBranches
  factorZ : ContDiffAt ℝ ∞ curves.z.factor (0,base)
  factorW : ContDiffAt ℝ ∞ curves.w.factor (0,base)
  F : RiemannSolver
  solves : curves.Solves F
  box : MeasuredBox F base
  radius : ℝ
  positive : 0 < radius
  inside : radius ≤ box.radius
  speed : ∀ y ∈ closedBall base radius, F.speed y = G.soundSpeed y
  L : ℝ
  K : ℝ
  sampling : Sampling.RiemannChart F (closedBall base radius) L K
  c : ℝ
  C : ℝ
  B : ℝ
  J : ℝ
  M : ℝ
  D : ℝ
  one : 1 ≤ J
  cube : 1 ≤ D
  estimates : PhysicalTimes.Local G F (closedBall base radius) c C B J M D

variable {G : Gas} {base : State}

theorem Gas.Regular.local_solver (gas : G.Regular base) : Nonempty (GasSolver G base) := by
  obtain ⟨a,hug,rare,tan,hz,hw,hp,branches⟩ := gas.exists_physical_data
  obtain ⟨F,sol⟩ := a.exists_solver gas
  obtain ⟨box⟩ := MeasuredBox.exists_box gas sol
  obtain ⟨L,_,U,hU,diff,lb,lk⟩ := sol.solver_fderiv_lipschitz gas hp hz hw
  have hd : ∀ᶠ q in 𝓝 (base, base), DifferentiableAt ℝ (Function.uncurry F.k) q :=
    (eventually_mem_set.mpr hU).mono fun q hq => (diff q hq).2.differentiableAt one_ne_zero
  obtain ⟨r,hr,K,_,sample⟩ := sol.riemannChart_of_diff gas tan hd hU hU lb lk
  obtain ⟨r',hr',c,C,B,J,M,D,h,hJ,_,hD⟩ := hug.localEstimates gas sol
  obtain ⟨z,hz',range⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (closedBall_mem_nhds base hr) (closedBall_mem_nhds base hr'))
      sol.speed)
  let R := min z box.radius
  have sub := closedBall_subset_closedBall (x := base) (min_le_left z box.radius)
  refine ⟨⟨a,hug,rare,tan,branches,hz,hw,F,sol,box,R,lt_min hz' box.positive,min_le_right _ _,
    fun _ hx => (range (sub hx)).2,_,_,sample _ (fun _ hx => (range (sub hx)).1.1)
      (convex_closedBall base R),c,C,B,J,M,D,hJ,hD,?_⟩⟩
  exact h.restrict (zero_lt_one.trans_le hJ) isClosed_closedBall (fun _ hx =>
    (range (sub hx)).1.2)

namespace GasSolver
variable (m : GasSolver G base)

/-- Realize a sampling plan for each BV profile in the chosen ball,
avoiding any prescribed null set and at any positive vanishing mesh. -/
theorem plan {u : Profile} (hu : PeriodBV u) (inside : ∀ x, u x ∈ closedBall base m.radius)
    {η : ℕ → ℝ} (he : ∀ n, 0 < η n) (vanish : Tendsto η atTop (𝓝 0))
    {bad : Set Circle} (null : volume bad = 0) :
    ∃ p : Sampling.Plan m.F u, p.η = η ∧ p.bad = bad ∧ p.L = m.L ∧ p.K = m.K ∧
      ∀ n i, i ≤ (p.grid n).grid.n → ContinuousAt u ((p.grid n).grid.cut i) :=
  Sampling.Plan.exists_plan m.estimates.solver m.estimates.nonneg m.sampling
    hu inside he vanish null

/-- Assume the input is a BV profile in the small chart. On the
resulting meshes, all three signed bounds and the initial L¹ limit
hold at once, uniformly across the choice of periodic seam. -/
theorem sampling_sequence {u : Profile} (hu : PeriodBV u)
    (inside : ∀ x, u x ∈ closedBall base m.radius) {η : ℕ → ℝ} (he : ∀ n, 0 < η n)
    (vanish : Tendsto η atTop (𝓝 0)) {bad : Set Circle} (null : volume bad = 0) :
    ∃ p : Sampling.Plan m.F u, p.η = η ∧ p.bad = bad ∧ p.coeff = 2*m.L*m.K^2 ∧
      (∀ n, Sampling.SignedSamples (p.grid n).mesh (Sampling.packet (p.sampled n))
        (Sampling.packet p.exact) p.W p.coeff (η n)) ∧
      (∀ n, Drift.Cells u (p.sample n) (η n)) ∧
      Tendsto (fun n => FrontConvergence.gap 0 1 (p.sample n) u) atTop (𝓝 0) := by
  obtain ⟨p,rfl,hbad,hL,hK,_⟩ := m.plan hu inside he vanish null
  exact ⟨p,rfl,hbad,by rw [Sampling.Plan.coeff,hL,hK],p.signed,
    fun n => (p.grid n).cells,p.initial⟩

end GasSolver

/-- No data on the initial profile or the line evolution enter this choice. -/
def Gas.Regular.solver (h : G.Regular base) : GasSolver G base :=
  h.local_solver.some

end PeriodicEuler
end
end
