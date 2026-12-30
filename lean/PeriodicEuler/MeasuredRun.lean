-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CommonCuts
public import PeriodicEuler.LiftSum
public import PeriodicEuler.RowSum
public import PeriodicEuler.PotentialLip
public import PeriodicEuler.PressureSlopes
public import PeriodicEuler.Ordinary

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler
open OneStep Localize FrontConvergence

variable {G : Gas} {base : State} {F : RiemannSolver} {u : Profile} {U : Flow}
  {C s t b l c : ℝ} {L : LineSolver G base}

/-- The slope separation, the speed and the entropy factors on the
physical box for the one-step estimate. -/
structure MeasuredBox (F : RiemannSolver) (base : State) where
  radius : ℝ
  positive : 0 < radius
  B : ℝ
  J : ℝ
  M : ℝ
  D : ℝ
  slope : ℝ
  one : 1 ≤ J
  nonneg : 0 ≤ D
  solver : SolverEstimates F (closedBall base radius) B J M D
  separated : ∀ x ∈ closedBall base radius, ∀ y ∈ closedBall base radius,
    ∃ d e : ℝ, 0 ≤ d ∧ 0 ≤ e ∧ 2 ≤ slope * (d + e) ∧
      pressure y - pressure x = e * F.β x y - d * F.α x y

namespace MeasuredBox

theorem exists_box (gas : G.Regular base) {a : LocalProfile.Curves G base}
    (sol : a.Solves F) : Nonempty (MeasuredBox F base) := by
  obtain ⟨r,hr,C,_,hs⟩ := sol.separated gas
  obtain ⟨r',hr',B,J,M,D,hJ,_,hD,est,_⟩ := SolverEstimates.of_curves gas sol
  refine ⟨⟨min r r',lt_min hr hr',B,J,M,D,C,hJ,zero_le_one.trans hD,
    est.mono isClosed_closedBall (closedBall_subset_closedBall (min_le_right _ _))
      (zero_lt_one.trans_le hJ) le_rfl le_rfl le_rfl le_rfl,?_⟩⟩
  have sub := closedBall_subset_closedBall (x := base) (min_le_left r r')
  exact fun x hx y hy => hs x (sub hx) y (sub hy)

variable (e : MeasuredBox F base)

def fits (C : ℝ) := e.D ≤ C ∧ e.M ≤ C ∧ e.slope ≤ C

theorem exact (hc : e.fits C) (bv : PeriodBV (U t))
    (inside : ∀ x, U t x ∈ closedBall base e.radius) :
    RunInput.Exact F (U t) (soundMass (F.W U) t) (F.K U t) e.B C := by
  have h := (e.solver.mono isClosed_closedBall (Subset.refl _)
    (zero_lt_one.trans_le e.one) le_rfl le_rfl hc.2.1 hc.1)
  have m := h.onProfile (e.nonneg.trans hc.1) bv inside
  refine ⟨m,congrArg Waves.total m.W_eq,m.K_eq,fun x => h.upper _ (inside x),?_⟩
  intro x _
  obtain ⟨d,f,hd,hf,sep,eq⟩ := e.separated _
    (SolverEstimates.traces isClosed_closedBall bv inside x) _ (inside x)
  exact ⟨d,f,hd,hf,sep.trans (mul_le_mul_of_nonneg_right hc.2.2 (add_nonneg hd hf)),eq⟩

end MeasuredBox

namespace RunInput

/-- What remains of the pressure comparison once the signed sum has
been identified from the actual velocity traces. -/
structure Pressure (v : Limits.Slice) (μ : Limits.Sound) (φ : ℝ → ℝ → ℝ)
    (C H ε : ℝ) : Prop where
  primitive : Limits.Primitive v φ C
  oscillation : ∀ x y : ℝ, x < y → y - x ≤ 1 → |v.p y - v.p x| ≤ v.W.real (Ioc x y)
  mass : ∀ x y : ℝ, x < y → y - x ≤ 1 → v.W.real (Ioc x y) ≤ C * Limits.V μ (Ioc x y) + ε
  diff : ∀ x y : ℝ, x < y → y - x ≤ 1 →
    |μ true (Ioc x y) - μ false (Ioc x y) - v.integral v.S (Ioc x y)| ≤
      C * H^2 * Limits.V μ (Ioc x y) + ε

theorem Pressure.exact {a k B H z : ℝ} {D : Density} {φ : ℝ → ℝ → ℝ}
    {h : Exact F u a k B C} (q : Pressure (D.slice u z) (h.lift z) φ C H 0) :
    Limits.Comparison (D.slice u z) (h.lift z) φ C H 0 := by
  refine ⟨q.primitive,q.oscillation,q.mass,?_,q.diff⟩
  intro x y hxy _
  rw [h.lift_sum _ _ _ hxy.le]
  simp [Density.slice]

/-- Sound strengths on physical fronts are the signed changes of
velocity. Speed perturbations and nonphysical jumps are allowed. -/
def Signed (p : Row) : Prop := ∀ i, (p.front i).extra = 0 →
  strength (p.front i) = velocity (p.front i).right - velocity (p.front i).left

theorem Signed.bound {p : Row} (h : Signed p) (i : Fin p.m) :
    |strength (p.front i) - (velocity (p.front i).right - velocity (p.front i).left)| ≤
      (p.front i).extra := by
  by_cases he : (p.front i).extra = 0
  · rw [h i he,sub_self,abs_zero,he]
  have hm : strength (p.front i) = 0 ∧ (p.front i).extra = dist (p.front i).left (p.front i).right := by
    cases hh : (p.front i).kind <;> simp [strength,Front.extra,hh] at he ⊢
  rw [hm.1,zero_sub,abs_neg,hm.2,dist_comm,Prod.dist_eq,Real.dist_eq]
  exact le_max_left _ _

theorem Pressure.row {r : Run} {p : Row} {D : Density} {z x₀ H ε : ℝ} {φ : ℝ → ℝ → ℝ}
    (q : Pressure (D.slice (r.profile t) z) (p.lift z) φ C H ε)
    (rep : p.Represents r t x₀ C ε) (sig : Signed p) (per : Function.Periodic (r.profile t) 1) :
    Limits.Comparison (D.slice (r.profile t) z) (p.lift z) φ C H ε :=
  ⟨q.primitive,q.oscillation,q.mass,fun x y hxy _ => rep.lift_sum_le sig.bound per z x y hxy.le,
    q.diff⟩

end RunInput
end PeriodicEuler
end
end
