-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ExactComparison
public import PeriodicEuler.FrozenFront

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
namespace PeriodicEuler
open FrontConvergence RunInput OneStep

variable {G : Gas} {base : State} {F : RiemannSolver} {u : Profile}
  {a k B C z H : ℝ} {box : MeasuredBox F base}

/-- Restrict the slope estimates and speed bounds to the box where
the physical formulas and the entropy Lipschitz estimate both hold. -/
def MeasuredBox.restrict (e : MeasuredBox F base) {r : ℝ} (hr : 0 < r) (le : r ≤ e.radius) :
    MeasuredBox F base where
  radius := r
  positive := hr
  B := e.B
  J := e.J
  M := e.M
  D := e.D
  slope := e.slope
  one := e.one
  nonneg := e.nonneg
  solver := e.solver.mono isClosed_closedBall (closedBall_subset_closedBall le)
    (zero_lt_one.trans_le e.one) le_rfl le_rfl le_rfl le_rfl
  separated x hx y hy := e.separated x (closedBall_subset_closedBall le hx)
    y (closedBall_subset_closedBall le hy)

/-- The graph equation uses the physical shock speed. The front speed
in the comparison path may be perturbed. Split rarefactions have the
exact invariant on each subinterval. -/
def PhysicalFront (G : Gas) (base : State) (w : Bool) (f : Front) : Prop :=
  match f.kind with
  | .shock σ v => σ < 0 ∧ velocity f.right - velocity f.left = σ ∧
      (if w then 0 < v else v < 0) ∧ EntropyProduction.RankineHugoniot G f.left f.right v
  | .rare σ _ _ => 0 ≤ σ ∧ velocity f.right - velocity f.left = σ ∧
      (∫ q in pressure f.left..pressure f.right,
        (G.soundSpeed (velocity base,q,entropy f.left))⁻¹) = (if w then σ else -σ)
  | _ => True

theorem PhysicalFront.signed {f : Front} {w : Bool} (h : PhysicalFront G base w f)
    (law : JumpLaw f B) (zero : f.extra = 0) :
    strength f = velocity f.right - velocity f.left := by
  cases he : f.kind with
  | shock | rare =>
    simp only [PhysicalFront,he] at h
    simpa only [strength,he] using h.2.1.symm
  | contact =>
    simp only [JumpLaw,he] at law
    simp [strength,he,law.1]
  | nonphysical =>
    simp only [Front.extra,he,dist_eq_zero] at zero
    simp [strength,he,zero]

structure PressureChart (G : Gas) {F : RiemannSolver} {base : State}
    (box : MeasuredBox F base) extends PressureLaw G box where
  A : ℝ
  hA : 0 ≤ A
  bound : ∀ x ∈ closedBall base box.radius, |(F.speed x)⁻¹| ≤ A
  front : ∀ (f : Front) (w : Bool), f.left ∈ closedBall base box.radius →
    f.right ∈ closedBall base box.radius → PhysicalFront G base w f →
      Row.PhysicalIncrement F base D w f

namespace FrozenFront.Box
variable {m : GasSolver G base} (b : FrozenFront.Box m)

def measured : MeasuredBox m.F base :=
  m.box.restrict b.positive (b.inside.trans m.inside)

def chart : PressureChart G b.measured where
  K := b.K
  D := b.D
  hK := b.hK
  hD := b.hD
  independent x hx := by
    have inside : x ∈ closedBall base m.radius := b.subset hx
    have hv : (velocity base,pressure x,entropy x) ∈ closedBall base m.radius := by
      rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq] at inside ⊢
      exact max_le (by simpa [velocity] using m.positive.le) (le_of_max_le_right inside)
    rw [m.speed _ hv,m.speed _ inside]
    rfl
  lip := b.lip
  shock _ hl _ hr _ := b.single_potential hl hr
  A := m.M
  hA := hM m
  bound := b.bound
  front f w hl hr h := by
    apply b.physicalIncrement_of_laws hl hr
    cases he : f.kind <;> simp only [PhysicalFront,he] at h ⊢
    · exact h
    · exact h.2.2

end FrozenFront.Box

/-- Error δ measures the actual finite row. The vanishing envelope
ε may be larger to absorb the inverse-speed multiplier. -/
structure RowReading (law : PressureChart G box) (r : Run) (p : Row)
    (t left C ε : ℝ) : Prop where
  inside : ∀ x, r.profile t x ∈ closedBall base box.radius
  distinct : Function.Injective (fun i => ((p.front i).x : Circle))
  states : ∀ i, (p.front i).left ∈ closedBall base box.radius ∧
    (p.front i).right ∈ closedBall base box.radius
  physical : ∀ i, PhysicalFront G base (p.family i) (p.front i)
  tolerance : ∃ δ, δ ≤ ε ∧ law.A * δ ≤ ε ∧ p.Represents r t left C δ

namespace RowReading

variable {law : PressureChart G box} {r : Run} {p : Row} {t left ε : ℝ}
  (data : RowReading law r p t left C ε)

include data in
theorem signed : Signed p := by
  obtain ⟨_,_,_,rep⟩ := data.tolerance
  exact fun i => (data.physical i).signed (rep.law i)

include data in
theorem pressure (room : law.room C) (per : Function.Periodic (r.profile t) 1)
    (h : r.sound t ≤ H) (z : ℝ) :
    ∃ d : Density, Pressure (d.slice (r.profile t) z) (p.lift z)
      (localPotential F base box.radius) C H ε := by
  obtain ⟨δ,he,ha,rep⟩ := data.tolerance
  have cap (i : Fin p.m) : (p.front i).sound ≤ 1 * H := by
    rw [one_mul]
    refine (Finset.single_le_sum (f := fun j => (p.front j).sound)
      (fun j _ => ?_) (Finset.mem_univ i)).trans (rep.sound.trans_le h)
    rw [sound_eq]
    exact abs_nonneg _
  refine rep.exists_pressure per data.distinct z box.positive.le data.inside
    law.hK law.lip law.hA law.bound law.hD ?_ cap le_rfl room.2.1 ?_ he ha
  · exact fun i => law.front _ _ (data.states i).1 (data.states i).2 (data.physical i)
  · simpa using room.2.2

end RowReading
end PeriodicEuler
end
end
