-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ContactInteraction
public import PeriodicEuler.TwoSounds

@[expose] public section
noncomputable section
open Metric Set
namespace PeriodicEuler
open UnitInteractions PhysicalTimes ContactInteraction

variable {G : Gas} {base : State} {m : GasSolver G base}
  {x y u v l C : ℝ}

private theorem opposite (h : Event.Solver C ⟨x,0,y,0,u,v,l⟩) :
    |u - x| + |v - y| + |l| ≤ C * |x*y| * (x^2+y^2) := by
  cases h with
  | different _ _ he => exact he
  | contact _ hy hs hk =>
    change y = 0 at hy
    subst y
    simp only [zero_mul,mul_zero,abs_zero,sub_zero] at hs hk ⊢
    exact add_nonpos hs hk
  | same hy _ he =>
    change y = 0 at hy
    subst y
    simpa using he

private theorem merged (h : Event.Solver C ⟨x,y,0,0,u,v,l⟩) :
    |u - (x+y)| + |v| + |l| ≤ C * |x*y| * (|x|+|y|) := by
  cases h with
  | same _ _ he => exact he
  | contact hy _ hs hk =>
    change y = 0 at hy
    subst y
    simp only [zero_mul,mul_zero,abs_zero,add_zero,sub_zero] at hs hk ⊢
    exact add_nonpos hs hk
  | different hy _ he =>
    change y = 0 at hy
    subst y
    simpa using he

/-- Lemma 2.1 for both transmitted families and both orders of a
sound-contact interaction. All new strengths are read from the actual
solution of the Riemann problem between the two outer states. -/
structure InteractionBounds (m : GasSolver G base) (C : ℝ) (a b d : State) : Prop where
  wContact : ∀ x k : ℝ, a = wStart m.curves (x,b) → Jump b d k →
    |m.F.β a d - x| + |m.F.α a d| ≤ C * |k*x| ∧ |m.F.k a d - k| ≤ C * |k| * |x|^3
  contactZ : ∀ k x : ℝ, Jump a b k → d = zEnd m.curves (x,b) →
    |m.F.α a d - x| + |m.F.β a d| ≤ C * |k*x| ∧ |m.F.k a d - k| ≤ C * |k| * |x|^3
  wz : ∀ x y : ℝ, a = wStart m.curves (x,b) → d = zEnd m.curves (y,b) →
    |m.F.β a d - x| + |m.F.α a d - y| + |m.F.k a d| ≤ C * |x*y| * (x^2+y^2)
  ww : ∀ x y : ℝ, a = wStart m.curves (x,b) → b = wStart m.curves (y,d) →
    |m.F.β a d - (x+y)| + |m.F.α a d| + |m.F.k a d| ≤ C * |x*y| * (|x|+|y|)
  zz : ∀ x y : ℝ, b = zEnd m.curves (x,a) → d = zEnd m.curves (y,b) →
    |m.F.α a d - (x+y)| + |m.F.β a d| + |m.F.k a d| ≤ C * |x*y| * (|x|+|y|)

/-- A common ball and constant for all three estimates. -/
theorem GasSolver.interactions (m : GasSolver G base) :
    ∃ r > 0, r ≤ m.radius ∧ ∃ K ≥ (1:ℝ), ∀ C ≥ K,
      ∀ a ∈ closedBall base r, ∀ b ∈ closedBall base r, ∀ d ∈ closedBall base r,
      InteractionBounds m C a b d := by
  obtain ⟨p⟩ := ContactInteraction.exists_box m
  obtain ⟨q⟩ := TwoSounds.exists_box m
  let K := max 1 (max (40 * p.L^2) (44 * q.L^2))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨min p.radius q.radius,lt_min p.positive q.positive,
    (min_le_left _ _).trans (p.le.trans p.inside),K,hK,?_⟩
  intro C hc a ha b hb d hd
  have hp : 40*p.L^2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hq : 44*q.L^2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have psub := closedBall_subset_closedBall (x := base) (min_le_left p.radius q.radius)
  have qsub := closedBall_subset_closedBall (x := base) (min_le_right p.radius q.radius)
  have h₁ : 2 * p.L ≤ C := by linarith only [p.scale.sq,hp,sq_nonneg p.L]
  refine ⟨?_,?_,fun _ _ hw hz => opposite (q.wz hq (qsub ha) (qsub hb) (qsub hd) hw hz),
    fun _ _ hu hv => merged (q.ww hq (qsub ha) (qsub hb) (qsub hd) hu hv),
    fun _ _ hu hv => merged (q.zz hq (qsub ha) (qsub hb) (qsub hd) hu hv)⟩
  · intro x k hw hk
    obtain ⟨sound,contact⟩ := p.w_contact_estimate (psub ha) (psub hb) (psub hd) hw hk
    exact ⟨sound.trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)),
      contact.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) (by positivity))⟩
  · intro k x hk hz
    obtain ⟨sound,contact⟩ := p.contact_z_estimate (psub ha) (psub hb) (psub hd) hk hz
    exact ⟨sound.trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)),
      contact.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) (by positivity))⟩

theorem Gas.Regular.binary_interactions (gas : G.Regular base) :
    ∃ r > 0, r ≤ gas.solver.radius ∧ ∃ K ≥ (1:ℝ), ∀ C ≥ K,
      ∀ a ∈ closedBall base r, ∀ b ∈ closedBall base r, ∀ d ∈ closedBall base r,
      InteractionBounds gas.solver C a b d :=
  gas.solver.interactions

end PeriodicEuler
end
end
