-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleDriver

@[expose] public section
noncomputable section
open Set Metric Filter
namespace PeriodicEuler
namespace Cycle

variable {G : Gas} {b : State} {m : GasSolver G b}

/-- Keep the crossing coefficient separate from the larger constant
in the stopping argument. In particular the latter may depend on the
former, on the residual speed, and on both local growth constants. -/
structure Scale (m : GasSolver G b) where
  D : FirstStep.Box m
  B : MixedFront.Box D.u
  γ : ℝ
  c : ℝ
  C : ℝ
  H : ℝ
  R : ℝ
  Δ : ℝ
  gap : 0 < γ
  floor : γ ≤ m.M⁻¹
  excess : m.J + γ ≤ c
  physical : 44 * D.p.L^2 ≤ C
  relative : c + m.J ≤ C
  room : R ∈ Ioc 0 (Mixed.radius D B)
  mass : 0 < Δ
  small : Finiteness.Smallness H Δ
  state : H * Δ ≤ R/8
  speed : C ≤ H
  jumps : 4 * C^2 ≤ H
  birth : D.u.K ≤ H
  transport : B.K * MixedLoad.coeff C ≤ H
  crossing : m.J * (8 * C) ≤ H
  rigid : c + 1 ≤ H

theorem scale_exists (m : GasSolver G b) : Nonempty (Scale m) := by
  obtain ⟨D⟩ := FirstStep.exists_box m
  obtain ⟨B⟩ := MixedFront.exists_box D.u
  have hm : 0 < m.M :=
    (inv_pos.mpr (zero_lt_one.trans_le m.one)).trans_le
      ((m.estimates.solver.lower b (mem_closedBall_self m.positive.le)).trans
        (m.estimates.solver.upper b (mem_closedBall_self m.positive.le)))
  let γ := m.M⁻¹
  let c := m.J + γ
  let C := max (44 * D.p.L^2) (c+m.J)
  let H := max 1 (max C (max (4*C^2) (max D.u.K
    (max (B.K * MixedLoad.coeff C) (max (m.J * (8*C)) (c+1)))) ))
  have least : 1 ≤ H := le_max_left _ _
  have pos := zero_lt_one.trans_le least
  let R := Mixed.radius D B
  have hr : 0 < R := Mixed.radius_pos _ _
  let Δ := min 1 (min (1/(128*H^2)) (R/8/H))
  have hd : 0 < Δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have sub : Δ ≤ 1/(128*H^2) := (min_le_right _ _).trans (min_le_left _ _)
  have size : Δ ≤ R/8/H := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨D,B,γ,c,C,H,R,Δ,inv_pos.mpr hm,le_rfl,le_rfl,
    le_max_left _ _,le_max_right _ _,⟨hr,le_rfl⟩,hd,⟨least,hd.le,min_le_left _ _,
      (le_div_iff₀' (by positivity)).mp sub⟩,(le_div_iff₀' pos).mp size,
      ?_,?_,?_,?_,?_,?_⟩⟩ <;> unfold H <;> simp [le_max_iff]

/-- All numerical choices up to the local script and label readout.
They work for every sufficiently fine signed sample, before any
interaction order or any speed perturbation has been chosen. -/
theorem Scale.prepare (p : Scale m) :
    ∃ ρ > 0, ∀ {u : Profile} (plan : Sampling.Plan m.F u),
      (∀ x, u x ∈ closedBall b ρ) → ∀ᶠ k in atTop, ∃ θ₀ > (0:ℝ),
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ A : Clock m,
        A.θ = θ ∧ A.ε = plan.η k ∧ A.D = p.D ∧ A.c = p.c ∧
        ∀ v, Clock.Book A v plan k p.H p.R p.Δ → ∃ h : Driver m plan k,
          h.A = A ∧ h.read = v ∧ Nonempty h.End :=
  Driver.prepare p.D p.B p.gap p.floor p.excess p.small p.room.1 p.state

end Cycle
end PeriodicEuler
end
end
