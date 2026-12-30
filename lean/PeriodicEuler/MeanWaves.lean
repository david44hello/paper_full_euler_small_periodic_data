-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasSolver
public import PeriodicEuler.Charts

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace PeriodicEuler
open Budget

variable {G : Gas} {V : Set State} {L : ℝ} {U : Flow} {t : ℝ}

private theorem near_of_initial {base : State} {δ b : ℝ} (hc : ChartBounds G V L)
    (hv : base ∈ V) (h0 : ∀ y, dist (U 0 y) base ≤ δ) (hV : ∀ x, U 0 x ∈ V)
    (ht : 0 ≤ t) (h : RegularTime G U t) (hW : ∀ x, U t x ∈ V)
    (hb : VarLe (U t) b) (x : ℝ) :
    dist (U t x) base ≤ L^2 * (δ + b) := by
  have hL := hc.positive.le
  have h1 : dist (conserved G (U t x)) (conservedMean G (U 0)) ≤ L * b :=
    dist_mean_of_osc h ht fun y _ =>
      (hc.forward _ (hW x) _ (hW y)).trans (mul_le_mul_of_nonneg_left (hb.osc h.1.1 x y) hL)
  have h2 : dist (conservedMean G (U 0)) (conserved G base) ≤ L * δ := by
    have hi : IntervalIntegrable (fun y => conserved G (U 0 y)) volume 0 1 := (components h.2.2.1 (left_mem_Icc.mpr ht)).1
    have hd : ‖∫ y in (0 : ℝ)..1, conserved G (U 0 y) - conserved G base‖ ≤
        L * δ * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y _
      rw [← dist_eq_norm]
      exact (hc.forward _ (hV y) _ hv).trans (mul_le_mul_of_nonneg_left (h0 y) hL)
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const] at hd
    simpa [dist_eq_norm,conservedMean] using hd
  refine (hc.backward _ (hW x) _ hv).trans ?_
  rw [show L^2 * (δ + b) = L * (L * b + L * δ) by ring]
  exact mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans (add_le_add h1 h2)) hL

/-- Lemma 2.2 for a regular gas, in terms of the wave measures of the
physical solver. Only the initial distance, not its variation, enters δ. -/
theorem GasSolver.near_waves {base : State} (m : GasSolver G base) :
    ∃ V ∈ 𝓝 base, ∃ C > (0:ℝ), ∀ U : Flow, ∀ t ≥ 0, RegularTime G U t →
      (∀ x, U 0 x ∈ V) → (∀ x, U t x ∈ V) →
      ∀ δ : ℝ, (∀ x, dist (U 0 x) base ≤ δ) →
        ∀ x, dist (U t x) base ≤ C * (δ + (soundMass (m.F.W U) t + m.F.K U t)) := by
  obtain ⟨V,hV,L,bounds⟩ := (m.estimates.regular base
    (mem_closedBall_self m.positive.le)).exists_chartBounds
  have hJ := zero_le_one.trans m.one
  have hL := bounds.positive
  have hD := zero_lt_one.trans_le m.cube
  have hr := m.positive
  let C := max (L^2 * (2*m.J+1)) (m.radius*m.D)
  have hC : 0 < C := (mul_pos hr hD).trans_le (le_max_right _ _)
  refine ⟨V ∩ closedBall base m.radius,inter_mem hV (closedBall_mem_nhds _ hr),C,hC,?_⟩
  intro U t ht reg data inside δ close x
  let w := soundMass (m.F.W U) t + m.F.K U t
  have hd := dist_nonneg.trans (close 0)
  have hw : 0 ≤ w := add_nonneg (soundMass_nonneg _ _) (m.F.K_nonneg _ _)
  change dist (U t x) base ≤ C * (δ + w)
  by_cases hs : m.D * w ≤ 1
  · have small : m.D * w^2 ≤ 1 := by
      have hw1 : w ≤ 1 := (le_mul_of_one_le_left hw m.cube).trans hs
      rw [sq,← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg hD.le hw) hw1).trans hs
    have profile := m.estimates.solver.onProfile hD.le reg.1 (fun y => (inside y).2)
    have hpair := profile.acoustic_varLe m.one (fun y => m.estimates.solver.lower _ (inside y).2)
      (fun y _ => m.estimates.solver.pressure _ (SolverEstimates.traces isClosed_closedBall
        reg.1 (fun z => (inside z).2) y) _ (inside y).2)
    have size : VarLe (U t) ((2*m.J+1) * w) := by
      have eq : w = profile.waves.total + profile.K := by
        unfold w soundMass
        rw [profile.W_eq,profile.K_eq]
      rw [eq]
      exact (MeasuredSlice.ofRiemann profile).size hD.le hJ small eq.ge hpair.1 hpair.2
    refine (near_of_initial bounds (mem_of_mem_nhds hV) close
      (fun y => (data y).1) ht reg (fun y => (inside y).1) size x).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hd hw))
    rw [mul_assoc,mul_add (2*m.J+1) δ w]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left hd (show 1 ≤ 2*m.J+1 by linarith only [hJ])) le_rfl)
      (sq_nonneg L)
  have large : 1 ≤ m.D * (δ + w) := (le_of_not_ge hs).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) hD.le)
  refine (mem_closedBall.mp (inside x).2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hd hw))
  rw [mul_assoc]
  exact le_mul_of_one_le_right hr.le large

end PeriodicEuler
end
end
