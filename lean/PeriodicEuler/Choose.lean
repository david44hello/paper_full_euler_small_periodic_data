-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Inputs

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PeriodicEuler

/-- Local parameters for the geometry. The free thresholds in the
continuation and the initial-data radius have not yet been chosen. -/
structure Setup {G : Gas} {base : State} (L : LineInput G base) (d A H : ℝ) where
  param : Parameters
  solver : RiemannSolver
  V : Set State
  small : V ⊆ closedBall base d
  near : V ∈ 𝓝 base
  states : LineRange L V
  B : ℝ
  J : ℝ
  M : ℝ
  one : 1 ≤ J
  localEst : SolverEstimates solver V B J M param.D
  cost : H * (A * (2*J+1))^2 ≤ param.D
  c₁ : ℝ
  ampl : ℝ
  ρ : ℝ
  solverSize : 1 ≤ c₁
  pos : 0 < ampl
  radius : 0 < ρ
  sign : 0 ≤ sourceFactor param.X param.Y * param.P

variable {G : Gas} {base : State} {L : LineInput G base} {d A H : ℝ}

namespace Setup

def initialFactor (u : Setup L d A H) := max 2 (2 + 2*u.B + u.M)

/-- Only the parameters used in the strip and sampled-run conditions
are fixed here. The implication must hold for sufficiently small caps. -/
def Fits (u : Setup L d A H) (q : Scheme L d A H) : Prop :=
  q.p.toParameters = u.param ∧ q.p.domain = u.V ∧ q.solver = u.solver ∧
  q.p.M = u.ampl ∧ q.p.ρ ≤ u.ρ ∧ q.p.c₁ = u.c₁

private theorem radius_exists (u : Setup L d A H) {ε : ℝ} (he : 0 < ε) :
    ∃ R > 0, R ≤ ε ∧ R ≤ L.smallRadius ∧ (2*u.J + 1) * R ≤ L.smallRadius ∧
      u.param.D * R^2 ≤ 1 ∧ 1 + u.param.D * (1 + 2*u.B)^3 * R^2 ≤ 2 ∧
      6 * (sourceFactor u.param.X u.param.Y * u.param.P * R^3) ≤ 1 := by
  have helper {f : ℝ → ℝ} {b : ℝ} (hf : ContinuousAt f 0) (hb : f 0 < b) :
      ∀ᶠ z in 𝓝 (0:ℝ), f z ≤ b := (hf.tendsto.eventually_lt_const hb).mono fun _ h => h.le
  have hL := L.toLineSolver.smallRadius_pos
  have h : ∀ᶠ R in 𝓝 (0:ℝ), R ≤ ε ∧ R ≤ L.smallRadius ∧
      (2*u.J + 1) * R ≤ L.smallRadius ∧ u.param.D * R^2 ≤ 1 ∧
      1 + u.param.D * (1 + 2*u.B)^3 * R^2 ≤ 2 ∧
      6 * (sourceFactor u.param.X u.param.Y * u.param.P * R^3) ≤ 1 := by
    simp only [eventually_and]
    repeat' apply And.intro
    all_goals
      apply helper
      · fun_prop
      · norm_num [he,hL]
  exact ((show ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

theorem choose (u : Setup L d A H) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Scheme L d A H, LocalInput q ∧ u.Fits q ∧ q.room ∧ q.p.R ≤ ε ∧ q.p.r ≤ ε ∧
      q.p.d₀ ≤ ε ∧ 0 ≤ sourceFactor q.p.X q.p.Y * q.p.P ∧
      6 * (sourceFactor q.p.X q.p.Y * q.p.P * q.p.r^3) ≤ 1 := by
  obtain ⟨z,hz,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u.near
  have hd : 0 ≤ d := by
    have hp := u.small (mem_of_mem_nhds u.near)
    simpa only [mem_closedBall,dist_self] using hp
  obtain ⟨R,hR,hRz,hline,hlocal,hcube,hinit,hloss⟩ :=
    u.radius_exists (lt_min he hz)
  have hsr : R ≤ ε := hRz.trans (min_le_left _ _)
  let m := A^2*(2*u.J+1)
  have hm : 0 ≤ m := mul_nonneg (sq_nonneg _) (by linarith only [u.one])
  let ρ := min u.ρ (OneStep.radius R u.c₁ m)
  have hrad : 0 < ρ := lt_min u.radius
    (OneStep.radius_pos hR (zero_lt_one.trans_le u.solverSize) hm)
  let p : LocalScales := {
    toParameters := u.param, L := u.initialFactor, M := u.ampl, ρ := ρ,
    R := R, c₁ := u.c₁, J := 2*u.J+1, r₀ := min R ρ, domain := u.V,
    hL := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _),
    hM := u.pos, hρ := hrad, hR := hR, solver := u.solverSize, hr₀ := lt_min hR hrad, product := u.sign }
  obtain ⟨v,hV,ha,hp,hL,_,hM,hρ,hr,hc,hδ,hcap,hj,_⟩ := p.choose A
  have hr' : v.r ≤ R := hcap.trans (min_le_left _ _)
  have hδR : v.d₀ ≤ R := hδ.le.trans hr'
  have hd' : v.d₀ ≤ d := by
    have hmem : base + (v.d₀,0,0) ∈ closedBall base d := by
      apply u.small
      apply hsub
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,Prod.norm_def,Prod.norm_def,
        Real.norm_eq_abs,abs_of_pos v.initial]
      have hle := hδR.trans (hRz.trans (min_le_right _ _))
      simp [hle,hz.le]
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,Prod.norm_def,
      Real.norm_eq_abs,abs_of_pos v.initial] at hmem
    exact (le_max_left _ _).trans hmem
  have hparam : v.toParameters = u.param := hp
  have hD : v.D = u.param.D := congrArg Parameters.D hparam
  have hdom : v.domain = u.V := hV
  have hclip : closedBall base v.d₀ ⊆ v.domain := by
    rw [hdom]
    exact (closedBall_subset_closedBall (hδR.trans (hRz.trans (min_le_right _ _)))).trans hsub
  let q : Scheme L d A H := {
    p := v, solver := u.solver, B := u.B, J := u.J, M := u.M,
    inside := hdom.symm ▸ u.small, initial := hclip, small := hd',
    line := hδR.trans hline, scale := ha, cost := hD.symm ▸ u.cost,
    localSize := by rw [hr]; exact hlocal
    cubic := by rw [hD,hr]; exact hcube }
  have l : LocalInput q := by
    refine ⟨?_,?_,u.one,hj,?_,?_⟩
    · change LineRange L v.domain
      rw [hdom]
      exact u.states
    · change SolverEstimates u.solver v.domain u.B u.J u.M v.D
      rw [hdom,hD]
      exact u.localEst
    · exact (le_max_right _ _ : 2 + 2*u.B + u.M ≤ u.initialFactor).trans hL.ge
    · change 1 + v.D * (1+2*u.B)^3 * v.d₀^2 ≤ v.L
      rw [hD]
      have hd0 := zero_le_one.trans u.param.hD
      have hb := u.localEst.nonneg
      have hscale := pow_le_pow_left₀ v.initial.le hδR 2
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hscale
        (by positivity : 0 ≤ u.param.D * (1+2*u.B)^3)) _).trans
        (hinit.trans ((le_max_left _ _ : 2 ≤ u.initialFactor).trans hL.ge))
  have hsign : 0 ≤ sourceFactor v.X v.Y * v.P := by
    rw [hparam]
    exact u.sign
  have hs : q.room := by
    change v.ρ ≤ OneStep.radius v.R v.c₁ m ∧ v.d₀ ≤ v.ρ
    rw [hρ,hr,hc]
    exact ⟨min_le_right _ _,hδ.le.trans (hcap.trans (min_le_right _ _))⟩
  refine ⟨q,l,⟨hparam,hdom,rfl,hM,hρ.le.trans (min_le_left _ _),hc⟩,hs,hr.le.trans hsr,hr'.trans hsr,hδR.trans hsr,hsign,?_⟩
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.hr.le hr' 3) hsign
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  change 6 * (sourceFactor v.toParameters.X v.toParameters.Y * v.toParameters.P * R^3) ≤ 1
  rw [hparam]
  exact hloss

end Setup
end PeriodicEuler
end
end
