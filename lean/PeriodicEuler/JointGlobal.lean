-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Background

@[expose] public section
noncomputable section
open Set Filter Metric
namespace PeriodicEuler
set_option autoImplicit false

variable {G : Gas} {base : State}

theorem ClusterOn.narrow {L : LineInput G base} {F : RiemannSolver} {γ η B : ℝ}
    (h : ClusterOn L F γ B) (le : η ≤ γ) : ClusterOn L F η B := by
  obtain ⟨c,e,b,p,q,r,all⟩ := h
  exact ⟨c,e,b,p,q,r,fun a k d ha hk cap u hu =>
    all a k d ha hk cap u (fun x => (hu x).trans le)⟩

/-- Theorem 4.1 and Corollary 4.2 on the very trajectory giving the global
and large-time estimates. The wave caps hold at every time. The flow is
chosen once for the datum, and each threshold B has its own smallness
radius and constants for the half-line estimates. -/
theorem periodic_joint_global (gas : G.Regular base) (line : LineTheory G base)
    (bv : InteriorBV) :
    let F := gas.solver.F
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), γ ≤ r ∧ ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) F γ B) ∧
      ∃ d C E A : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧ 0 < A ∧
      ∃ dB c c' : ℝ → ℝ,
      (∀ B ≥ B₀, 0 < dB B ∧ dB B ≤ d ∧ 0 < c B ∧ 0 < c' B) ∧
      ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
        ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
          AsymptoticsOn gas.solver u U r C E δ ∧
          (∀ t ≥ 0, WaveBounds (soundMass (F.W U)) (F.K U) (A*δ) (A*δ) t) ∧
          (∀ T ≥ 0, Controlled G U (soundMass (F.W U)) (F.K U) (A*δ) (A*δ) T) ∧
          ∀ B ≥ B₀, δ ≤ dB B →
            ClusterEstimates U (F.W U) B (c B) (c' B) (A*δ) (A*δ) δ (Ici 0) (Ici 0) ∧
            (∑' n, unitPeaks (F.W U) B (Ici 0) n) ≤ c' B * (1 + A^3) * δ^2 := by
  obtain ⟨r,hr,inside,γ,hγ,B₀,hB₀,clusters,d,C,E,hd,fit,hC,hE,build⟩ :=
    periodic_data gas line bv.cylinder
  have wide := fun B hb => (clusters B hb).narrow (min_le_left γ r)
  unfold ClusterOn at clusters
  choose! c c' η valid using clusters
  let m := gas.solver
  -- Use the solver on every slice with variation radius one.
  let L := max 1 (max (2 + 2*m.B + m.M) (1 + m.D * (1 + 2*m.B)^3 * (1:ℝ)^2))
  let A := L*C
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 0 < A := mul_pos hL hC
  let D := min (min d r) (min 1 (1/C))
  have hD : 0 < D := lt_min (lt_min hd hr) (lt_min zero_lt_one (one_div_pos.mpr hC))
  let dB := fun B => min D (η B / (2*A))
  have sub : D ≤ min γ r := (min_le_left _ _).trans (min_le_min fit le_rfl)
  refine ⟨r,hr,inside,min γ r,lt_min hγ hr,min_le_right _ _,B₀,hB₀,wide,D,C,E,A,hD,sub,hC,hE,hA,dB,c,c',?_,?_⟩
  · intro B hB
    obtain ⟨hc,hc',hη,_⟩ := valid B hB
    exact ⟨lt_min hD (div_pos hη (by positivity)),min_le_left _ _,hc,hc'⟩
  intro δ hδ u hu
  obtain ⟨size,rest⟩ := le_min_iff.mp hδ
  have small := size.trans (min_le_left _ _)
  obtain ⟨h₁,hsize⟩ := le_min_iff.mp rest
  obtain ⟨U,mx,asym⟩ := build δ small u hu
  have tv : C*δ ≤ 1 := (le_div_iff₀' hC).mp hsize
  have bounds (t : ℝ) (ht : 0 ≤ t) :
      WaveBounds (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) t := by
    have mem (x : ℝ) : U t x ∈ closedBall base m.radius :=
      closedBall_subset_closedBall (inside.trans m.frozenBox.inside) (asym.confined t ht x)
    have profile := m.estimates.solver.onProfile m.estimates.nonneg (asym.global.1.2 t ht).1 mem
    rw [WaveBounds, soundMass, profile.W_eq, profile.K_eq, show A*δ = L*(C*δ) from mul_assoc _ _ _]
    exact profile.initial_bounds_of_invSpeed (asym.global.2 t ht) tv
      (fun x => m.estimates.solver.upper _ (mem x))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have ctrl (T : ℝ) (_ : 0 ≤ T) :
      Controlled G U (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) T :=
    ⟨fun t ht => asym.global.1.2 t ht.1, bounds 0 le_rfl,
      Eventually.of_forall fun t ht => bounds t ht.1⟩
  refine ⟨U,mx,asym,bounds,ctrl,?_⟩
  intro B hB hδB
  obtain ⟨_,hc',_,applyCluster⟩ := valid B hB
  have cap : 0 ≤ A*δ := mul_nonneg hA.le hu.2.2.1
  have total : A*δ + A*δ ≤ η B := by
    rw [← two_mul, ← mul_assoc]
    exact (le_div_iff₀' (by positivity : 0 < 2*A)).mp (le_min_iff.mp hδB).2
  have est := (applyCluster _ _ δ cap cap total u
    (fun x => (hu.2.1 x).trans (small.trans fit)) hu.2.1 U _ mx).2 ctrl
  -- Absorb the cubic contribution of the initial cap into the quadratic budget.
  have cube : δ^3 ≤ δ^2 := by
    rw [pow_succ δ 2]
    exact mul_le_of_le_one_right (sq_nonneg δ) h₁
  refine ⟨est,est.sharp.trans (est.budget.trans ?_)⟩
  rw [mul_assoc (c' B), add_mul, one_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left cube (pow_nonneg hA.le 3))) hc'.le

end PeriodicEuler
end
end
