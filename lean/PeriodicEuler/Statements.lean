-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RectangleBound
public import PeriodicEuler.CauchyChoice
public import PeriodicEuler.JointGlobal

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
variable {G : Gas} {base : State}

/-- Global existence and the large-time bounds of Theorems 1.1, 5.4 and 5.5
for a regular gas given the Cauchy and planar BV theories. -/
theorem globalEuler (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    CombinedClaim G base := by
  exact existence_from_background gas (line.standard gas) bv.interior

/-- Theorems 4.1, 5.4 and 5.5 and Corollary 4.2 for a regular gas given
the Cauchy and planar BV theories. One choice of the
physical solver, line continuation and initial neighbourhood precedes
the threshold B. The bounds on the maximal trajectory use one entropy
limit and apply at every positive time. -/
theorem periodicEuler (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      ∃ γ > (0:ℝ), γ ≤ r ∧ ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn L m.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow L u U (Ici 0) ∧ AsymptoticsOn m u U r C E δ := by
  obtain ⟨theory,linked⟩ := line.choose gas
  obtain ⟨r,hr,room,γ,hγ,B₀,hB₀,clusters,d,C,E,hd,dγ,hC,hE,flow⟩ :=
    periodic_data gas theory bv.interior.cylinder
  exact ⟨gas.solver,theory.solver r hr,r,hr,room.trans gas.solver.frozenBox.inside,
    linked r hr,theory.confined r hr,min γ r,lt_min hγ hr,min_le_right _ _,B₀,hB₀,
    fun B hB => (clusters B hB).narrow (min_le_left _ _),min d r,C,E,lt_min hd hr,
    min_le_min dγ le_rfl,hC,hE,fun δ le => flow δ (le.trans (min_le_left _ _))⟩

/-- Given gas regularity and the Cauchy and planar BV theories,
the cluster sum on the global trajectory for each fixed large threshold
when the data size also fits that threshold. -/
theorem globalClusters (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      (∃ d ε c₀ H : ℝ, 0 < d ∧ d ≤ r ∧ d ≤ L.smallRadius ∧ 0 < ε ∧ 0 < c₀ ∧ 0 < H ∧
        ShortEntropyOn L m.F d ε c₀ H) ∧
      ∃ γ > (0:ℝ), γ ≤ r ∧ ∃ B₀ ≥ (1:ℝ), (∀ B ≥ B₀, ClusterOn L m.F γ B) ∧
      ∃ d C E A : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧ 0 < A ∧
      ∃ dB c c' : ℝ → ℝ,
      (∀ B ≥ B₀, 0 < dB B ∧ dB B ≤ d ∧ 0 < c B ∧ 0 < c' B) ∧
      ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
        ∃ U : Flow, MaximalFlow L u U (Ici 0) ∧ AsymptoticsOn m u U r C E δ ∧
          (∀ t ≥ 0, WaveBounds (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) t) ∧
          (∀ T ≥ 0, Controlled G U (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) T) ∧
          ∀ B ≥ B₀, δ ≤ dB B →
            ClusterEstimates U (m.F.W U) B (c B) (c' B) (A*δ) (A*δ) δ (Ici 0) (Ici 0) ∧
            (∑' n, unitPeaks (m.F.W U) B (Ici 0) n) ≤ c' B * (1 + A^3) * δ^2 := by
  obtain ⟨theory,linked⟩ := line.choose_short gas
  obtain ⟨r,hr,room,rest⟩ := periodic_joint_global gas theory bv.interior
  obtain ⟨h,d,ε,c₀,H,hd,bd,he,hc,hH,step⟩ := linked r hr
  exact ⟨gas.solver,theory.solver r hr,r,hr,room.trans gas.solver.frozenBox.inside,
    h,theory.confined r hr,⟨min d r,ε,c₀,H,lt_min hd hr,min_le_right _ _,
    (min_le_left _ _).trans bd,he,hc,hH,fun u hu => step u (hu.mono (min_le_left _ _))⟩,rest⟩

/-- Lemma 4.8 for a regular gas given the Cauchy theory.
The neighbourhood, size thresholds, time numerator
and coefficient are chosen before B. The solution exists throughout
the closed short step, including when the starting sound mass is zero. -/
theorem shortEntropy (gas : G.Regular base) (line : CauchyTheory G base) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      ∃ δ ε c₀ C : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ u : Profile, Small base u δ →
        ∃ U S, MaximalFlow L u U S ∧ soundMass (m.F.W U) 0 + m.F.K U 0 ≤ ε ∧
          ∀ t ∈ S, ∀ a k : ℝ, a+k ≤ ε →
            WaveBounds (soundMass (m.F.W U)) (m.F.K U) a k t →
            ∀ B ≥ (1:ℝ), Icc t (t + c₀ / B) ⊆ S ∧
              ∀ v ∈ Icc t (t + c₀ / B),
                VarLe (field U entropy v - field U entropy t)
                  (C * clusterSize (m.F.W U) B t) := by
  obtain ⟨theory,linked⟩ := line.choose_short gas
  let r := gas.solver.radius
  have hr := gas.solver.positive
  obtain ⟨h,d,ε,c₀,C,hd,bd,he,hc,hC,step⟩ := linked r hr
  refine ⟨gas.solver,theory.solver r hr,r,hr,le_rfl,h,theory.confined r hr,
    min d r,ε,c₀,C,lt_min hd hr,min_le_right _ _,he,hc,hC,?_⟩
  intro u hu
  have start := hu.mono (min_le_left d r)
  obtain ⟨U,S,mx⟩ := (theory.solver r hr).maximal start bd
  obtain ⟨init,run⟩ := step u start U S mx
  exact ⟨U,S,mx,init,fun t ht _ _ le bounds =>
    run t ht ((add_le_add bounds.1 bounds.2).trans le)⟩

end PeriodicEuler
end
end
