-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Statements
public import PeriodicEuler.PulseExample

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler

/-- Arbitrarily small velocity pulses for the exponential gas. For each
eligible peak threshold B, the same global flow has an exact positive
initial cluster at every threshold b ≥ 1 and a quadratic peak sum at B. -/
theorem pulseGlobal (line : CauchyTheory expGas expGasBase) (bv : RectBV.Theory) :
    ∃ (m : GasSolver expGas expGasBase) (L : LineInput expGas expGasBase) (r : ℝ),
      0 < r ∧ r ≤ m.radius ∧ FromCauchy L ∧
      ∃ γ > (0 : ℝ), γ ≤ r ∧ ∃ B₀ ≥ (1 : ℝ), (∀ B ≥ B₀, ClusterOn L m.F γ B) ∧
      ∃ C E A : ℝ, 0 < C ∧ 0 < E ∧ 0 < A ∧
      ∀ B ≥ B₀, ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) ε,
        let u := pulseProfile expGasBase δ
        Small expGasBase u δ ∧ u 0 ≠ u (1/2) ∧ m.F.OnProfile u m.B m.D ∧
        ∃ U : Flow, MaximalFlow L u U (Ici 0) ∧ AsymptoticsOn m u U r C E δ ∧
          soundMass (m.F.W U) 0 = δ ∧ m.F.K U 0 = 0 ∧
          (∀ b ≥ (1 : ℝ), clusterSize (m.F.W U) b 0 = δ^3 / 16 ∧
            0 < clusterSize (m.F.W U) b 0) ∧
          (∀ t ≥ 0, WaveBounds (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) t) ∧
          (∀ T ≥ 0, Controlled expGas U (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) T) ∧
          ClusterEstimates U (m.F.W U) B c c' (A*δ) (A*δ) δ (Ici 0) (Ici 0) ∧
          (∑' n, unitPeaks (m.F.W U) B (Ici 0) n) ≤ c' * (1 + A^3) * δ^2 := by
  obtain ⟨m,L,r,hr,room,linked,_,_,γ,hγ,fit,B₀,hB₀,clusters,d,C,E,A,_,_,hC,hE,hA,
    dB,c,c',sizes,run⟩ := globalClusters expGas_regular line bv
  obtain ⟨p,hp,small,pulse⟩ := m.pulse_exact
  refine ⟨m,L,r,hr,room,linked,γ,hγ,fit,B₀,hB₀,clusters,C,E,A,hC,hE,hA,?_⟩
  intro B hB
  obtain ⟨hdB,le,hc,hc'⟩ := sizes B hB
  refine ⟨c B,c' B,hc,hc',?_⟩
  intro ε hε
  obtain ⟨δ,hδ,size⟩ := exists_between (lt_min hε (lt_min hp hdB))
  rw [lt_min_iff, lt_min_iff] at size
  obtain ⟨ltε,ltp,ltB⟩ := size
  obtain ⟨hu,profile,total,contact,initial⟩ := pulse δ hδ ltp.le
  obtain ⟨U,mx,asym,caps,ctrl,peaks⟩ := run δ (ltB.le.trans le) _ hu
  refine ⟨δ,⟨hδ,ltε⟩,hu,pulseProfile_nonconstant expGasBase hδ,profile,
    U,mx,asym,?_,?_,?_,caps,ctrl,peaks B hB ltB.le⟩
  · simpa only [soundMass, RiemannSolver.W, mx.graph.initial] using total
  · simpa only [RiemannSolver.K, mx.graph.initial] using contact
  · intro b hb
    have lt : δ < b := (ltp.trans small).trans_le hb
    simpa only [clusterSize, RiemannSolver.W, mx.graph.initial, ite_eq_left lt] using initial b

end PeriodicEuler
end
end
