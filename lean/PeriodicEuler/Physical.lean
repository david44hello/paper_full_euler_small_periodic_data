-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.EntropySlice
public import PeriodicEuler.Production
public import PeriodicEuler.Shortening
public import PeriodicEuler.Ordinary
public import PeriodicEuler.SoundInputs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
open EntropySlice EntropyProduction Budget

/-- Slicing and jump-curve inputs for an actual time window. Time remains
in the original coordinates until after the entropy increment is proved. -/
structure JumpData (G : Gas) (U : Flow) (x T c : ℝ) where
  speed : ScalarField
  C : Curves
  Ω : Set State
  large : ℝ
  closed : IsClosed Ω
  law : ProductionLaw G Ω c large
  chain : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∃ D : Diffuse,
    Thermo G D ∧ BVChain (augment G U) C speed D (x+s) (x+t)
  slices : ∀ᵐ r : ℝ, r ∈ Icc x (x+T) → PhysicalSlice G Ω U speed r ∧ C.Covers U r

variable {G : Gas} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ}
  {p : Parameters} {x T c a k : ℝ}

def JumpData.shocks (d : JumpData G U x T c) :=
  (d.C.shocks U d.speed).translate x

theorem JumpData.production (d : JumpData G U x T c)
    (valid : ∀ r ∈ Icc (0:ℝ) T, RegularTime G U (x+r))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    d.shocks.OnInterval c s t ∧ d.shocks.ChainRule (shift U x) s t := by
  obtain ⟨D,gas,chain⟩ := d.chain s t hs hst ht
  have ht₀ := (valid s ⟨hs,hst.trans ht⟩).2.2.2
  have ht₁ := (valid t ⟨hs.trans hst,ht⟩).2.2.2
  have hr : ∀ᵐ r ∂volume.restrict (Icc (x+s) (x+t)), PhysicalSlice G d.Ω U d.speed r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [d.slices] with r h
    exact fun hm => (h ⟨by linarith [hm.1],by linarith [hm.2]⟩).1
  obtain ⟨prod,rule⟩ := chain.production_indexed gas ht₀ ht₁ d.law d.closed hr
  exact ⟨prod.translate,rule.translate⟩

theorem JumpData.sums (d : JumpData G U x T c) :
    ∀ᵐ r : ℝ, r ∈ Icc 0 T →
      d.shocks.cubes r = (Shocks.ofFlow U d.speed).cubes (x+r) := by
  filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae d.slices]
    with r hr
  intro hm
  exact d.C.cubes_eq (hr ⟨by linarith [hm.1],by linarith [hm.2]⟩).2

/-- Geometry for one family, with no cubic budgets for rarefactions
or sources assumed at the compression step. -/
structure Direction (p : Parameters) (μ : WaveMass) (κ P σ V L : ℝ) where
  const : CompressionLink.Constants
  ν : WaveMass
  g : Set ℝ
  good : Dense g
  atomless : NoAtoms (ν : Measure Circle)
  scale : const.Small p.B κ
  factor : const.coeff ≤ p.P
  part : ∀ j, WaveMass.amount ν j ≤ WaveMass.amount μ j
  backward : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ J, CompressionLink.GoodEnds g j ∧ 0 < WaveMass.amount ν j) →
    ∀ E : ℝ, 0 < E → Nonempty (CompressionLink.Backward const μ ν J κ P E)
  forward : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ J, p.B * j.length ≤ WaveMass.amount μ j) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Nonempty (CompressionLink.Forward ℕ const μ ν J p.B p.X p.Y σ κ P V L δ)

theorem Direction.runs {μ : WaveMass} {κ P σ V L : ℝ} (d : Direction p μ κ P σ V L)
    (hpeak : concentration μ p.B ≤ P) :
    HasRuns μ p.B p.X p.Y σ (p.P * κ^3 * P) V L := by
  have data : CompressionLink.AtTime d.const μ d.ν p.B κ P :=
    ⟨CompressionLink.GoodEnds d.g,d.scale,d.part,hpeak,
      CompressionLink.Shortening.of_dense d.atomless d.good,d.backward⟩
  exact data.hasRuns d.factor d.forward

/-- The value of the concentration at an ordinary time is controlled
simultaneously by every containing open time interval. -/
theorem peak_neighbours {D : Set ℝ} {g : ℝ → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hb : ∀ᵐ t : ℝ, t ∈ D → g t ≤ m) :
    ∀ᵐ t : ℝ, t ∈ D → g t ≤ peak g (window D (t-1) (t+1)) := by
  let small (q : ℚ) := window D (q-1/2) (q+1/2)
  have spec {I : Set ℝ} (hi : I ⊆ D) : IsPeak g I (peak g I) := by
    apply peak_spec hm
    filter_upwards [hb] with r hr using fun h => hr (hi h)
  have hq (q : ℚ) := (spec (I := small q) inter_subset_left).upper
  filter_upwards [ae_all_iff.mpr hq] with t ht
  intro td
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show t-1/2 < t+1/2 by linarith)
  apply (ht q ⟨td,by linarith,by linarith⟩).trans
  have hi := spec (I := window D (t-1) (t+1)) inter_subset_left
  apply (spec (I := small q) inter_subset_left).least _ hi.nonneg
  filter_upwards [hi.upper] with r hr
  exact fun h => hr ⟨h.1,by linarith [h.2.1],by linarith [h.2.2]⟩

end PeriodicEuler
end
end
