-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SideChains
public import PeriodicEuler.SampleSupport
public import PeriodicEuler.DominateState
public import PeriodicEuler.PhysicalHistory

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace PeriodicEuler
open FrontConvergence

theorem Drift.Cells.gap_le {u v : Profile} {η : ℝ} (h : Drift.Cells u v η)
    (hu : PeriodBV u) (hv : PeriodBV v) : gap 0 1 v u ≤ η := by
  have bound : ∀ᵐ x : ℝ, dist (v x) (u x) ≤ η := by
    filter_upwards [h.sample] with x hx
    obtain ⟨a,b,z,hx,hz,he,hvar⟩ := hx
    rw [he]
    exact (edist_le_ofReal h.nonneg).mp ((eVariationOn.edist_le u hz hx).trans hvar)
  calc
    gap 0 1 v u ≤ ∫ _ in (0:ℝ)..1, η :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one (dist_integrable hv hu 0 1)
        intervalIntegrable_const (ae_restrict_of_ae bound)
    _ = η := by simp

theorem Drift.Cells.initial {u : Profile} {v : ℕ → Profile} {η : ℕ → ℝ}
    (hu : PeriodBV u) (hv : ∀ᶠ n in atTop, PeriodBV (v n))
    (h : ∀ᶠ n in atTop, Drift.Cells u (v n) (η n)) (vanish : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => gap 0 1 (v n) u) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanish
    (Eventually.of_forall fun n => gap_nonneg zero_le_one _ _)
    ((h.and hv).mono fun _ hn => hn.1.gap_le hu hn.2)

namespace Sampling

variable {R : RiemannSolver} {Ω : Set State} {u : Profile}
  {B J M D L K η : ℝ} {bad : Set Circle}

/-- Use a mesh that resolves both coordinate variation and wave atoms.
Only the wave part is needed in the signed error estimate. -/
def combined (h : R.OnProfile u B D) : Measure Circle := h.bv.stateVariation + waveControl h

instance combined_finite (h : R.OnProfile u B D) : IsFiniteMeasure (combined h) := by
  unfold combined
  infer_instance

variable {h : R.OnProfile u B D} (m : CircleMesh (combined h) bad η)

namespace CircleMesh

theorem packets_fine : m.mesh.Fine (waveControl h) η := by
  have fine := m.fine
  refine { fine with small := ?_ }
  intro z hz b
  have bound : waveControl h ≤ combined h := Measure.le_add_left le_rfl
  exact (ENNReal.toReal_mono (measure_ne_top (combined h) _)
    (bound (m.mesh.side z b))).trans ((fine.small z hz b).trans (by linarith [m.grid.positive]))

theorem interval {i : ℕ} (hi : i ∈ m.grid.I) :
    IntervalCell m.mesh (waveControl h) (m.node i) (m.grid.cut i) (m.lift i)
      (m.grid.cut (i+1)) := by
  have diffuse (j : ℕ) (hj : j ≤ m.grid.n) : waveControl h {(m.grid.cut j : Circle)} = 0 :=
    nonpos_iff_eq_zero.mp ((show waveControl h ≤ combined h from Measure.le_add_left le_rfl)
      _ |>.trans_eq (m.grid.diffuse j hj))
  have len : m.grid.cut (i+1) - m.grid.cut i ≤ 1 := by
    have inc := m.grid.ordered i (m.grid.mem_I.mp hi)
    have lo := (m.grid.lift_subset hi (left_mem_Ico.mpr inc)).1
    have high : m.grid.cut (i+1) ≤ m.grid.cut 0 + 1 := by
      by_contra! ht
      have test := m.grid.lift_subset hi (left_mem_Ico.mpr inc)
      exact lt_irrefl _ (m.grid.lift_subset hi ⟨test.2.le,ht⟩).2
    linarith
  have hn := m.grid.mem_I.mp hi
  exact ⟨rfl, m.inside i hi, len, diffuse _ hn.le, diffuse _ hn, m.left hi, m.right hi⟩

theorem cells : Drift.Cells u (m.sampleProfile u) η :=
  m.sampleProfile_cells_of_variation h.bv.1 m.grid.positive.le
    (fun _ hi => m.gap_variation h.bv (Measure.le_add_right le_rfl) hi)

theorem profile (solver : SolverEstimates R Ω B J M D) (inside : ∀ x, u x ∈ Ω) :
    R.OnProfile (m.sampleProfile u) B D := by
  refine solver.onProfile h.hD (m.sampleProfile_periodBV u) ?_
  intro x
  obtain ⟨i,hi,k,hx⟩ := m.exists_gap x
  rw [m.sampleProfile_eq_add_int u hi k hx]
  exact inside _

end CircleMesh

def packet (h : R.OnProfile u B D) : PrefixLink.Measures :=
  ⟨h.acoustic.μw,h.acoustic.μz,h.μc⟩

def mass (h : R.OnProfile u B D) : WaveMass := ⟨waveControl h,inferInstance⟩

structure SignedSamples (p : Mesh Circle) (μ ν : PrefixLink.Measures)
    (W : WaveMass) (C ε : ℝ) : Prop where
  w : p.Sample μ.w ν.w W C ε
  z : p.Sample μ.z ν.z W C ε
  k : p.Sample μ.contact ν.contact W C ε

/-- One physical sample supplies the three signed error bounds on the
same mesh. In particular the contact and sound packets at the seam
use exactly the same left and right states. -/
theorem CircleMesh.samples (chart : RiemannChart R Ω L K) (inside : InChart u Ω)
    (hs : R.OnProfile (m.sampleProfile u) B D) :
    SignedSamples m.mesh (packet hs) (packet h) (mass h) (2 * L * K ^ 2) η := by
  obtain ⟨hw,hz,hk⟩ := m.sampleProfile_wave_support hs
  have hc : ∀ n ∈ m.mesh.nodes, ∃ x t y : ℝ,
      IntervalCell m.mesh (waveControl h) n x t y ∧
      hs.acoustic.μw {n} = R.β (u x) (u y) ∧ hs.acoustic.μz {n} = R.α (u x) (u y) ∧
      hs.μc {n} = R.k (u x) (u y) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := m.mem_nodes.mp hn
    obtain ⟨left,right⟩ := m.sampleProfile_periodLift h.bv.1 hi
    refine ⟨_,_,_,m.interval hi,?_⟩
    simp only [hs.μw_singleton,hs.μz_singleton,hs.μc_singleton,RiemannSolver.jump,
      left,right,and_self]
  obtain ⟨w,z,k⟩ := chart.samples h inside m.packets_fine hw hz hk hc
  exact ⟨w,z,k⟩

end Sampling
end PeriodicEuler
end
end
