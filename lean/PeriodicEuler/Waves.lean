-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Compression
public import PeriodicEuler.Budget
public import PeriodicEuler.Pay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler

theorem concentration_bounds (μ : WaveMass) (B : ℝ) :
    0 ≤ concentration μ B ∧ concentration μ B ≤ WaveMass.size μ ^ 3 := by
  have hm (s : Finset Arc) (hd : (s : Set Arc).PairwiseDisjoint Arc.carrier) :
      ∑ j ∈ s, WaveMass.amount μ j ≤ WaveMass.size μ :=
    sum_measureReal_le_measureReal_univ (fun j _ => j.measurable) hd
  have hp (j : Arc) : 0 ≤ WaveMass.amount μ j := measureReal_nonneg
  constructor
  · simpa [concentration] using sum_cubes_le_cubeConcentration (d := Arc.length)
      (B := B) hp hm (s := ∅) (by simp) (by simp)
  · refine csSup_le ⟨0, ∅, by simp⟩ ?_
    rintro _ ⟨s,hs,_,rfl⟩
    exact (Compression.sum_cubes_le_cube (fun j _ => hp j)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => hp j)) (hm s hs) 3)

theorem Waves.bound (W : Waves) (B : ℝ) :
    0 ≤ W.clusters B ∧ W.clusters B ≤ W.total ^ 3 := by
  obtain ⟨hw,h₁⟩ := concentration_bounds W.w B
  obtain ⟨hz,h₂⟩ := concentration_bounds W.z B
  have hp : 0 ≤ WaveMass.size W.w := measureReal_nonneg
  have hq : 0 ≤ WaveMass.size W.z := measureReal_nonneg
  refine ⟨add_nonneg hw hz,(add_le_add h₁ h₂).trans ?_⟩
  unfold total
  linarith only [mul_nonneg (mul_nonneg hp hq) (add_nonneg hp hq)]

/-- For each finite family of dense arcs, the strip estimates can be
realized at arbitrarily fine mesh, with the indicated error budgets. -/
def HasRuns (μ : WaveMass) (B K A σ R V L : ℝ) : Prop :=
  ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ J, B * j.length ≤ WaveMass.amount μ j) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Nonempty (Compression.Run ℕ J (WaveMass.amount μ) B K A σ R V L δ)

def sourceFactor (K A : ℝ) := 2 * (5896 + 8 * K ^ 3 + 13824 * A ^ 3)

theorem Waves.payment {W : Waves} {B K A σ R V L : ℝ}
    (hw : HasRuns W.w B K A σ R V L) (hz : HasRuns W.z B K A σ R V L) :
    W.clusters B ≤ 110592 * σ + sourceFactor K A * R := by
  have pay {μ : WaveMass} (h : HasRuns μ B K A σ R V L) : concentration μ B ≤
      55296 * σ + (5896 + 8 * K^3 + 13824 * A^3) * R :=
    Compression.tprime (fun _ => measureReal_nonneg) h
  unfold clusters sourceFactor
  linarith only [pay hw,pay hz]

/-- Interior fronts in both sound families supply the two budgets in
Theorem 4.1. The entropy law and the production measure are independent
inputs. In applications k carries the cubic small factor. -/
theorem cluster_control_of_runs {ι : Type*} {W : ℝ → Waves}
    {F : Budget.Shocks ι} {U : Flow} {B τ c K A V L k M H : ℝ}
    (hτ : 0 < τ) (hshort : 2 * τ ≤ 1) (hc : 0 < c) (hM : 0 ≤ M)
    (hs : 0 ≤ sourceFactor K A * k ∧ 6 * (sourceFactor K A * k) ≤ 1)
    (hm : ∀ᵐ t : ℝ, 0 ≤ t → (W t).total ≤ M)
    (hE : ∀ t ≥ 0, Budget.periodEntropy U t - Budget.periodEntropy U 0 ≤ H)
    (hb : ∀ s t : ℝ, 0 ≤ s → s ≤ t → F.OnInterval c s t ∧ F.ChainRule U s t)
    (runs : ∀ᵐ t : ℝ, 1 ≤ t →
      ∀ᵐ r ∂volume.restrict (Icc (t + τ) (t + 2 * τ)),
        let R := k * peak (clusterSize W B) (window (Ici 0) (t - 1) (t + 1))
        HasRuns (W t).w B K A (F.cubes r) R V L ∧
        HasRuns (W t).z B K A (F.cubes r) R V L) :
    ClusterControl (Ici 0) (clusterSize W B) (Budget.periodEntropy U)
      (110592 / τ * c⁻¹) (sourceFactor K A * k) (M^3) H := by
  apply ClusterControl.of_pay (σ := F.cubes) hτ hshort (by norm_num) (by positivity)
    (fun _ _ _ hx _ => hx) hs (by positivity) (Budget.Shocks.monotone hb) hE
  · filter_upwards [hm] with t ht
    intro h
    exact ((W t).bound B).2.trans (pow_le_pow_left₀
      (add_nonneg measureReal_nonneg measureReal_nonneg) (ht h) 3)
  · apply Eventually.of_forall
    intro t ht _
    obtain ⟨h, hchain⟩ := hb t (t+1) (by linarith) (by linarith)
    exact (h.budget hchain).2
  · filter_upwards [runs] with t ht
    intro h _
    filter_upwards [ht h] with r hr
    rw [mul_assoc (sourceFactor K A)]
    exact Waves.payment hr.1 hr.2

end PeriodicEuler
end
end
