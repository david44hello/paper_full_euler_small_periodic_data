-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.EntropyStep
public import PeriodicEuler.Waves

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
open Budget

/-- The tangent estimate is local in the conserved variables. The
oscillation bound is only needed on the starting slice. -/
structure Thermal (G : Gas) (U : Flow) (T δ D : ℝ) where
  C : ℝ
  M : ℝ
  law : EntropyLaw G (conservedMean G (U 0)) C
  size : C * M^2 ≤ D
  slice : ∀ t ∈ Icc 0 T, Slice (conserved G ∘ U t) law.S (conservedMean G (U 0))
  valid : ∀ t ∈ Icc 0 T, MapsTo (U t) (Icc 0 1) law.domain
  oscillation : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    dist (conserved G (U 0 x)) (conserved G (U 0 y)) ≤ M * δ

theorem Thermal.gain {G : Gas} {U : Flow} {T δ D : ℝ} (h : Thermal G U T δ D)
    (t : ℝ) (ht : t ∈ Icc 0 T) : periodEntropy U t - periodEntropy U 0 ≤ D * δ^2 := by
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [h.law.period_eq (h.valid _ ht), h.law.period_eq (h.valid _ hz)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.size (sq_nonneg δ))
  rw [mul_assoc, ← mul_pow]
  apply (h.slice _ hz).increment (h.slice _ ht) h.law.nonneg
    (fun _ hx => h.law.upper _ (h.valid _ ht hx)) (fun _ hx => h.law.lower _ (h.valid _ hz hx))
  exact fun x hx => (h.slice _ hz).dist_mean_le (x := x) (h.oscillation x hx)

/-- A front history and its error bounds up to the end of one step.
The history may change with the time and the mesh. -/
structure ShortRuns (U : Flow) (W : ℝ → Waves) (s θ B H : ℝ) where
  k : EntropyStep.Factors
  V : ℕ → Flow
  mesh : ℕ → ℝ
  budget : ℕ → ℝ
  sample : ℕ → ℝ
  err : ℕ → ℝ
  coeff : k.coeff ≤ H
  bv : ∀ t ∈ Icc s (s + θ), PeriodBV (U t)
  continuous : ∀ t ∈ Ioc s (s + θ), Tendsto (fun a =>
    eLpNorm (field U entropy a - field U entropy t) 1 (volume.restrict (Icc (0 : ℝ) 1)))
      (𝓝[<] t) (𝓝 0)
  periodic : ∀ t ∈ Icc s (s + θ), ∀ n, Function.Periodic (V n t) 1
  convergence : ∀ t ∈ Icc s (s + θ), TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
    (fun n => V n t) atTop (U t)
  fine : Tendsto mesh atTop (𝓝 0)
  positive : ∀ᶠ n in atTop, 0 ≤ mesh n
  dense : ∀ᶠ n in atTop, budget n ≤ k.dense * sample n
  small : Tendsto err atTop (𝓝 0)
  sampled : ∀ᶠ n in atTop, sample n ≤ clusterSize W B s + err n
  runs : ∀ᵐ t : ℝ, t ∈ Ioo s (s + θ) → ∀ᶠ n in atTop,
    Nonempty (EntropyStep.Run k (mesh n) (budget n) (sample n)
      (field (V n) entropy t - field (V n) entropy s))

theorem ShortRuns.step {U : Flow} {W : ℝ → Waves} {s θ B H : ℝ}
    (h : ShortRuns U W s θ B H) (t : ℝ) (ht : t ∈ Icc s (s+θ)) :
    VarLe (field U entropy t - field U entropy s) (H * clusterSize W B s) :=
  entropy_step (g := clusterSize W B) h.coeff ((W s).bound B).1 h.bv h.continuous
    h.periodic h.convergence h.fine h.positive h.dense h.small h.sampled h.runs t ht

end PeriodicEuler
end
end
