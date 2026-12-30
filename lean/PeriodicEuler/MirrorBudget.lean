-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Partition
public import PeriodicEuler.WaveMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

theorem MeshLink.shock_atom_mapped {U : Flow} {r : ℝ} {ω : SignedMeasure Circle}
    (z : Circle → Circle) (bv : PeriodBV (U r))
    (hat : ∀ q, ω {q} ≤ 0 ∧ Acoustic.du bv {z q} ≤ ω {q}) (speed : ScalarField) (q : Circle) :
    |ω {q}| ≤ |(Budget.Shocks.ofFlow U speed).strength r (ShockMesh.position (z q))| := by
  let k := ShockMesh.position (z q)
  have hk : ((k : ℝ) : Circle) = z q := ShockMesh.position_coe (z q)
  obtain ⟨hn, hd⟩ := hat q
  rw [← hk] at hd
  unfold Acoustic.du at hd
  rw [Acoustic.derivative_singleton] at hd
  let a := field U velocity r (k : ℝ)
  let b := Function.leftLim (field U velocity r) (k : ℝ)
  change a - b ≤ ω {q} at hd
  have hdrop : |ω {q}| ≤ b - a := by
    rw [abs_of_nonpos hn, ← neg_sub]
    exact neg_le_neg hd
  exact hdrop.trans ((le_max_left (b - a) 0).trans (le_abs_self _))

end PeriodicEuler
end
end
