-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private theorem soundSpeed_curve_deriv {G : Gas} {γ : ℝ → State} {w : State} {t : ℝ}
    (hγ : HasDerivAt γ w t) (gas : G.Regular (γ t)) :
    deriv (fun s => G.soundSpeed (γ s)) t = fderiv ℝ G.soundSpeed (γ t) w := by
  have hd : DifferentiableAt ℝ G.soundSpeed (γ t) :=
    gas.soundSpeed_smooth.differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hγ).deriv

/-- Genuine nonlinearity in the two oriented acoustic directions. -/
theorem Gas.Regular.line_genuine {G : Gas} {z : State} (gas : G.Regular z) :
    0 < fderiv ℝ G.soundSpeed z (1,G.soundSpeed z,0) ∧
    fderiv ℝ G.soundSpeed z (1,-G.soundSpeed z,0) < 0 := by
  have hp : HasDerivAt (fun p : ℝ => (velocity z, p, entropy z))
      (0, 1, 0) (pressure z) :=
    (hasDerivAt_const (pressure z) (velocity z)).prodMk
      ((hasDerivAt_id (pressure z)).prodMk
        (hasDerivAt_const (pressure z) (entropy z)))
  have hpressure : 0 < fderiv ℝ G.soundSpeed z (0, 1, 0) :=
    lt_of_lt_of_eq gas.soundSpeed_pressure_pos
      (soundSpeed_curve_deriv (G := G) hp gas)
  have hv : HasDerivAt (fun v : ℝ => (v, pressure z, entropy z))
      (1, 0, 0) (velocity z) :=
    (hasDerivAt_id (velocity z)).prodMk
      (hasDerivAt_const (velocity z) (pressure z, entropy z))
  have hvelocity : fderiv ℝ G.soundSpeed z (1, 0, 0) = 0 := by
    exact (soundSpeed_curve_deriv (G := G) hv gas).symm.trans
      (hasDerivAt_const (velocity z) (G.soundSpeed z)).deriv
  have hdir (c : ℝ) : fderiv ℝ G.soundSpeed z (1, c, 0) =
      c * fderiv ℝ G.soundSpeed z (0, 1, 0) := by
    have he : ((1, c, 0) : State) = (1, 0, 0) + c • ((0, 1, 0) : State) := by
      ext <;> simp [smul_eq_mul]
    rw [he, map_add, map_smul, hvelocity, zero_add, smul_eq_mul]
  constructor
  · rw [hdir]
    exact mul_pos gas.soundSpeed_pos hpressure
  · rw [hdir]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos gas.soundSpeed_pos) hpressure

end PeriodicEuler
end
end
