-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FrontConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Localize FrontConvergence
variable {G : Gas} {base : State} {L : LineSolver G base}

private theorem bv_dist_integrable {u v : Profile}
    (hu : BoundedVariationOn u univ) (hv : BoundedVariationOn v univ)
    (a b : ℝ) :
    IntervalIntegrable (fun x => dist (u x) (v x)) volume a b := by
  have iu : IntervalIntegrable u volume a b :=
    hu.intervalIntegrable (subset_univ _)
  have iv : IntervalIntegrable v volume a b :=
    hv.intervalIntegrable (subset_univ _)
  simpa only [dist_eq_norm, Pi.sub_apply] using (iu.sub iv).norm

private theorem bv_gap_triangle {u v w : Profile}
    (hu : BoundedVariationOn u univ) (hv : BoundedVariationOn v univ)
    (hw : BoundedVariationOn w univ) {a b : ℝ} (ord : a ≤ b) :
    gap a b u w ≤ gap a b u v + gap a b v w := by
  have huv := bv_dist_integrable hu hv a b
  have hvw := bv_dist_integrable hv hw a b
  have huw := bv_dist_integrable hu hw a b
  unfold gap
  rw [← intervalIntegral.integral_add huv hvw]
  apply intervalIntegral.integral_mono_on ord huw (huv.add hvw)
  intro x _
  exact dist_triangle (u x) (v x) (w x)

/-- Triangle estimate in both directions on a single finite window. -/
theorem FrontConvergence.bv_gap {u v w : Profile}
    (hu : BoundedVariationOn u univ) (hv : BoundedVariationOn v univ)
    (hw : BoundedVariationOn w univ) {a b : ℝ} (ord : a ≤ b) :
    gap a b u v = gap a b v u ∧
    gap a b u w ≤ gap a b u v + gap a b v w ∧
    |gap a b u w - gap a b v w| ≤ gap a b u v ∧
    ∀ l r, a ≤ l → l ≤ r → r ≤ b → gap l r u v ≤ gap a b u v := by
  have hsymm : gap a b u v = gap a b v u := by
    unfold gap
    apply intervalIntegral.integral_congr
    intro x _
    exact dist_comm (u x) (v x)
  have h₁ := bv_gap_triangle hu hv hw ord
  have h₂ := bv_gap_triangle hv hu hw ord
  rw [← hsymm] at h₂
  refine ⟨hsymm, h₁, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [h₂]
  · linarith only [h₁]
  · intro l r hal hlr hrb
    have hi := bv_dist_integrable hu hv a b
    unfold gap
    exact intervalIntegral.integral_mono_interval hal hlr hrb (ae_of_all _ fun _ => dist_nonneg) hi

end PeriodicEuler
end
end
