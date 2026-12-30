-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Mean
public import PeriodicEuler.FrontConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace ChartBounds
open Budget FrontConvergence

variable {G : Gas} {V : Set State} {C A a b : ℝ} {u v : Profile}

/-- Compare the sums on the same partition before taking the supremum. -/
private theorem var_le_of_dist_le (hC : 0 ≤ C)
    (h : ∀ x y, dist (u x) (u y) ≤ C * dist (v x) (v y))
    (hv : eVariationOn v univ ≤ ENNReal.ofReal A) :
    eVariationOn u univ ≤ ENNReal.ofReal (C * A) := by
  rw [ENNReal.ofReal_mul hC]
  apply iSup_le
  rintro ⟨n, p, hp, hs⟩
  have bound := (eVariationOn.sum_le (f := v) (n := n) hp hs).trans hv
  refine le_trans ?_ (mul_le_mul_right bound _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h (p (i + 1)) (p i))

theorem var_forward (chart : ChartBounds G V C) (hu : ∀ x, u x ∈ V)
    (h : eVariationOn u univ ≤ ENNReal.ofReal A) :
    eVariationOn (conserved G ∘ u) univ ≤ ENNReal.ofReal (C * A) :=
  var_le_of_dist_le chart.positive.le (fun x y => chart.forward _ (hu x) _ (hu y)) h

/-- Control of the conserved variation suffices to bound the state variation. -/
theorem var_backward (chart : ChartBounds G V C) (hu : ∀ x, u x ∈ V)
    (h : eVariationOn (conserved G ∘ u) univ ≤ ENNReal.ofReal A) :
    eVariationOn u univ ≤ ENNReal.ofReal (C * A) :=
  var_le_of_dist_le chart.positive.le (fun x y => chart.backward _ (hu x) _ (hu y)) h

private theorem bv_forward (chart : ChartBounds G V C) (hu : ∀ x, u x ∈ V)
    (bu : BoundedVariationOn u univ) : BoundedVariationOn (conserved G ∘ u) univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (chart.var_forward hu (ENNReal.ofReal_toReal bu).symm.le)

private theorem gap_le_of_dist_le {f g : Profile} (bu : BoundedVariationOn u univ)
    (bv : BoundedVariationOn v univ) (hab : a ≤ b)
    (h : ∀ x, dist (f x) (g x) ≤ C * dist (u x) (v x)) :
    gap a b f g ≤ C * gap a b u v := by
  have hi : IntervalIntegrable (fun x => dist (u x) (v x)) volume a b := by
    simp only [dist_eq_norm]
    exact ((bu.intervalIntegrable (subset_univ _)).sub
      (bv.intervalIntegrable (subset_univ _))).norm
  unfold gap
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => dist_nonneg)
    (hi.const_mul C).1 (ae_of_all _ h)

theorem gap_forward (chart : ChartBounds G V C) (hu : ∀ x, u x ∈ V) (hv : ∀ x, v x ∈ V)
    (bu : BoundedVariationOn u univ) (bv : BoundedVariationOn v univ) (hab : a ≤ b) :
    gap a b (conserved G ∘ u) (conserved G ∘ v) ≤ C * gap a b u v :=
  gap_le_of_dist_le bu bv hab fun x => chart.forward _ (hu x) _ (hv x)

theorem gap_backward (chart : ChartBounds G V C) (hu : ∀ x, u x ∈ V) (hv : ∀ x, v x ∈ V)
    (bu : BoundedVariationOn u univ) (bv : BoundedVariationOn v univ) (hab : a ≤ b) :
    gap a b u v ≤ C * gap a b (conserved G ∘ u) (conserved G ∘ v) :=
  gap_le_of_dist_le (chart.bv_forward hu bu) (chart.bv_forward hv bv) hab
    fun x => chart.backward _ (hu x) _ (hv x)

end ChartBounds
end PeriodicEuler
end
end
