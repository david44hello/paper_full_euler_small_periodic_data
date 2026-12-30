-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cauchy
public import PeriodicEuler.LineShadow
public import PeriodicEuler.LineHeight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler
open FrontConvergence

set_option autoImplicit false
namespace Cauchy.Elementary

variable {G : Gas} {base : State} {R C : ℝ}

/-- Expand the observation interval by the propagation distance at each end.
Only the central jump contributes to the initial translation cost. -/
private theorem cutoff_shift_bound (a : SmallSemigroup G base R)
    (chart : ChartBounds G (closedBall base R) C) {l r : State}
    (mem : LineFans.cutoff base l r ∈ a.dom) {t x y : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (le : x ≤ y)
    (left : -1 < x - a.speed*t) (right : y + a.speed*t < 1) :
    let U := a.path (LineFans.cutoff base l r) t
    ∀ᶠ h in 𝓝[>] (0:ℝ), gap x y (fun w => U (w+h)) U ≤ (C*a.M*C) * dist l r * h := by
  have hp : a.member (a.path (LineFans.cutoff base l r)) := ⟨_, mem, rfl⟩
  have ord : x - a.speed*t + a.speed*t ≤ y + a.speed*t - a.speed*t := by
    simpa only [sub_add_cancel, add_sub_cancel_right] using le
  have nn := mul_nonneg (mul_nonneg chart.positive.le a.bound) chart.positive.le
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr right)] with h hh
  have cmp := a.comparison chart (a.translate hp h) hp
    (x - a.speed*t) (y + a.speed*t) t ht ord
  simp only [sub_add_cancel, add_sub_cancel_right, a.at_start mem] at cmp
  have span := mul_nonneg a.nonneg ht.1
  have order := (sub_le_self x span).trans (le.trans (le_add_of_nonneg_right span))
  rw [mul_assoc (C*a.M*C)]
  exact cmp.trans (mul_le_mul_of_nonneg_left
    (cut_shift_gap order left (lt_sub_iff_add_lt'.mp hh.2) hh.1) nn)

/-- Localized stability under translations bounds the height of the
right-continuous fan relative to its left state. -/
theorem height {q : Cauchy G base R} (fan : q.Elementary)
    (a : SmallSemigroup G base R) (same : a.S = q.S)
    (seeds : ∀ u ∈ a.dom, LineStart G base q.δ u)
    (hr : 0 < R) (chart : ChartBounds G (closedBall base R) C)
    (valid : ∀ x ∈ closedBall base R, InChart G x)
    (diff : ∀ {u : Profile} {x y K : ℝ}, BoundedVariationOn u univ →
      (∀ x, ContinuousWithinAt u (Ici x) x) → x ≤ y →
      (∀ᶠ h in 𝓝[>] (0:ℝ), gap x y (fun z => u (z+h)) u ≤ K*h) →
      dist (u y) (u x) ≤ K)
    {l r : State} (hl : dist l base ≤ (a.solver hr chart valid).smallRadius)
    (hr' : dist r base ≤ (a.solver hr chart valid).smallRadius)
    (ext : ∀ z, z < -a.speed → fan.fan l r z = l) (z : ℝ) :
    dist l (fan.fan l r z) ≤ (C*a.M*C) * dist l r := by
  let L := a.solver hr chart valid
  have sub : L.smallRadius ≤ R := by
    have h : L.radius ≤ R := min_le_left _ _
    linarith only [LineFans.four_mul_smallRadius_le L, L.smallRadius_pos, h]
  let f := LineFans.cutoff base l r
  have mem : f ∈ a.dom := a.mem_of_data chart (LineFans.cutoff_data L hl hr')
  have hp : a.member (a.path f) := ⟨f, mem, rfl⟩
  obtain ⟨F, hF, pieces, away, lo, hi⟩ := LineFans.steps_partition base l r
  have step := fan.consistent f (seeds f mem) F hF pieces away
  change Function.leftLim f 0 = l at lo
  change f 0 = r at hi
  rw [lo, hi] at step
  -- Choose one time at which both the ray and the propagation distance are small.
  have small (w : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), w*t ∈ Ioo (-(1/8)) (1/8) := by
    have lim : Tendsto (fun t : ℝ => w*t) (𝓝[>] (0:ℝ)) (𝓝 (w*0)) :=
      (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    exact lim (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨t, agree, hs, hz, ht⟩ :=
    (step.and ((small a.speed).and ((small z).and (Ioc_mem_nhdsGT zero_lt_one)))).exists
  have unit := Ioc_subset_Icc_self ht
  have slice := a.path_mem hp unit
  rw [← same, ← a.path_eq unit] at agree
  have point := fan_agrees ht.1 (a.right _ slice)
    (fan.right l (hl.trans sub) r (hr'.trans sub)) agree
  have ex : a.path f t (-(1/4)) = l := by
    rw [point _ (by constructor <;> norm_num)]
    apply ext
    rw [div_lt_iff₀ ht.1, neg_mul]
    linarith only [hs.2]
  have ey : a.path f t (z*t) = fan.fan l r z := by
    rw [point _ (by constructor <;> linarith only [hz.1, hz.2]), mul_div_cancel_right₀ _ ht.1.ne']
  have le : -(1/4) ≤ z*t := by linarith only [hz.1]
  have bound := diff (a.bv chart slice) (a.right _ slice) le
    (cutoff_shift_bound a chart mem unit le (by linarith only [hs.2])
      (by linarith only [hs.2, hz.2]))
  rw [ey, ex, dist_comm] at bound
  exact bound

end Cauchy.Elementary
end PeriodicEuler
end
end
