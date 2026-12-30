-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Budget
public import PeriodicEuler.Trace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
open Budget

/-- Bounds for the coordinate change on the local state neighbourhood. -/
structure ChartBounds (G : Gas) (V : Set State) (L : ℝ) : Prop where
  positive : 0 < L
  forward : ∀ x ∈ V, ∀ y ∈ V, dist (conserved G x) (conserved G y) ≤ L * dist x y
  backward : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ L * dist (conserved G x) (conserved G y)

variable {G : Gas} {V : Set State} {L : ℝ} {U : Flow} {u : Profile} {t : ℝ}

theorem dist_mean_of_osc (h : RegularTime G U t) (ht : 0 ≤ t) {x : ℝ} {d : ℝ}
    (hosc : ∀ y ∈ Icc (0 : ℝ) 1,
      dist (conserved G (U t x)) (conserved G (U t y)) ≤ d) :
    dist (conserved G (U t x)) (conservedMean G (U 0)) ≤ d := by
  have hs : Slice (conserved G ∘ U t) (fun _ => 0) (conservedMean G (U 0)) :=
    ⟨(components h.2.2.1 (right_mem_Icc.mpr ht)).1,
      conserved_mean ht h.2.2.1 h.2.2.2, intervalIntegrable_const⟩
  exact hs.dist_mean_le (x := x) hosc

/-- Lemma 2.2, in terms of an explicit bound on the variation. -/
theorem state_near {base : State} {δ b : ℝ} (hc : ChartBounds G V L)
    (hv : base ∈ V) (h0 : Small base (U 0) δ) (hV : ∀ x, U 0 x ∈ V)
    (ht : 0 ≤ t) (h : RegularTime G U t) (hW : ∀ x, U t x ∈ V)
    (hb : VarLe (U t) b) (x : ℝ) :
    dist (U t x) base ≤ L^2 * (δ + b) := by
  have hL := hc.positive.le
  have h1 : dist (conserved G (U t x)) (conservedMean G (U 0)) ≤ L * b :=
    dist_mean_of_osc h ht fun y _ =>
      (hc.forward _ (hW x) _ (hW y)).trans (mul_le_mul_of_nonneg_left (hb.osc h.1.1 x y) hL)
  have h2 : dist (conservedMean G (U 0)) (conserved G base) ≤ L * δ := by
    have hi : IntervalIntegrable (fun y => conserved G (U 0 y)) volume 0 1 := (components h.2.2.1 (left_mem_Icc.mpr ht)).1
    have hd : ‖∫ y in (0 : ℝ)..1, conserved G (U 0 y) - conserved G base‖ ≤
        L * δ * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y _
      rw [← dist_eq_norm]
      exact (hc.forward _ (hV y) _ hv).trans (mul_le_mul_of_nonneg_left (h0.2.1 y) hL)
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const] at hd
    simpa [dist_eq_norm,conservedMean] using hd
  refine (hc.backward _ (hW x) _ hv).trans ?_
  rw [show L^2 * (δ + b) = L * (L * b + L * δ) by ring]
  exact mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans (add_le_add h1 h2)) hL

/-- The conserved means single out one limit when the oscillations vanish. -/
theorem constant_of_oscillation (hc : ChartBounds G V L) (hU : EntropySolution G u U)
    (hV : ∀ t ≥ 0, ∀ x, U t x ∈ V)
    {d : ℝ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (ho : ∀ᶠ t in atTop, ∀ x y, dist (U t x) (U t y) ≤ d t) :
    ConvergesToConstant U := by
  have hL := hc.positive.le
  let q := conservedMean G (U 0)
  have hm : ∀ᶠ t in atTop, ∀ x, dist (conserved G (U t x)) q ≤ L * d t := by
    filter_upwards [ho, eventually_ge_atTop 0] with t ht ht0
    intro x
    exact dist_mean_of_osc (hU.2 _ ht0) ht0 fun y _ =>
      (hc.forward _ (hV _ ht0 x) _ (hV _ ht0 y)).trans (mul_le_mul_of_nonneg_left (ht x y) hL)
  have hlim : Tendsto (fun t => L * (L * d t)) atTop (𝓝 0) := by
    simpa using (hd.const_mul L).const_mul L
  have hpair (ε : ℝ) (hε : 0 < ε) :
      ∃ T : ℝ, ∀ t ≥ T, ∀ s ≥ T, ∀ x y, dist (U t x) (U s y) < ε := by
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hm.and ((eventually_ge_atTop 0).and
      (hlim.eventually_lt_const (half_pos hε))))
    refine ⟨T, fun t ht s hs x y => ?_⟩
    obtain ⟨htm, ht0, ht'⟩ := hT _ ht
    obtain ⟨hsm, hs0, hs'⟩ := hT _ hs
    refine (hc.backward _ (hV t ht0 x) _ (hV s hs0 y)).trans_lt ?_
    have hp := (dist_triangle_right (conserved G (U t x)) (conserved G (U s y)) q).trans
      (add_le_add (htm x) (hsm y))
    apply (mul_le_mul_of_nonneg_left hp hL).trans_lt
    rw [mul_add]
    linarith
  have hcy : Cauchy (map (fun t => U t 0) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩
    obtain ⟨T,hT⟩ := hpair ε hε
    refine ⟨(fun t => U t 0) '' Ici T, image_mem_map (Ici_mem_atTop _), ?_⟩
    rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
    exact hT t ht s hs 0 0
  obtain ⟨z,hz⟩ := cauchy_map_iff_exists_tendsto.mp hcy
  refine ⟨z, fun ε hε => ?_⟩
  obtain ⟨T,hT⟩ := hpair (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop T, Metric.tendsto_nhds.mp hz _ (half_pos hε)] with t ht hx
  intro x
  exact (dist_triangle _ (U t 0) _).trans (by linarith [hT t ht t ht x 0])

theorem constant_of_rates {S : ℝ → ℝ} {C : ℝ}
    (hc : ChartBounds G V L) (hU : EntropySolution G u U) (hV : ∀ t ≥ 0, ∀ x, U t x ∈ V)
    (hS : PeriodBV S) (hk : variation S = 0)
    (hr : ∀ t : ℝ, 0 < t → RatesAt U S (C * (1/t)) (C * (1/t)^2) t) :
    ConvergesToConstant U := by
  have hi : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) := by simpa using
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine constant_of_oscillation hc hU hV (d := fun t => max (C * (1/t)) (C * (1/t)^2)) ?_ ?_
  · simpa using (hi.const_mul C).max ((hi.pow 2).const_mul C)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (hr t ht).osc (hU.2 _ ht.le).1 hS hk

end PeriodicEuler
end
end
