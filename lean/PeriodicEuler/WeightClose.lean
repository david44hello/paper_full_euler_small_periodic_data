-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Family
public import PeriodicEuler.FrontConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open FrontConvergence FiniteStrips

private theorem weight_measurable_of_right (f : ℝ → ℝ)
    (hf : ∀ x, ContinuousWithinAt f (Ici x) x) : Measurable f := by
  let d : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hd : ∀ n, 0 < d n := by
    intro n
    unfold d
    positivity
  have hdtop : Tendsto d atTop atTop := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n => show (n : ℝ) ≤ d n from
      le_add_of_nonneg_right zero_le_one) ht
  let p : ℕ → ℝ → ℝ := fun n x => (⌈x * d n⌉ : ℝ) / d n
  have hm : ∀ n, Measurable (fun x => f (p n x)) := by
    intro n
    have hc : Monotone (fun x : ℝ => ⌈x * d n⌉) := by
      intro x y hxy
      exact Int.ceil_mono (mul_le_mul_of_nonneg_right hxy (hd n).le)
    have hg : Measurable (fun k : ℤ => f ((k : ℝ) / d n)) :=
      measurable_of_countable _
    exact hg.comp hc.measurable
  have hlim : Tendsto (fun n x => f (p n x)) atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro x
    have hlo : ∀ n, x ≤ p n x := by
      intro n
      exact (le_div_iff₀ (hd n)).mpr (Int.le_ceil _)
    have hhi : ∀ n, p n x ≤ x + (d n)⁻¹ := by
      intro n
      apply (div_le_iff₀ (hd n)).mpr
      rw [add_mul, inv_mul_cancel₀ (hd n).ne']
      exact (Int.ceil_lt_add_one _).le
    have hinv : Tendsto (fun n => (d n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdtop
    have hupper : Tendsto (fun n => x + (d n)⁻¹) atTop (𝓝 x) := by
      simpa only [add_zero] using hinv.const_add x
    have hp : Tendsto (fun n => p n x) atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hupper hlo hhi
    have hp' : Tendsto (fun n => p n x) atTop (𝓝[≥] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp, Eventually.of_forall hlo⟩
    exact (hf x).tendsto.comp hp'
  exact measurable_of_tendsto_metrizable hm hlim

private theorem weight_integrable {v : Profile} {K : ℝ}
    {S : Set State} {ω : State → ℝ} (hK : 0 ≤ K)
    (lip : ∀ x ∈ S, ∀ y ∈ S, |ω x - ω y| ≤ K * dist x y)
    (hv : PeriodBV v) (hs : ∀ x, v x ∈ S) (a b : ℝ) :
    IntervalIntegrable (fun x => ω (v x)) volume a b := by
  have hL : LipschitzOnWith ⟨K, hK⟩ ω S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    exact lip x hx y hy
  have hm : Measurable (fun x => ω (v x)) := by
    apply weight_measurable_of_right
    intro x
    exact (hL.continuousOn (v x) (hs x)).comp (hv.2.1 x)
      (fun y _ => hs y)
  have hd : IntervalIntegrable (fun x => dist (v x) (v 0)) volume a b :=
    dist_integrable hv (periodBV_const (v 0)) a b
  have hdom : IntervalIntegrable
      (fun x => K * dist (v x) (v 0) + |ω (v 0)|) volume a b :=
    (hd.const_mul K).add intervalIntegrable_const
  have hb : ∀ x, ‖ω (v x)‖ ≤ K * dist (v x) (v 0) + |ω (v 0)| := by
    intro x
    rw [Real.norm_eq_abs]
    calc
      |ω (v x)| = |ω (v x) - ω (v 0) + ω (v 0)| := by
        rw [sub_add_cancel]
      _ ≤ |ω (v x) - ω (v 0)| + |ω (v 0)| := abs_add_le _ _
      _ ≤ _ := add_le_add (lip _ (hs x) _ (hs 0)) le_rfl
  exact ⟨Integrable.mono' hdom.1 hm.aestronglyMeasurable (Eventually.of_forall hb),
    Integrable.mono' hdom.2 hm.aestronglyMeasurable (Eventually.of_forall hb)⟩

private theorem weight_close_on {v u : Profile} {K a b δ : ℝ}
    {S : Set State} {ω : State → ℝ} (hK : 0 ≤ K)
    (lip : ∀ x ∈ S, ∀ y ∈ S, |ω x - ω y| ≤ K * dist x y)
    (hu : PeriodBV u) (hv : PeriodBV v)
    (start : ∀ x, u x ∈ S) (states : ∀ x, v x ∈ S)
    (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hsmall : K * gap 0 1 v u ≤ δ) :
    Close (fun x => ω (v x)) (fun x => ω (u x)) (a, b) δ := by
  have hf := weight_integrable hK lip hv states a b
  have hg := weight_integrable hK lip hu start a b
  have herr : IntervalIntegrable
      (fun x => |ω (v x) - ω (u x)|) volume a b := by
    simpa only [Real.norm_eq_abs] using (hf.sub hg).norm
  have hd := (dist_integrable hv hu a b).const_mul K
  have hp : gap a b v u ≤ gap 0 1 v u := by
    simpa only [Nat.cast_one, one_mul] using
      (gap_periods (N := 1) hv hu hab (by simpa only [Nat.cast_one] using hlen))
  refine ⟨hf, hg, ?_⟩
  change (∫ x in a..b, |ω (v x) - ω (u x)|) ≤ δ
  calc
    _ ≤ ∫ x in a..b, K * dist (v x) (u x) :=
      intervalIntegral.integral_mono_on hab herr hd
        (fun x _ => lip _ (states x) _ (start x))
    _ = K * gap a b v u := by
      unfold gap
      rw [intervalIntegral.integral_const_mul]
    _ ≤ K * gap 0 1 v u := mul_le_mul_of_nonneg_left hp hK
    _ ≤ δ := hsmall

private theorem weight_reflect_integrable {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume (-b) (-a)) :
    IntervalIntegrable (fun x => f (-x)) volume a b := by
  simpa using hf.symm.comp_sub_left 0

private theorem weight_reflect_close {f g : ℝ → ℝ} {a b δ : ℝ}
    (h : Close f g (-b, -a) δ) :
    Close (fun x => f (-x)) (fun x => g (-x)) (a, b) δ := by
  refine ⟨weight_reflect_integrable h.approx,
    weight_reflect_integrable h.exactWeight, ?_⟩
  change (∫ x in a..b, |f (-x) - g (-x)|) ≤ δ
  rw [intervalIntegral.integral_comp_neg (f := fun x => |f x - g x|)]
  exact h.error

theorem FiniteStrips.weight_close {U : ℕ → Profile} {u : Profile} {K : ℝ}
    {S : Set State} {ω : State → ℝ} (hK : 0 ≤ K)
    (lip : ∀ x ∈ S, ∀ y ∈ S, |ω x - ω y| ≤ K * dist x y)
    (hu : PeriodBV u) (hv : ∀ᶠ n in atTop, PeriodBV (U n))
    (start : ∀ x, u x ∈ S) (states : ∀ᶠ n in atTop, ∀ x, U n x ∈ S)
    (conv : Tendsto (fun n => gap 0 1 (U n) u) atTop (𝓝 0)) (w : Bool) :
    ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ I : Decay.Piece, Short I →
      Close (fun x => ω (U n (if w then x else -x)))
        (fun x => ω (u (if w then x else -x))) I δ := by
  intro δ hδ
  have hlim : Tendsto (fun n => K * gap 0 1 (U n) u) atTop (𝓝 0) := by
    simpa only [mul_zero] using conv.const_mul K
  have he : ∀ᶠ n in atTop, K * gap 0 1 (U n) u < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  filter_upwards [hv, states, he] with n hn hs hsmall
  rintro ⟨a, b⟩ hI
  change a ≤ b ∧ b ≤ a + 1 at hI
  have hlen : b - a ≤ 1 := by linarith [hI.2]
  cases w
  · exact weight_reflect_close
      (weight_close_on hK lip hu hn start hs (neg_le_neg hI.1)
        (by linarith) hsmall.le)
  · exact weight_close_on hK lip hu hn start hs hI.1 hlen hsmall.le

end PeriodicEuler
end
end
