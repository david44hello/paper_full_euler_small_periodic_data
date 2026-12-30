-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

theorem variation_const {X : Type*} [MetricSpace X] (z : X) :
    eVariationOn (fun _ : ℝ => z) (Icc 0 1) = 0 :=
  eVariationOn.constant_on (by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    rfl)

theorem periodBV_const {X : Type*} [MetricSpace X] (z : X) :
    PeriodBV (fun _ : ℝ => z) := by
  refine ⟨fun _ => rfl, fun _ => continuousWithinAt_const, ?_⟩
  simp [BoundedVariationOn, variation_const]

theorem const_small (z : State) : Small z (fun _ => z) 0 :=
  ⟨periodBV_const z, fun _ => le_of_eq (dist_self _), le_rfl, by simp [variation_const]⟩

theorem Gas.Regular.at_base {G : Gas} {z : State} (h : G.Regular z) : InChart G z := by
  obtain ⟨_,_,_,_,_,_,hchart⟩ := h.localLaw
  exact ⟨h.positive,hchart.self_of_nhds.2.2⟩

private theorem integral_dt (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, deriv f t) = f b - f 0 :=
  intervalIntegral.integral_deriv_eq_sub (fun t _ => hf.differentiable one_ne_zero t)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)

theorem conserves_const (c d T : ℝ) :
    Conserves (fun _ _ => c) (fun _ _ => d) T := by
  intro φ hφ
  have ht (x : ℝ) : ContDiff ℝ 1 (fun t => φ t x) :=
    hφ.1.comp (contDiff_id.prodMk contDiff_const)
  have hx (t : ℝ) : ContDiff ℝ 1 (φ t) :=
    hφ.1.comp (contDiff_const.prodMk contDiff_id)
  have hper (t : ℝ) : φ t 1 = φ t 0 := by simpa using hφ.2 t 0
  have hflux (t : ℝ) : (∫ x in (0 : ℝ)..1, d * deriv (φ t) x) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_dt _ (hx t), hper, sub_self, mul_zero]
  have htime (x : ℝ) : (∫ t in (0 : ℝ)..T, c * deriv (fun r => φ r x) t) =
      c * φ T x - c * φ 0 x := by
    rw [intervalIntegral.integral_const_mul, integral_dt _ (ht x), mul_sub]
  have hi (t : ℝ) : IntervalIntegrable (fun x => c * φ t x) volume 0 1 :=
    (continuous_const.mul (hx t).continuous).intervalIntegrable _ _
  unfold pairing weakIntegral
  simp only [htime, hflux, intervalIntegral.integral_zero, add_zero]
  exact (intervalIntegral.integral_sub (hi T) (hi 0)).symm

theorem constant_solution {G : Gas} {z : State} (h : InChart G z) :
    GlobalBound G (fun _ => z) (fun _ _ => z) 0 := by
  refine ⟨⟨rfl, fun t _ => ⟨periodBV_const z, fun _ => h, ?_, ?_⟩⟩,
    fun t _ => ⟨le_rfl, by simp [variation_const]⟩⟩
  · intro f _
    exact ⟨continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc),
      fun _ _ => continuous_const.continuousOn.integrableOn_compact isCompact_Icc⟩
  · exact ⟨conserves_const _ _ t, conserves_const _ _ t, conserves_const _ _ t,
      fun φ hφ _ => (conserves_const (entropy z) 0 t φ hφ).ge⟩

theorem constant_long (z : State) {C : ℝ} (hc : 0 ≤ C) :
    LongTime (fun _ _ => z) C := by
  refine ⟨fun _ => entropy z, ⟨periodBV_const _, ?_⟩, ?_, ?_, ?_⟩
  · intro ε hε
    apply Eventually.of_forall
    intro t
    refine ⟨⟨hε.le, ?_⟩, ?_⟩
    · simp [field, Pi.sub_def, variation_const]
    · simp [field, hε.le]
  · intro ε hε
    apply Eventually.of_forall
    intro t x
    change Function.leftLim (fun _ : ℝ => velocity z) x - velocity z ≤ ε
    rw [continuousWithinAt_const.leftLim_eq, sub_self]
    exact hε.le
  · intro t ht
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · exact (variation_const (velocity z)).le.trans bot_le
    · exact (variation_const (pressure z)).le.trans bot_le
    · exact (variation_const (entropy z - entropy z)).le.trans bot_le
  · intro _
    exact ⟨z, fun _ he => Eventually.of_forall (fun _ _ => (dist_self z).le.trans he.le)⟩

end PeriodicEuler
end
end
