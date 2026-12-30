-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Constant

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

variable {u : Profile} {v p : ℝ}

theorem PeriodBV.integrableOn {S : ℝ → ℝ} (h : PeriodBV S) :
    IntegrableOn S (Icc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (h.2.2.intervalIntegrable (by rw [uIcc_of_le zero_le_one]))

/-- A stationary density with spatially constant flux satisfies the weak law. -/
theorem conserves_stationary {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) (d T : ℝ) :
    Conserves (fun _ => f) (fun _ _ => d) T := by
  intro φ hφ
  have hflux := conserves_const 0 d T φ hφ
  simp only [pairing, weakIntegral, zero_mul, intervalIntegral.integral_zero,
    sub_zero, zero_add] at hflux
  have htime (x : ℝ) : (∫ t in (0 : ℝ)..T, f x * deriv (fun r => φ r x) t) =
      f x * φ T x - f x * φ 0 x := by
    have ht : ContDiff ℝ 1 (fun t => φ t x) :=
      hφ.1.comp (contDiff_id.prodMk contDiff_const)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun t _ => ht.differentiable one_ne_zero t)
      ((ht.continuous_deriv le_rfl).intervalIntegrable _ _), mul_sub]
  have hi (t : ℝ) : IntervalIntegrable (fun x => f x * φ t x) volume 0 1 := by
    have hx : ContDiff ℝ 1 (φ t) := hφ.1.comp (contDiff_const.prodMk contDiff_id)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf).mul_continuousOn
      hx.continuous.continuousOn
  simp only [pairing, weakIntegral, htime, ← hflux, add_zero]
  exact (intervalIntegral.integral_sub (hi T) (hi 0)).symm

/-- Contacts may carry arbitrary BV entropy. Only volume and energy need separate
integrability hypotheses, both on the initial spatial period. -/
theorem contact_solution {G : Gas} (hu : PeriodBV u) (hv : ∀ x, velocity (u x) = v)
    (hp : ∀ x, pressure (u x) = p) (hchart : ∀ x, InChart G (u x))
    (hvol : IntegrableOn (G.volumeAt ∘ u) (Icc 0 1))
    (he : IntegrableOn (G.energyAt ∘ u) (Icc 0 1)) :
    EntropySolution G u (fun _ => u) := by
  have hs := hu.entropy_profile.integrableOn
  refine ⟨rfl, fun t _ => ⟨hu, hchart, ?_, ?_⟩⟩
  · intro f hf
    have hi : IntegrableOn (f ∘ u) (Icc 0 1) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvol
      · simp only [Function.comp_def, hv]
        exact integrableOn_const
      · simp only [Function.comp_def, hp]
        exact integrableOn_const
      · exact he
      · simp only [Function.comp_def, hv, hp]
        exact integrableOn_const
      · exact hs
    refine ⟨?_, fun _ _ => hi⟩
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_snd hi _
  · unfold Balance
    delta field
    simp only [hv, hp]
    exact ⟨conserves_stationary hvol (-v) t, conserves_const v p t,
      conserves_stationary he (p * v) t,
      fun φ hφ _ => (conserves_stationary hs 0 t φ hφ).ge⟩

theorem stationary_global {G : Gas} {b : ℝ} (h : EntropySolution G u (fun _ => u))
    (hb : VarLe u b) : GlobalBound G u (fun _ => u) b :=
  ⟨h, fun _ _ => hb⟩

theorem stationary_entropyLimit (hu : PeriodBV u) :
    EntropyLimit (fun _ => u) (entropy ∘ u) := by
  refine ⟨hu.entropy_profile, fun ε hε => Eventually.of_forall fun _ => ⟨⟨hε.le, ?_⟩, ?_⟩⟩
  · simp [field, Function.comp_def, Pi.sub_def, variation_const]
  · simp [field, hε.le]

theorem contact_long (hu : PeriodBV u) (hv : ∀ x, velocity (u x) = v)
    (hp : ∀ x, pressure (u x) = p) {C : ℝ} (hc : 0 ≤ C) :
    LongTime (fun _ => u) C := by
  refine ⟨entropy ∘ u, stationary_entropyLimit hu, ?_, ?_, ?_⟩
  · intro ε hε
    apply Eventually.of_forall
    intro t x
    delta field
    simp only [hv, continuousWithinAt_const.leftLim_eq, sub_self, hε.le]
  · intro t ht
    delta field
    simp only [hv, hp, Function.comp_def, sub_self, Pi.zero_def, VarLe,
      variation_const, zero_le, and_true]
    exact ⟨by positivity, by positivity, by positivity⟩
  · intro hK
    refine ⟨u 0, fun ε hε => Eventually.of_forall fun _ x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hu.1.exists_mem_Ico₀ zero_lt_one x
    have hs := hu.entropy_profile.2.2.dist_le (Ico_subset_Icc_self hy)
      (left_mem_Icc.mpr zero_le_one)
    have heq : entropy (u y) = entropy (u 0) := dist_le_zero.mp (hs.trans_eq hK)
    have h : u y = u 0 := Prod.ext ((hv y).trans (hv 0).symm)
      (Prod.ext ((hp y).trans (hp 0).symm) heq)
    exact (dist_eq_zero.mpr (hxy.trans h)).le.trans hε.le

end PeriodicEuler
end
end
