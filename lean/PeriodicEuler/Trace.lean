-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.LSC
public import PeriodicEuler.Variation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

theorem RatesAt.weaken {U : Flow} {S : ℝ → ℝ} {a b t A B : ℝ} (h : RatesAt U S a b t)
    (ha : a ≤ A) (hb : b ≤ B) : RatesAt U S A B t :=
  ⟨h.1.weaken ha, h.2.1.weaken ha, h.2.2.weaken hb⟩

/-- Pass all three bounds on a right half-line to its initial trace. -/
theorem rates_of_ae {U : Flow} {S : ℝ → ℝ} {a b t : ℝ}
    (hbv : ∀ t ≥ 0, PeriodBV (U t)) (hS : PeriodBV S)
    (hU : RightL1 U) (ht : 0 ≤ t)
    (h : ∀ᵐ r : ℝ, t ≤ r → RatesAt U S a b r) : RatesAt U S a b t := by
  have ho : ∃ᶠ r in 𝓝[>] t, 0 ≤ r ∧ RatesAt U S a b r := by
    rw [(nhdsGT_basis t).frequently_iff]
    intro y hy
    obtain ⟨r, hr, hgood⟩ := exists_good_time hy h
    exact ⟨r,hr,ht.trans hr.1.le,hgood hr.1.le⟩
  obtain ⟨s, hs, hs'⟩ := exists_seq_forall_of_frequently ho
  have hc : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) U (𝓝[>] t) (U t) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hU _ ht)
  obtain ⟨φ, _, hφ⟩ := (hc.comp hs).exists_seq_tendsto_ae
  have hp (k : ℕ) := (hbv (s (φ k)) (hs' (φ k)).1).1
  have hae := ae_tendsto_of_periodic_Icc (F := fun k => U (s (φ k)))
    (Eventually.of_forall hp) (hbv t ht).1 hφ
  have hval (k : ℕ) := (hs' (φ k)).2
  refine ⟨varLe_of_ae_tendsto (F := fun k => field U velocity (s (φ k))) ?_ ?_ ?_
    (fun k => (hval k).1),
    varLe_of_ae_tendsto (F := fun k => field U pressure (s (φ k))) ?_ ?_ ?_
      (fun k => (hval k).2.1),
    varLe_of_ae_tendsto (F := fun k => field U entropy (s (φ k)) - S) ?_ ?_ ?_
      (fun k => (hval k).2.2)⟩
  · exact fun k x => congrArg velocity (hp k x)
  · exact fun x => ((hbv _ ht).2.1 x).fst
  · filter_upwards [hae] with x hx using (continuous_fst.tendsto _).comp hx
  · exact fun k x => congrArg pressure (hp k x)
  · exact fun x => ((hbv _ ht).2.1 x).snd.fst
  · filter_upwards [hae] with x hx using ((continuous_fst.comp continuous_snd).tendsto _).comp hx
  · exact fun k x => congrArg₂ (· - ·) (congrArg entropy (hp k x)) (hS.1 x)
  · exact fun x => (((hbv _ ht).2.1 x).snd.snd).sub (hS.2.1 x)
  · filter_upwards [hae] with x hx using (((continuous_snd.comp continuous_snd).tendsto _).comp hx).sub tendsto_const_nhds

theorem VarLe.osc {X : Type*} [MetricSpace X] {f : ℝ → X} {a : ℝ} (h : VarLe f a)
    (hp : Function.Periodic f 1) (x y : ℝ) : dist (f x) (f y) ≤ a := by
  obtain ⟨u, hu, hx⟩ := hp.exists_mem_Ico₀ zero_lt_one x
  obtain ⟨v, hv, hy⟩ := hp.exists_mem_Ico₀ zero_lt_one y
  rw [hx, hy, ← ENNReal.ofReal_le_ofReal_iff h.1, ← edist_dist]
  exact (eVariationOn.edist_le _ (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv)).trans h.2

theorem RatesAt.osc {U : Flow} {S : ℝ → ℝ} {a b t : ℝ} (h : RatesAt U S a b t)
    (hu : PeriodBV (U t)) (hs : PeriodBV S) (hk : variation S = 0) (x y : ℝ) :
    dist (U t x) (U t y) ≤ max a b := by
  have he : S x = S y := by
    have hz : VarLe S 0 := ⟨le_rfl,
      (ENNReal.le_ofReal_iff_toReal_le hs.2.2 le_rfl).mpr hk.le⟩
    exact dist_le_zero.mp (hz.osc hs.1 x y)
  have h₁ := h.1.osc (fun z => congrArg velocity (hu.1 z)) x y
  have h₂ := h.2.1.osc (fun z => congrArg pressure (hu.1 z)) x y
  have h₃ := h.2.2.osc (fun z => congrArg₂ (· - ·) (congrArg entropy (hu.1 z)) (hs.1 z)) x y
  simp only [Pi.sub_apply, he, dist_sub_right] at h₃
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le (h₁.trans (le_max_left _ _)) (max_le_max h₂ h₃)

end PeriodicEuler
end
end
