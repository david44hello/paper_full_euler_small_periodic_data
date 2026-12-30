-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TemporalStep
public import PeriodicEuler.TemporalMesh
public import PeriodicEuler.TemporalPiece
public import PeriodicEuler.RectangleDomain

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory WeakPeriod FrontConvergence
namespace RectBV
set_option autoImplicit false

variable {H K : ℝ} {u ψ : ScalarField}

theorem TimePath.estimate (h : TimePath u H K) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) : timeTest u a b (K*(b-a)) := by
  rintro φ smooth ⟨A,B,_,_,sub,_,off⟩ norm
  have hc : IsCompact (Icc (0 : ℝ) H ×ˢ Icc (0 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D,bd⟩ := hc.exists_bound_of_continuousOn (continuous_time_deriv smooth).continuousOn
  have hn : 0 ≤ D := (norm_nonneg _).trans (bd (0,0) ⟨⟨le_rfl,h.pos⟩,le_rfl,by norm_num⟩)
  have zero (r : ℝ) (hr : r ∉ A) : localPair u φ r = 0 := by
    simp only [localPair,off r _ (Or.inl hr),mul_zero,intervalIntegral.integral_zero]
  suffices main : |change u φ a b| ≤ K*(b-a) by
    rw [change,zero a (fun bad => (lt_irrefl _) (sub bad).1),
      zero b (fun bad => (lt_irrefl _) (sub bad).2),sub_self,zero_sub,abs_neg] at main
    exact main
  apply remove_quadratic (D := D*K) hab
  · intro x y z hx hxy hyz hz
    unfold change
    have ix := h.integrable smooth (ha.trans hx) hxy ((hyz.trans hz).trans hb)
    have iy := h.integrable smooth ((ha.trans hx).trans hxy) hyz (hz.trans hb)
    rw [← intervalIntegral.integral_add_adjacent_intervals ix iy]
    ring
  intro x y hx hxy hy
  have left := ha.trans hx
  have right := hy.trans hb
  obtain ⟨frozen,ident⟩ := frozen_pair hxy (u x) (h.slices x ⟨left,hxy.trans right⟩) φ smooth
  have drift := h.motion smooth left hxy right hn
    (fun z hz => by simpa only [Real.norm_eq_abs] using bd z hz) frozen
  have cont : Continuous (φ y) := smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have p := h.pair_gap left hxy right cont (B := 1) (fun z _ => norm y z)
  rw [one_mul] at p
  rw [show (∫ t in x..y, changeRate (fun _ => u x) φ t) = _ from ident] at drift
  unfold change localPair
  rw [abs_le] at drift p ⊢
  constructor <;> linarith only [p.1,p.2,drift.1,drift.2]

/-- Integrate each component of the time derivative by controlling a
frozen spatial pairing. The error is quadratic in the time increment. -/
theorem Theory.interior (src : Theory) : InteriorBV := by
  apply src.cylinder_of_bounds
  intro U V H K compact pos sl bv inside i a b ha hab hb
  have lip := coord_lip i
  obtain ⟨meas,slices⟩ := Slab.field_integrableOn (W := Icc (0:ℝ) 2) isCompact_Icc
    inside compact lip.continuous.continuousOn (sl.measurable bv)
  refine TimePath.estimate (u := field U (coord i)) (H := H)
    ⟨pos.le,mul_nonneg (by norm_num) sl.nonneg,meas,slices,?_⟩ ha hab hb
  intro s t hs st ht
  have vs := bv s ⟨hs,st.trans ht⟩
  have vt := bv t ⟨hs.trans st,ht⟩
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have vs' := (intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr (slices s ⟨hs,st.trans ht⟩)
  have vt' := (intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr (slices t ⟨hs.trans st,ht⟩)
  refine le_trans (b := gap 0 2 (U s) (U t)) ?_ ?_
  · apply intervalIntegral.integral_mono_on h₂ (vt'.sub vs').abs (dist_integrable vs vt _ _)
    intro x _
    change |coord i (U t x) - coord i (U s x)| ≤ dist (U s x) (U t x)
    rw [← Real.dist_eq,dist_comm]
    simpa using lip.dist_le_mul (U s x) (U t x)
  have cmp := gap_periods vs vt h₂ (N := 2) (by norm_num)
  rw [Nat.cast_ofNat] at cmp
  rw [mul_assoc]
  exact cmp.trans (mul_le_mul_of_nonneg_left (sl.time _ _ hs st ht) (by norm_num))

end RectBV

end PeriodicEuler
end
end
