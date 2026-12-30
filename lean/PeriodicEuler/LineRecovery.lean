-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalIncrement
public import PeriodicEuler.LocalWindow

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace FrontConvergence
open Localize MeasureTheory
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {L : LineSolver G base}
    {K a b d t s u : ℝ} {V W : Flow}

namespace Restarts
variable (r : Restarts L W a b t)
    (line : L.line V) (stable : LocalStable L K) (hk : 0 ≤ K)
    (resume : L.Resumable) (time : SmallStartTime L)
    (hd : L.speed ≤ d) (ht : t ∈ Icc (0:ℝ) 1) (order : a+d*t ≤ b-d*t)

include line stable hk resume time hd ht order in
theorem dist_lipschitz (path : TimeLip W a b) :
    ∃ B ≥ (0:ℝ), ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 t,
      |r.distAt V d u - r.distAt V d s| ≤ B * |u-s| := by
  have pos := L.speed_nonneg.trans hd
  have hab := win_order pos order ht.1
  simp only [mul_zero,add_zero,sub_zero] at hab
  obtain ⟨M,hm,move⟩ := time a b hab
  obtain ⟨H,hh,lip⟩ := path
  refine ⟨K*(H+M),by positivity,?_⟩
  have half (s u : ℝ) (hs : 0 ≤ s) (le : s ≤ u) (hu : u ≤ t) :
      |r.distAt V d u-r.distAt V d s| ≤ K*(H+M)*|u-s| := by
    refine (r.compare line stable resume hd ht order hs le hu).trans ?_
    rw [mul_assoc,abs_of_nonneg (sub_nonneg.mpr le)]
    refine mul_le_mul_of_nonneg_left (r.short_gap pos ht.2 order hs le hu ?_ ?_) hk
    · exact lip u ⟨hs.trans le,hu.trans ht.2⟩ s ⟨hs,le.trans (hu.trans ht.2)⟩
    exact move _ (r.line s ⟨hs,le.trans hu⟩) (r.data s ⟨hs,le.trans hu⟩)
      (u-s) ⟨sub_nonneg.mpr le,(sub_le_self _ hs).trans (hu.trans ht.2)⟩
  intro s hs u hu
  rcases le_total s u with le|le
  · exact half s u hs.1 le hu.2
  rw [abs_sub_comm,abs_sub_comm u s]
  exact half u s hu.1 le hs.2

include line stable hk resume hd ht order in
theorem increment (hs : s ∈ Ioo 0 t) (P : Flow) (run : L.line P)
    (init : EqOn (P 0) (W s) (Ioo a b)) {f : ℝ}
    (test : ∀ᶠ h in 𝓝[>] (0:ℝ), win a b d (s+h) (W (s+h)) (P h) ≤ h*f) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), r.distAt V d (s+h) - r.distAt V d s ≤ h * (K*f) := by
  have pos := L.speed_nonneg.trans hd
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), h < t-s :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hs.2))
  filter_upwards [test,small,self_mem_nhdsWithin] with h value lt hp
  change 0 < h at hp
  have le := le_add_of_nonneg_right (a := s) hp.le
  have su := (lt_sub_iff_add_lt'.mp lt).le
  have step := (le_abs_self _).trans (r.compare line stable resume hd ht order hs.1.le le su)
  rw [add_sub_cancel_left] at step
  have sc := Ioo_subset_Icc_self hs
  have hr : h ∈ Icc (0:ℝ) 1 := ⟨hp.le,lt.le.trans ((sub_le_self _ hs.1.le).trans ht.2)⟩
  have agree := restart_eq (r.line s sc) run ((r.same s sc).trans init.symm) hd hs.1.le hr
  have ord := win_order pos order su
  refine step.trans ?_
  rw [win, gap_first ord _ ((r.same (s+h) ⟨hs.1.le.trans le,su⟩).mono
    (space pos (hs.1.le.trans le))),gap_congr ord _ agree,mul_left_comm h K f]
  exact mul_le_mul_of_nonneg_left value hk

end Restarts

/-- The error formula on every smaller cone follows from local stability
of exact solutions, resumption, and the initial time bound. No temporal
regularity of a collared extension of the approximate path is used. -/
theorem recover_error (hk : 0 ≤ K) (stable : LocalStable L K)
    (resume : L.Resumable) (time : SmallStartTime L) : LineErrorFormula L K := by
  intro V W a b d t g line hd ht order data path int defect
  obtain ⟨r⟩ := restarts L W a b ht.2 data
  obtain ⟨B,hB,lip⟩ := r.dist_lipschitz line stable hk resume time hd.le ht order path
  have step : ∀ᵐ s : ℝ, s ∈ Ioo (0:ℝ) t →
      ∀ᶠ h in 𝓝[>] (0:ℝ), r.distAt V d (s+h) - r.distAt V d s ≤ h * (K*g s) := by
    filter_upwards [defect] with s h
    intro hs
    obtain ⟨P,run,init,test⟩ := h hs
    exact r.increment line stable hk resume hd.le ht order hs P run init test
  have cost := right_increment ht.1 hB lip (int.const_mul K) step
  rw [r.terminal (L.speed_nonneg.trans hd.le) ht.1 order,
    intervalIntegral.integral_const_mul] at cost
  have start := r.initial line stable hd.le ht order
  change win a b d t (W t) (V t) ≤ _
  rw [mul_add,add_comm]
  exact (sub_le_iff_le_add.mp cost).trans (add_le_add le_rfl start)

end FrontConvergence

end PeriodicEuler
end
end
