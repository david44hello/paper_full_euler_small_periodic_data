-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleSlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle FreeFlight PrefixLink.CrossingGeometry
open scoped Classical

private theorem leg_continuous (l : List Leg) :
    Continuous (Leg.displacement l) := by
  induction l with
  | nil =>
    change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  | cons z zs ih =>
    have hmin : Continuous (fun t : ℝ => min t z.length) :=
      continuous_id.min continuous_const
    have hmax : Continuous (fun t : ℝ => max 0 (t - z.length)) :=
      continuous_const.max (continuous_id.sub continuous_const)
    change Continuous (fun t : ℝ =>
      z.speed * min t z.length + Leg.displacement zs (max 0 (t - z.length)))
    exact (continuous_const.mul hmin).add (ih.comp hmax)

private theorem leg_time_split (t d : ℝ) :
    min t d + max 0 (t - d) = t := by
  rcases le_total t d with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

private theorem leg_bounds {l : List Leg} {lo hi : ℝ} (h : Leg.Valid lo hi l) :
    0 ≤ Leg.duration l ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ Leg.duration l →
        lo * (t - s) ≤ Leg.displacement l t - Leg.displacement l s ∧
        Leg.displacement l t - Leg.displacement l s ≤ hi * (t - s) := by
  induction l with
  | nil =>
    rw [show Leg.duration [] = 0 by simp [Leg.duration]]
    refine ⟨le_rfl, ?_⟩
    intro s t hs hst ht
    have eq : s = t := le_antisymm hst (ht.trans hs)
    subst t
    simp
  | cons z zs ih =>
    have hz := h z (by simp)
    have hzs : Leg.Valid lo hi zs :=
      fun a ha => h a (List.mem_cons.mpr (Or.inr ha))
    obtain ⟨hd, hb⟩ := ih hzs
    have dur : Leg.duration (z :: zs) = z.length + Leg.duration zs := by
      simp [Leg.duration]
    rw [dur]
    refine ⟨add_nonneg hz.1 hd, ?_⟩
    intro s t hs hst ht
    have hmin : 0 ≤ min t z.length - min s z.length :=
      sub_nonneg.mpr (min_le_min hst le_rfl)
    have hmax : max 0 (s - z.length) ≤ max 0 (t - z.length) :=
      max_le_max le_rfl (sub_le_sub_right hst z.length)
    have hend : max 0 (t - z.length) ≤ Leg.duration zs :=
      max_le hd (by linarith only [ht])
    obtain ⟨hl, hu⟩ := hb (max 0 (s - z.length)) (max 0 (t - z.length))
      (le_max_left _ _) hmax hend
    have splitTime : t - s =
        (min t z.length - min s z.length) +
          (max 0 (t - z.length) - max 0 (s - z.length)) := by
      linarith only [leg_time_split t z.length, leg_time_split s z.length]
    simp only [Leg.displacement]
    rw [add_sub_add_comm, ← mul_sub, splitTime, mul_add lo, mul_add hi]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_right hz.2.1 hmin) hl,
      add_le_add (mul_le_mul_of_nonneg_right hz.2.2 hmin) hu⟩

theorem Cycle.Leg.motion {l : List Leg} {lo hi : ℝ} (h : Leg.Valid lo hi l) (x σ : ℝ) :
    Diagram.Moves lo hi (Leg.duration l)
      ⟨fun t => x + Leg.displacement l t, σ⟩ := by
  have hc : Continuous (fun t => x + Leg.displacement l t) :=
    continuous_const.add (leg_continuous l)
  obtain ⟨_, hb⟩ := leg_bounds h
  have bounds (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Leg.duration l) :
      lo * (t - s) ≤ (x + Leg.displacement l t) - (x + Leg.displacement l s) ∧
      (x + Leg.displacement l t) - (x + Leg.displacement l s) ≤ hi * (t - s) := by
    rw [add_sub_add_left_eq_sub]
    exact hb s t hs hst ht
  exact ⟨hc.continuousOn, fun s t hs st ht => bounds s t hs st.le ht⟩

end PeriodicEuler
end
end
