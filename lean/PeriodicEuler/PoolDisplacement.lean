-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolSpeed
public import PeriodicEuler.PoolMesh

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Backward PeriodicLift
open scoped Classical

private theorem displacement_add {x y z lo hi s t : ℝ}
    (h₁ : x - y ∈ Icc (lo * s) (hi * s))
    (h₂ : y - z ∈ Icc (lo * t) (hi * t)) :
    x - z ∈ Icc (lo * (s + t)) (hi * (s + t)) := by
  rw [show x - z = (x - y) + (y - z) by ring, mul_add, mul_add]
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

private theorem displacement_follow (ds : List Backward.Slab) (lo hi : ℝ) :
    (∀ d ∈ ds, ∀ p : Backward.Cut, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ d.T →
        (d.back p a).x - (d.back p b).x ∈ Icc (lo * (b-a)) (hi * (b-a))) →
    ∀ (p : Backward.Cut) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ elapsed ds →
      (follow ds p a).x - (follow ds p b).x ∈ Icc (lo * (b-a)) (hi * (b-a)) := by
  induction ds with
  | nil =>
    intro _ p a b ha hab hb
    change b ≤ 0 at hb
    have he : b = a := le_antisymm (hb.trans ha) hab
    subst b
    simp [follow]
  | cons d ds ih =>
    intro travel p a b ha hab hb
    change b ≤ d.T + elapsed ds at hb
    have head := travel d (by simp)
    have tail := ih (fun e he => travel e (List.mem_cons.mpr (Or.inr he)))
    by_cases hbt : b < d.T
    · have hat : a < d.T := lt_of_le_of_lt hab hbt
      simp only [follow, ite_eq_left hat, ite_eq_left hbt]
      exact head p a b ha hab hbt.le
    · have hb' : b - d.T ≤ elapsed ds := by linarith only [hb]
      have hbt' : 0 ≤ b - d.T := sub_nonneg.mpr (le_of_not_gt hbt)
      by_cases hat : a < d.T
      · simp only [follow, ite_eq_left hat, ite_eq_right hbt]
        have h₁ : (d.back p a).x - (d.exit p).x ∈
            Icc (lo * (d.T - a)) (hi * (d.T - a)) :=
          head p a d.T ha hat.le le_rfl
        have h₂ := tail (d.exit p) 0 (b - d.T) le_rfl hbt' hb'
        rw [follow_start, sub_zero] at h₂
        have h := displacement_add h₁ h₂
        rw [show d.T - a + (b - d.T) = b - a by ring] at h
        exact h
      · simp only [follow, ite_eq_right hat, ite_eq_right hbt]
        have h := tail (d.exit p) (a - d.T) (b - d.T)
          (sub_nonneg.mpr (le_of_not_gt hat)) (sub_le_sub_right hab d.T) hb'
        rw [show b - d.T - (a - d.T) = b - a by ring] at h
        exact h

/-- Go backwards through the complete prefix, with two-sided speed bounds. -/
theorem PeriodicLift.displacement (ds : List Backward.Slab) (lo hi : ℝ)
    (travel : ∀ d ∈ ds, ∀ p : Backward.Cut, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ d.T →
        (d.back p a).x - (d.back p b).x ∈ Icc (lo * (b-a)) (hi * (b-a)))
    (p : Backward.Cut) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ elapsed ds) :
    (split ds a p).x - (split ds b p).x ∈ Icc (lo * (b-a)) (hi * (b-a)) := by
  let q : Backward.Cut := ⟨Int.fract p.x, p.right⟩
  have he : (split ds a p).x - (split ds b p).x =
      (walk ds q a).x - (walk ds q b).x := by
    dsimp only [PeriodicLift.split, AssignedStrips.shift, q]
    ring
  rw [he, walk_x ds q ha, walk_x ds q (ha.trans hab)]
  exact displacement_follow ds lo hi travel q a b ha hab hb

end PeriodicEuler
end
end
