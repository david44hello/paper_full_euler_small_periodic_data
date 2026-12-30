-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolSpeed
public import PeriodicEuler.PoolMesh
public import PeriodicEuler.PoolDisplacement
public import PeriodicEuler.PoolContact

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Compete.End
open Backward (Cut elapsed)
open Sound.SliceLink (project)
set_option autoImplicit false

variable {m : Mesh} {E F : End} {f : Bool} {c M t v y : ℝ}

theorem left_terminal (E : End) (m : Mesh) (f : Bool) :
    (E.left m f E.b).x = E.center f := by
  rw [left, Mesh.back, sub_self, PeriodicLift.split_terminal]
  rfl

/-- The earlier tip and the stationary part have the same position even
when their sides at the contact differ. -/
theorem right_at_wall (E : End) (m : Mesh) (f : Bool) (ht : E.a ≤ t) :
    (E.right m f t).x = E.center f := by
  rcases ht.eq_or_lt with rfl | lt
  · rw [right, ite_eq_left le_rfl, Mesh.back, sub_self, PeriodicLift.split_terminal]
    rfl
  rw [right, ite_eq_right lt.not_ge]
  rfl

section Movement

variable (travel : ∀ b ∈ m.node, ∀ d ∈ m.ds b, ∀ p : Cut, ∀ a b : ℝ,
    0 ≤ a → a ≤ b → b ≤ d.T →
      (d.back p a).x - (d.back p b).x ∈ Icc (c * (b-a)) (M * (b-a)))
    (duration : ∀ b ∈ m.node, elapsed (m.ds b) = b)

include travel duration

/-- Reverse the elapsed times on the complete list ending at a mesh node. -/
private theorem back_movement {b : ℝ} (hb : b ∈ m.node) (p : Cut)
    (ht : 0 ≤ t) (htv : t ≤ v) (hv : v ≤ b) :
    (m.back b v p).x - (m.back b t p).x ∈ Icc (c * (v-t)) (M * (v-t)) := by
  have move := PeriodicLift.displacement (m.ds b) c M (travel b hb) p
    (sub_nonneg.mpr hv) (sub_le_sub_left htv b)
    (show b - t ≤ elapsed (m.ds b) by rw [duration b hb]; exact sub_le_self _ ht)
  rw [show b - t - (b - v) = v - t by ring] at move
  exact move

theorem Good.left_movement (h : E.Good m 0) (f : Bool)
    (ht : 0 ≤ t) (htv : t ≤ v) (hv : v ≤ E.b) :
    (E.left m f v).x - (E.left m f t).x ∈ Icc (c * (v-t)) (M * (v-t)) :=
  back_movement travel duration h.last (E.leftTip f) ht htv hv

theorem Good.right_movement (h : E.Good m 0) (f : Bool)
    (ht : 0 ≤ t) (htv : t ≤ v) (hv : v ≤ E.a) :
    (E.right m f v).x - (E.right m f t).x ∈ Icc (c * (v-t)) (M * (v-t)) := by
  rw [right, ite_eq_left hv, right, ite_eq_left (htv.trans hv)]
  exact back_movement travel duration h.first (E.rightTip f) ht htv hv

theorem Good.left_advance (h : E.Good m 0) (f : Bool)
    (ht : 0 ≤ t) (htv : t ≤ v) (hv : v ≤ E.b) :
    (E.left m f t).x + c * (v-t) ≤ (E.left m f v).x :=
  le_sub_iff_add_le'.mp (h.left_movement travel duration f ht htv hv).1

theorem Good.right_advance (h : E.Good m 0) (f : Bool)
    (ht : 0 ≤ t) (htv : t ≤ v) (hv : v ≤ E.a) :
    (E.right m f t).x + c * (v-t) ≤ (E.right m f v).x :=
  le_sub_iff_add_le'.mp (h.right_movement travel duration f ht htv hv).1

/-- Only a point already at the stationary contact can fail to be strictly
behind the right boundary at a later time. -/
theorem Good.right_strict (h : E.Good m 0) (hc : 0 < c) (ht : 0 ≤ t)
    (htv : t < v) (_hv : v ≤ E.b) (hy : y ≤ (E.right m f t).x)
    (away : E.a ≤ t → y ≠ E.center f) : y < (E.right m f v).x := by
  have moving {u : ℝ} (lt : t < u) (hu : u ≤ E.a) : y < (E.right m f u).x :=
    hy.trans_lt ((lt_add_of_pos_right _ (mul_pos hc (sub_pos.mpr lt))).trans_le
      (h.right_advance travel duration f ht lt.le hu))
  rcases le_or_gt v E.a with early | late
  · exact moving htv early
  rw [E.right_at_wall m f late.le]
  rcases lt_or_ge t E.a with early | wall
  · exact (moving early le_rfl).trans_eq (E.right_at_wall m f le_rfl)
  exact (hy.trans_eq (E.right_at_wall m f wall)).lt_of_ne (away wall)

/-- The remaining time to the last tip controls the width down to zero,
including the degenerate passage of a point strip. -/
theorem Good.passage_cone (h : E.Good m 0) (f : Bool) (ht : t ∈ Icc E.a E.b) :
    (E.right m f t).x - (E.left m f t).x ∈ Icc (c * (E.b-t)) (M * (E.b-t)) := by
  rw [E.right_at_wall m f ht.1, ← E.left_terminal m f]
  exact h.left_movement travel duration f (h.start.trans ht.1) ht.2 le_rfl

theorem Good.passage_width (h : E.Good m 0) (hc : 0 < c) (f : Bool) :
    ∀ t ∈ Icc E.a E.b, (E.right m f t).x - (E.left m f t).x ≤ M * (E.b-E.a) := by
  intro t ht
  have start := (h.passage_cone travel duration f (left_mem_Icc.mpr h.order)).2
  rw [E.right_at_wall m f le_rfl] at start
  rw [E.right_at_wall m f ht.1]
  have advance := (h.left_movement travel duration f h.start ht.1 ht.2).1
  have mono := sub_nonneg.mp ((mul_nonneg hc.le (sub_nonneg.mpr ht.1)).trans advance)
  exact (sub_le_sub_left mono _).trans start

end Movement

/-- Two specified lifts have disjoint open sections even when their cuts meet. -/
theorem Apart.interiors {k l : ℤ} (h : Apart m f E F k l) (ht : t ≤ E.b) (hu : t ≤ F.b) :
    Disjoint (Ioo ((E.left m f t).x + k) ((E.right m f t).x + k))
      (Ioo ((F.left m f t).x + l) ((F.right m f t).x + l)) := by
  refine Set.disjoint_left.mpr fun _ he hf => ?_
  rcases h t ht hu with before | before
  · exact (he.2.trans_le before.1).not_ge hf.1.le
  · exact (hf.2.trans_le before.1).not_ge he.1.le

/-- Forgetting the split sides preserves the order of every translate. -/
theorem Apart.intervals (h : ∀ k l, Apart m f E F k l) (ht : t ≤ E.b) (hu : t ≤ F.b) :
    FiniteStrips.Apart ((E.left m f t).x, (E.right m f t).x)
      ((F.left m f t).x, (F.right m f t).x) := by
  intro k
  rcases h 0 k t ht hu with before | before
  · left
    simpa only [AssignedStrips.shift, Int.cast_zero, add_zero] using before.1
  · right
    simpa only [AssignedStrips.shift, Int.cast_zero, add_zero] using before.1

/-- Project the open cross-sections back to the physical circle in either
orientation, including sections that cross the seam. -/
theorem Apart.physical_interiors (h : ∀ k l, Apart m f E F k l) (ht : t ≤ E.b) (hu : t ≤ F.b) :
    Disjoint (project f '' Ioo (E.left m f t).x (E.right m f t).x)
      (project f '' Ioo (F.left m f t).x (F.right m f t).x) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
  have same : (y : Circle) = (x : Circle) := by
    cases f <;> simpa [project] using eq
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp same)
  rw [zsmul_eq_mul, mul_one] at hk
  rcases Apart.intervals h ht hu k with sep | sep
  · linarith only [hx.2, hy.1, hk, sep]
  · linarith only [hy.2, hx.1, hk, sep]

end Compete.End
end PeriodicEuler
end
end
