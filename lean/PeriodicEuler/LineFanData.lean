-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab
public import PeriodicEuler.LocalFans

@[expose] public section
noncomputable section
open Set Filter
namespace PeriodicEuler
namespace LineFans

open Localize FrontConvergence

set_option autoImplicit false

/-! Line data for the isolated Riemann problem. Each increment is switched
on at its threshold, so the value at a jump is its right trace. -/

/-- Add the indicated increments to the far left state on their closed right rays. -/
def steps (base : State) : List (ℝ × State) → Profile
  | [] => fun _ => base
  | j :: js => fun x => jump 0 j.2 j.1 x + steps base js x

theorem steps_right (base : State) (js : List (ℝ × State)) (x : ℝ) :
    ContinuousWithinAt (steps base js) (Ici x) x := by
  induction js with
  | nil => exact continuousWithinAt_const
  | cons j js ih =>
    have h : ContinuousWithinAt (jump 0 j.2 j.1) (Ici x) x := by
      by_cases hx : x < j.1
      · apply (continuousWithinAt_const (b := (0 : State))).congr_of_eventuallyEq_of_mem _
          self_mem_Ici
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with y hy
        exact ite_eq_left hy
      · apply (continuousWithinAt_const (b := j.2)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact ite_eq_right (not_lt.mpr ((le_of_not_gt hx).trans hy))
    exact h.add ih

private theorem variation_add (f g : Profile) :
    eVariationOn (fun x => f x + g x) univ ≤ eVariationOn f univ + eVariationOn g univ := by
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := f) (n := n) hu hs)
    (eVariationOn.sum_le (f := g) (n := n) hu hs))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => edist_add_add_le _ _ _ _

private theorem variation_increment (a : ℝ) (w : State) :
    eVariationOn (jump 0 w a) univ ≤ ENNReal.ofReal ‖w‖ := by
  let cut (x : ℝ) : ℝ := if x < a then 0 else 1
  let value (y : ℝ) : State := if y = 0 then 0 else w
  have mono : Monotone cut := by
    intro x y h
    unfold cut
    split_ifs <;> linarith
  have mem : MapsTo cut univ ({0, 1} : Set ℝ) := by
    intro x _
    unfold cut
    split <;> simp
  have eq : jump 0 w a = value ∘ cut := by
    funext x
    by_cases h : x < a <;> simp [jump, value, cut, h]
  rw [eq]
  refine (eVariationOn.comp_le_of_monotoneOn value cut (mono.monotoneOn _) mem).trans ?_
  simp [eVariationOn.pair, value, edist_dist]

/-- Each indicator increment costs at most its norm, even for coincident thresholds. -/
theorem variation_steps (base : State) (js : List (ℝ × State)) :
    eVariationOn (steps base js) univ ≤ (js.map fun j => ENNReal.ofReal ‖j.2‖).sum := by
  induction js with
  | nil =>
    rw [steps, List.map_nil, List.sum_nil, nonpos_iff_eq_zero, eVariationOn.eq_zero_iff]
    exact fun _ _ _ _ => edist_self base
  | cons j js ih =>
    rw [steps, List.map_cons, List.sum_cons]
    exact (variation_add _ _).trans (add_le_add (variation_increment j.1 j.2) ih)

/-- The two states occupy [-1,0) and [0,1), with the same base state on both tails. -/
def cutoff (base u v : State) : Profile := fun x =>
  if x < -1 then base else if x < 0 then u else if x < 1 then v else base

theorem cutoff_eq_jump (base u v : State) :
    EqOn (cutoff base u v) (jump u v 0) (Ioo (-1) 1) := by
  intro x hx
  simp only [cutoff, jump, ite_eq_right (not_lt.mpr hx.1.le), ite_eq_left hx.2]

theorem cutoff_eq_steps (base u v : State) :
    cutoff base u v = steps base [(-1, u - base), (0, v - u), (1, base - v)] := by
  funext x
  simp only [cutoff, steps, jump]
  split_ifs <;> first | linarith | abel

theorem variation_cutoff (base u v : State) :
    eVariationOn (cutoff base u v) univ ≤
      ENNReal.ofReal (dist u base + dist v u + dist base v) := by
  rw [cutoff_eq_steps]
  refine (variation_steps _ _).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← dist_eq_norm]
  rw [ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
    ENNReal.ofReal_add dist_nonneg dist_nonneg, add_assoc]

variable {G : Gas} {base u v : State} (L : LineSolver G base)

theorem four_mul_smallRadius_le : 4 * L.smallRadius ≤ L.radius := by
  have h : (4 : ℝ) ≤ (L.periods : ℝ) + 2 := by
    unfold LineSolver.periods
    linarith [Nat.le_ceil (2 * L.speed + 4), L.speed_nonneg]
  refine (mul_le_mul_of_nonneg_right h L.smallRadius_pos.le).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < L.periods + 2)).mp le_rfl

/-- The two outside jumps each cost at most one small radius and the
central jump costs at most two. -/
theorem cutoff_data (hu : dist u base ≤ L.smallRadius) (hv : dist v base ≤ L.smallRadius) :
    LineData base L.radius (cutoff base u v) := by
  have hsize := four_mul_smallRadius_le L
  have hle : L.smallRadius ≤ L.radius := by linarith [L.smallRadius_pos]
  refine ⟨?_, ?_, ?_, -1, 1, by norm_num, ?_⟩
  · rw [cutoff_eq_steps]
    exact steps_right _ _
  · intro x
    unfold cutoff
    split_ifs
    · simpa using L.radius_pos.le
    · exact hu.trans hle
    · exact hv.trans hle
    · simpa using L.radius_pos.le
  · refine (variation_cutoff base u v).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [dist_comm base v]
    linarith [dist_triangle_right v u base]
  · intro x hx
    unfold cutoff
    split_ifs with hl hm hr
    · rfl
    · exact (hx ⟨le_of_not_gt hl, hm.le.trans zero_le_one⟩).elim
    · exact (hx ⟨le_of_not_gt hl, hr.le⟩).elim
    · rfl

end LineFans
end PeriodicEuler
end
end
