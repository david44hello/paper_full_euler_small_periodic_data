-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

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

/-- Local stability compares two solutions of the same line semigroup
on a closed time interval of length at most one. -/
def LocalStable (L : LineSolver G base) (K : ℝ) : Prop :=
  ∀ P Q : Flow, L.line P → L.line Q → ∀ a b t : ℝ, t ∈ Icc (0:ℝ) 1 →
    a + L.speed*t ≤ b - L.speed*t →
    gap (a + L.speed*t) (b - L.speed*t) (P t) (Q t) ≤ K * gap a b (P 0) (Q 0)

/-- Uniform time bound on the runs that start in the small data ball.
Only the forward difference from the initial slice is needed. -/
def SmallStartTime (L : LineSolver G base) : Prop :=
  ∀ a b : ℝ, a ≤ b → ∃ M : ℝ, 0 ≤ M ∧
    ∀ P : Flow, L.line P → LineData base L.radius (P 0) →
      ∀ h ∈ Icc (0:ℝ) 1, gap a b (P h) (P 0) ≤ M*h

def win (a b d s : ℝ) := gap (a + d*s) (b - d*s)

theorem win_order (hd : 0 ≤ d) (endpoints : a+d*t ≤ b-d*t) (le : s ≤ t) :
    a+d*s ≤ b-d*s :=
  (add_le_add_right (mul_le_mul_of_nonneg_left le hd) a).trans
    (endpoints.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left le hd) _))

theorem bv_gap_mono {f g : Profile} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) (lo : a ≤ s) (ord : s ≤ t) (hi : t ≤ b) :
    gap s t f g ≤ gap a b f g := by
  apply intervalIntegral.integral_mono_interval lo ord hi (ae_of_all _ fun _ => dist_nonneg)
  simp only [dist_eq_norm]
  exact ((hf.intervalIntegrable (subset_univ _)).sub
    (hg.intervalIntegrable (subset_univ _))).norm

/-- Compare two exact runs between the same intermediate and final
windows. Extra shrinkage only decreases the error. -/
theorem LocalStable.shrink (stable : LocalStable L K) (p q : Flow)
    (hp : L.line p) (hq : L.line q) (hd : L.speed ≤ d)
    (dur : t-u ∈ Icc (0:ℝ) 1) (order : a+d*t ≤ b-d*t) :
    win a b d t (p (t-u)) (q (t-u)) ≤ K * win a b d u (p 0) (q 0) := by
  have move := mul_le_mul_of_nonneg_right hd dur.1
  have lo : a + d*u + L.speed*(t-u) ≤ a+d*t := by linarith only [move]
  have hi : b-d*t ≤ b - d*u - L.speed*(t-u) := by linarith only [move]
  exact (bv_gap_mono (L.bv hp _ dur) (L.bv hq _ dur) lo order hi).trans
    (stable p q hp hq _ _ _ dur (lo.trans (order.trans hi)))

/-- Propagate the earlier exact run to the later restart time. The
comparison at the terminal time is on one fixed window. -/
theorem LocalStable.advance (stable : LocalStable L K) (resume : L.Resumable)
    (p q : Flow) (hp : L.line p) (hq : L.line q) (hd : L.speed ≤ d)
    (ht : t ≤ 1) (order : a+d*t ≤ b-d*t)
    (hs : 0 ≤ s) (le : s ≤ u) (hu : u ≤ t) :
    win a b d t (p (t-u)) (q (t-s)) ≤ K * win a b d u (p 0) (q (u-s)) := by
  have dt : u-s ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr le,(sub_le_self _ hs).trans (hu.trans ht)⟩
  obtain ⟨R,hR,eq⟩ := resume hq (u-s) dt
  have last : R (t-u) = q (t-s) := by
    have same := eq (show t-u ∈ Icc 0 (1-(u-s)) from
      ⟨sub_nonneg.mpr hu,by linarith only [ht,hs]⟩)
    simpa only [show u-s + (t-u) = t-s by ring] using same
  have first : R 0 = q (u-s) := by
    simpa only [add_zero] using eq (left_mem_Icc.mpr (sub_nonneg.mpr dt.2))
  rw [← first,← last]
  exact stable.shrink p R hp hR hd
    ⟨sub_nonneg.mpr hu,(sub_le_self _ (hs.trans le)).trans ht⟩ order

/-- The local comparison may use any restart agreeing inside the
window, without having to specify values on the collars. -/
theorem restart_eq {P Q : Flow} (hp : L.line P) (hq : L.line Q)
    (same : EqOn (P 0) (Q 0) (Ioo a b)) (hd : L.speed ≤ d) (hs : 0 ≤ s)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    EqOn (P r) (Q r) (Ioo (a+d*(s+r)) (b-d*(s+r))) := by
  have le : L.speed*r ≤ d*(s+r) :=
    (mul_le_mul_of_nonneg_right hd hr.1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) (L.speed_nonneg.trans hd))
  exact (L.line_agree hp hq same hr).mono
    (Ioo_subset_Ioo (add_le_add_right le _) (sub_le_sub_left le _))

end FrontConvergence

end PeriodicEuler
end
end
