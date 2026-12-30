-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalEvolution
public import PeriodicEuler.LocalGaps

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

theorem gap_first {p q : Profile} (le : a ≤ b) (r : Profile)
    (eq : EqOn p q (Ioo a b)) : gap a b p r = gap a b q r :=
  intervalIntegral.integral_congr_Ioo_of_le le fun _ hx =>
    congrArg (fun y => dist y _) (eq hx)

/-- The comparison flow is used only inside the fixed spatial window.
Every selected restart has a small initial profile on the whole line. -/
structure Restarts (L : LineSolver G base) (W : Flow) (a b t : ℝ) where
  Z : ℝ → Flow
  line : ∀ s ∈ Icc 0 t, L.line (Z s)
  data : ∀ s ∈ Icc 0 t, LineData base L.radius (Z s 0)
  same : ∀ s ∈ Icc 0 t, EqOn (Z s 0) (W s) (Ioo a b)

theorem restarts (L : LineSolver G base) (W : Flow) (a b : ℝ) (ht : t ≤ 1)
    (data : ∀ s ∈ Icc (0:ℝ) 1, LineData base L.radius (truncate base (W s) a b)) :
    Nonempty (Restarts L W a b t) := by
  have existsZ (u : ℝ) : ∃ P, u ∈ Icc 0 t → L.line P ∧ P 0 = truncate base (W u) a b := by
    by_cases hu : u ∈ Icc 0 t
    · obtain ⟨P,hP,eq⟩ := L.solve_exact (data u ⟨hu.1,hu.2.trans ht⟩)
      exact ⟨P,fun _ => ⟨hP,eq⟩⟩
    exact ⟨W,fun h => (hu h).elim⟩
  choose Z hZ using existsZ
  refine ⟨Z,fun s hs => (hZ s hs).1,?_,?_⟩
  · intro s hs
    rw [(hZ s hs).2]
    exact data s ⟨hs.1,hs.2.trans ht⟩
  intro s hs
  rw [(hZ s hs).2]
  exact (truncate_eq _ _ _ _).mono Ioo_subset_Icc_self

namespace Restarts
variable (r : Restarts L W a b t)

def distAt (V : Flow) (d u : ℝ) := win a b d t (r.Z u (t-u)) (V t)

theorem space (hd : 0 ≤ d) (hs : 0 ≤ s) :
    Ioo (a+d*s) (b-d*s) ⊆ Ioo a b :=
  Ioo_subset_Ioo (le_add_of_nonneg_right (mul_nonneg hd hs))
    (sub_le_self _ (mul_nonneg hd hs))

theorem compare (line : L.line V) (stable : LocalStable L K) (resume : L.Resumable)
    (hd : L.speed ≤ d) (ht : t ∈ Icc (0:ℝ) 1) (order : a+d*t ≤ b-d*t)
    (hs : 0 ≤ s) (le : s ≤ u) (hu : u ≤ t) :
    |r.distAt V d u - r.distAt V d s| ≤ K * win a b d u (r.Z u 0) (r.Z s (u-s)) := by
  have l₁ := r.line u ⟨hs.trans le,hu⟩
  have l₂ := r.line s ⟨hs,le.trans hu⟩
  have x := L.bv l₁ (t-u) ⟨sub_nonneg.mpr hu,(sub_le_self _ (hs.trans le)).trans ht.2⟩
  have y := L.bv l₂ (t-s) ⟨sub_nonneg.mpr (le.trans hu),(sub_le_self _ hs).trans ht.2⟩
  exact (bv_gap x y (L.bv line _ ht) order).2.2.1.trans
    (stable.advance resume _ _ l₁ l₂ hd ht.2 order hs le hu)

theorem short_gap (hd : 0 ≤ d) (ht : t ≤ 1) (order : a+d*t ≤ b-d*t)
    (hs : 0 ≤ s) (le : s ≤ u) (hu : u ≤ t)
    {H M : ℝ} (lip : gap a b (W u) (W s) ≤ H * |u-s|)
    (move : gap a b (r.Z s (u-s)) (r.Z s 0) ≤ M * (u-s)) :
    win a b d u (r.Z u 0) (r.Z s (u-s)) ≤ (H+M) * (u-s) := by
  have ord := win_order hd order hu
  have span := mul_nonneg hd (hs.trans le)
  have hab := (le_add_of_nonneg_right span).trans (ord.trans (sub_le_self _ span))
  have atU := r.line u ⟨hs.trans le,hu⟩
  have atS := r.line s ⟨hs,le.trans hu⟩
  have x := L.bv atU 0 ⟨le_rfl,zero_le_one⟩
  have y := L.bv atS 0 ⟨le_rfl,zero_le_one⟩
  have z := L.bv atS (u-s) ⟨sub_nonneg.mpr le,(sub_le_self _ hs).trans (hu.trans ht)⟩
  refine (bv_gap_mono x z (le_add_of_nonneg_right span) ord (sub_le_self _ span)).trans
    ((bv_gap x y z hab).2.1.trans ?_)
  rw [gap_first hab _ (r.same u ⟨hs.trans le,hu⟩),
    gap_congr hab _ (r.same s ⟨hs,le.trans hu⟩),(bv_gap y z x hab).1,add_mul]
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at lip
  exact add_le_add lip move

theorem terminal (hd : 0 ≤ d) (ht : 0 ≤ t) (order : a+d*t ≤ b-d*t) :
    r.distAt V d t = win a b d t (W t) (V t) := by
  rw [distAt,sub_self]
  exact gap_first order _ ((r.same t ⟨ht,le_rfl⟩).mono (space hd ht))

theorem initial (line : L.line V) (stable : LocalStable L K) (hd : L.speed ≤ d)
    (ht : t ∈ Icc (0:ℝ) 1) (order : a+d*t ≤ b-d*t) :
    r.distAt V d 0 ≤ K * gap a b (W 0) (V 0) := by
  have le := win_order (L.speed_nonneg.trans hd) order ht.1
  simp only [mul_zero,add_zero,sub_zero] at le
  have h := stable.shrink (r.Z 0) V (r.line 0 ⟨le_rfl,ht.1⟩) line hd
    (show t-0 ∈ Icc (0:ℝ) 1 by rwa [sub_zero]) order
  rw [distAt,sub_zero]
  simpa only [win,sub_zero,mul_zero,add_zero,gap_first le _ (r.same 0 ⟨le_rfl,ht.1⟩)] using h

end Restarts
end FrontConvergence

end PeriodicEuler
end
end
