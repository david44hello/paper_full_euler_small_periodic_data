-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Backward
public import PeriodicEuler.Compete
public import PeriodicEuler.SlabInitialNet
public import PeriodicEuler.SlabRegular

@[expose] public section
noncomputable section
open Set Filter Metric
namespace PeriodicEuler
set_option autoImplicit false

namespace Cycle.Driver.End
open Backward

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {l r : ℝ} {w : Bool}

/-- The retained cut state supplies the exterior speed even in an empty cell.
Both orientations use the positive speeds of the oriented lift. -/
theorem Cell.Lift.forward {c : Cell z l r} (Q : c.Lift w)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R) :
    Compete.Forward Q.slab := by
  refine ⟨Q.speed.symm ▸ (c.f.cut_sound c.cut start).1.1, fun g hg => ?_⟩
  have pos := FanReadout.speed_floor_pos m
  exact ⟨pos.trans_le (Q.front_bounds hg).2.2.1, fun rare => pos.trans (Q.rare_mem hg rare).1⟩

/-- At launch the initial row also gives positivity directly. -/
theorem Cell.InitialRow.forward {c : Cell z 0 r} {row : List LaunchSpeeds.Front}
    (h : c.InitialRow row) (Q : c.Lift w) : Compete.Forward Q.slab := by
  refine ⟨h.sound_pos Q, fun g hg => ?_⟩
  obtain ⟨hr, hw⟩ := h.speeds Q g hg
  exact ⟨hr, fun rare => hw.mp (by simp [Front.W, rare])⟩

end Cycle.Driver.End

namespace Backward

/-- Integrate the two speed inequalities by splitting at exceptional times.
Continuity suffices at both ends of each piece. -/
private theorem movement_of_cofinite {y : ℝ → ℝ} {a b L U : ℝ} (hc : Continuous y)
    (hab : a ≤ b)
    (hd : ∀ᶠ t in cofinite, t ∈ Ioo a b → ∃ v ∈ Icc L U, HasDerivAt y (-v) t) :
    y a - y b ∈ Icc (L * (b-a)) (U * (b-a)) := by
  suffices aux : ∀ E : Set ℝ, E.Finite → ∀ l r : ℝ, l ≤ r →
      (∀ t ∈ Ioo l r, t ∉ E → ∃ v ∈ Icc L U, HasDerivAt y (-v) t) →
      y l - y r ∈ Icc (L * (r-l)) (U * (r-l)) by
    exact aux _ (show {t | ¬(t ∈ Ioo a b → ∃ v ∈ Icc L U, HasDerivAt y (-v) t)}.Finite
      from hd) a b hab (fun _ ht he => not_not.mp he ht)
  intro E fin
  induction E, fin using Set.Finite.induction_on with
  | empty =>
    intro l r h he
    rcases h.eq_or_lt with rfl | lt
    · simp
    have diff : DifferentiableOn ℝ y (Ioo l r) :=
      fun t ht => (he t ht (by simp)).choose_spec.2.differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, eq⟩ := exists_deriv_eq_slope y lt hc.continuousOn diff
    obtain ⟨v, hv, hy⟩ := he t ht (by simp)
    rw [hy.deriv, eq_div_iff (sub_pos.mpr lt).ne', neg_mul, neg_eq_iff_eq_neg,
      neg_sub] at eq
    rw [← eq]
    exact ⟨mul_le_mul_of_nonneg_right hv.1 (sub_nonneg.mpr lt.le),
      mul_le_mul_of_nonneg_right hv.2 (sub_nonneg.mpr lt.le)⟩
  | @insert t E _ _ ih =>
    intro l r h he
    by_cases ht : t ∈ Ioo l r
    · have left := ih l t ht.1.le (fun x hx hn =>
        he x ⟨hx.1, hx.2.trans ht.2⟩ (by simp [hx.2.ne, hn]))
      have right := ih t r ht.2.le (fun x hx hn =>
        he x ⟨ht.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hn]))
      exact ⟨by linarith only [left.1, right.1], by linarith only [left.2, right.2]⟩
    apply ih l r h
    intro x hx hn
    exact he x hx (by simp [hn, show x ≠ t from fun eq => ht (eq ▸ hx)])

/-- In backward elapsed time the position decreases by the integral of the
oriented speed. Either cut may be a time at which the trace bends. -/
theorem Slab.back_movement (D : Slab) {L U : ℝ}
    (gap : ∀ t x, sound D.c D.fs t x ∈ Icc L U)
    (rare : ∀ g ∈ D.fs, g.kind = .rare → g.v ∈ Icc L U)
    (q : Cut) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.T) :
    (D.back q a).x - (D.back q b).x ∈ Icc (L * (b-a)) (U * (b-a)) := by
  apply movement_of_cofinite (trace_lip D.c D.fs q).continuous hab
  filter_upwards [D.diagram.regular q] with t reg
  intro ht
  rcases reg (Ioo_subset_Ioo ha hb ht) with ⟨_, x, line⟩ | ⟨g, hg, hk, line⟩
  · exact ⟨_, gap _ _, line.hasDerivAt_iff.mpr (line_deriv x _ t)⟩
  exact ⟨_, rare g hg hk, line.hasDerivAt_iff.mpr (line_deriv g.x g.v t)⟩

private theorem sound_mem_of_right {c L U : ℝ} {fs : List Front} (hc : c ∈ Icc L U)
    (hr : ∀ g ∈ fs, g.right ∈ Icc L U) (t x : ℝ) : sound c fs t x ∈ Icc L U := by
  induction fs with
  | nil => exact hc
  | cons g fs ih =>
    rw [sound]
    split
    · exact ih fun _ hg => hr _ (List.mem_cons_of_mem g hg)
    exact hr g List.mem_cons_self

end Backward

namespace Cycle.Driver.End.Cell.Lift
open Backward

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {l r : ℝ} {c : Cell z l r} {w : Bool} (Q : c.Lift w)

/-- Solver bounds on every closed subinterval, for either side of the cut. -/
theorem back_movement (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (q : Cut) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Q.slab.T) :
    (Q.slab.back q a).x - (Q.slab.back q b).x ∈ Icc (m.M⁻¹ * (b-a)) (m.J * (b-a)) :=
  Q.slab.back_movement (Q.sound_mem start)
    (fun _ hg hk => Ioo_subset_Icc_self (Q.rare_mem hg hk)) q ha hab hb

/-- The chart bounds both states of each lifted front. A rarefaction speed
lies strictly between them, including after reflection and speed adjustment. -/
theorem chart_movement (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (A : Width.PhysicalChart G base) (cover : d.R ≤ A.δ)
    (q : Cut) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Q.slab.T) :
    (Q.slab.back q a).x - (Q.slab.back q b).x ∈ Icc (A.cMin * (b-a)) (A.cMax * (b-a)) := by
  have speed {y : State} (hy : y ∈ closedBall base d.R) :
      G.soundSpeed y ∈ Icc A.cMin A.cMax :=
    A.speed_mem (closedBall_subset_closedBall cover hy)
  have outer : Q.slab.c ∈ Icc A.cMin A.cMax := by
    rw [Q.speed]
    exact speed (c.f.cut_ball c.cut start)
  have states (g : Front) (hg : g ∈ Q.slab.fs) :
      g.left ∈ Icc A.cMin A.cMax ∧ g.right ∈ Icc A.cMin A.cMax := by
    obtain ⟨n, hn, k, rfl⟩ := Q.origin g hg
    obtain ⟨hl, hr⟩ := c.f.live_ball n hn
    cases w
    · exact ⟨speed hr, speed hl⟩
    exact ⟨speed hl, speed hr⟩
  refine Q.slab.back_movement (sound_mem_of_right outer (fun g hg => (states g hg).2))
    ?_ q ha hab hb
  intro g hg rare
  have lax := (Q.front_bounds hg).1
  simp only [Front.Speeds, rare] at lax
  obtain ⟨hl, hr⟩ := states g hg
  exact ⟨hl.1.trans lax.1.le, lax.2.le.trans hr.2⟩

/-- The driver chosen for the run already lies in its width chart. -/
theorem chosen_movement {L : Localize.LineSolver G base} {fans : LineModels L}
    {s : SoundChoice m fans} (chosen : UnitRuns.Chosen s d)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (q : Cut) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Q.slab.T) :
    (Q.slab.back q a).x - (Q.slab.back q b).x ∈
      Icc (s.chart.cMin * (b-a)) (s.chart.cMax * (b-a)) :=
  Q.chart_movement start s.chart (chosen.radius.le.trans
    ((s.region.trans (min_le_right _ _)).trans (s.chart.subflightBox m).inside)) q ha hab hb

end Cycle.Driver.End.Cell.Lift
end PeriodicEuler
end
end
