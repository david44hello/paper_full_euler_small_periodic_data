-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CauchyUnit
public import PeriodicEuler.LocalTheory

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory FrontConvergence Localize Budget
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

/-- Consistency at an isolated cut and the Lax solutions suffice.
Both the velocity-drop test for shocks and the size bound are
conclusions here. The tested radius may be smaller than the radius
of the invariant set of profiles. -/
theorem Cauchy.Elementary.models {q : Cauchy G base R} (fan : q.Elementary)
    (gas : G.Regular base) (a : SmallSemigroup G base R) (same : a.S = q.S)
    (seeds : ∀ u ∈ a.dom, LineStart G base q.δ u)
    (hr : 0 < R) (chart : ChartBounds G (closedBall base R) C)
    (valid : ∀ x ∈ closedBall base R, InChart G x) : Nonempty a.Riemann := by
  let L := a.solver hr chart valid
  obtain ⟨d,hd,shock⟩ := gas.strictSpeeds
  let r := min L.smallRadius (min d fan.radius)
  have h : 0 < r := lt_min L.smallRadius_pos (lt_min hd fan.positive)
  have le : r ≤ L.smallRadius := min_le_left _ _
  have small : closedBall base r ⊆ closedBall base d :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
  have sub : closedBall base r ⊆ closedBall base fan.radius :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  have cones (l : State) (hl : l ∈ closedBall base r) (u : State) (hu : u ∈ closedBall base r) :=
    fan.exterior a same seeds hr chart valid ((mem_closedBall.mp hl).trans le)
      ((mem_closedBall.mp hu).trans le)
  refine ⟨⟨fan.fan,fan.diagonal,?_,r,a.speed,C*a.M*C,h,
    mul_nonneg (mul_nonneg chart.positive.le a.bound) chart.positive.le,cones,?_,?_,?_,?_⟩⟩
  · intro u hu
    rw [same]
    exact fan.consistent u (seeds _ hu)
  · intro l hl u hu
    exact fan.height a same seeds hr chart valid difference_of_shifts
      ((mem_closedBall.mp hl).trans le) ((mem_closedBall.mp hu).trans le) (cones _ hl _ hu).1
  · intro l hl u hu s drop rh
    apply fan.shock l (sub hl) u (sub hu) s rh
    have signs := shock l (small hl) u (small hu)
    rcases lt_trichotomy s 0 with neg|zero|pos
    · exact Or.inl ⟨neg,signs.z_shock rh drop neg⟩
    · have mass := rh.mass
      rw [zero,zero_mul] at mass
      exact False.elim (drop.ne (sub_eq_zero.mp mass.symm).symm)
    exact Or.inr ⟨pos,signs.w_shock rh drop pos⟩
  · exact fun l hl u hu => fan.contact l (sub hl) u (sub hu)
  exact fun l hl u hu => fan.rare l (sub hl) u (sub hu)

/-- Assemble the line input in one fixed chart at each small radius. -/
theorem CauchyTheory.standard_of_borel (src : CauchyTheory G base)
    (gas : G.Regular base) (borel : Cauchy.BorelFromLine) : StandardLine G base := by
  obtain ⟨r₀,hr₀,source⟩ := src gas.fields
  obtain ⟨r,C,hr,cap,chart,valid,smooth⟩ := gas.line_chart hr₀
  refine ⟨r,hr,?_⟩
  rintro R ⟨pos,le⟩
  have sub := closedBall_subset_closedBall (x := base) le
  have c : ChartBounds G (closedBall base R) C :=
    ⟨chart.positive,fun x hx y hy => chart.forward x (sub hx) y (sub hy),
      fun x hx y hy => chart.backward x (sub hx) y (sub hy)⟩
  obtain ⟨q,⟨fan⟩⟩ := source R ⟨pos,le.trans cap⟩
  obtain ⟨a,same,seeds⟩ := q.unit c borel pos (fun f hf x hx => smooth f hf x (sub hx))
  exact ⟨a,fan.models gas a same seeds pos c (fun x hx => valid x (sub hx))⟩

end PeriodicEuler
end
end
