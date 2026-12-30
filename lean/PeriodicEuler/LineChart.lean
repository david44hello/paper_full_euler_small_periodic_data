-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Charts
public import PeriodicEuler.Constant
public import PeriodicEuler.FrozenFront

@[expose] public section
noncomputable section
open Filter Metric Set
namespace PeriodicEuler

/-- Restrict the conservation chart to a closed ball where all six fields
in the weak formulation are continuously differentiable. -/
theorem Gas.Regular.line_chart {G : Gas} {base : State} (gas : G.Regular base)
    {r : ℝ} (hr : 0 < r) :
    ∃ R C : ℝ, 0 < R ∧ R ≤ r ∧ ChartBounds G (closedBall base R) C ∧
      (∀ x ∈ closedBall base R, InChart G x) ∧
      (∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
          entropy] : List (State → ℝ)),
        ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x) := by
  obtain ⟨V, hV, C, chart⟩ := gas.exists_chartBounds
  let box := gas.solver.frozenBox
  obtain ⟨d, hd, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (closedBall_mem_nhds base box.positive))
  have inside := (closedBall_subset_closedBall (x := base) (min_le_right r d)).trans sub
  have regular (x : State) (hx : x ∈ closedBall base (min r d)) : G.Regular x :=
    gas.solver.estimates.regular x (box.subset (inside hx).2)
  refine ⟨min r d, C, lt_min hr hd, min_le_left _ _, ?_, fun x hx => (regular x hx).at_base, ?_⟩
  · exact ⟨chart.positive,
      fun x hx y hy => chart.forward x (inside hx).1 y (inside hy).1,
      fun x hx y hy => chart.backward x (inside hx).1 y (inside hy).1⟩
  intro f hf x hx
  have h := regular x hx
  have vol : ContDiffAt ℝ 1 G.volumeAt x :=
    (h.vol_smooth.comp x contDiffAt_snd).of_le (by simp)
  have vel : ContDiffAt ℝ 1 velocity x := contDiffAt_fst
  have pres : ContDiffAt ℝ 1 pressure x := contDiffAt_snd.fst
  have ent : ContDiffAt ℝ 1 entropy x := contDiffAt_snd.snd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact vol
  · exact vel
  · exact pres
  · obtain ⟨U, hU, mem, he, _⟩ := h.localLaw
    have energy : ContDiffAt ℝ 1 G.energy (G.volumeAt x, entropy x) :=
      (he.contDiffAt (hU.mem_nhds mem)).of_le (by simp)
    exact (energy.comp x (vol.prodMk ent)).add ((vel.pow 2).div_const 2)
  · exact pres.mul vel
  · exact ent

end PeriodicEuler
end
end
