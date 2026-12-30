-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolFrame
public import PeriodicEuler.PassageTests
public import PeriodicEuler.PoolLinear

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice SelectedFrames
open UnitInteractions (mass mass_nonneg totals)
set_option autoImplicit false

/-- Restrict a launch allocation by returning the omitted packets to each fan. -/
theorem LongBudget.Sections.restrict {ι : Type*} {v : Dense.Run ι}
    {s : LongBudget.Sample v.ε} {J J' : Finset ι} (g : LongBudget.Sections v s J)
    (sub : J' ⊆ J) : Nonempty (LongBudget.Sections v s J') := by
  let a : LongBudget.Initial (s.packets g.f) J' g.cut := {
    take := g.initial.take
    allocated := by
      intro x hx
      obtain ⟨rest, eq⟩ := g.initial.allocated x hx
      refine ⟨(∑ j ∈ J \ J', g.initial.take j x) + rest, ?_⟩
      rw [← add_assoc, add_comm _ (∑ j ∈ J \ J', g.initial.take j x), Finset.sum_sdiff sub]
      exact eq
    location := fun j hj => g.initial.location j (sub hj) }
  exact ⟨g.f, g.cut, fun _ hi _ hj => g.apart (sub hi) (sub hj), a,
    fun j hj => g.width j (sub hj), fun j hj => g.read j (sub hj)⟩

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k : ℝ} {ι : Type}

/-- Both launch fans and the full list of physical changes give a common cap
for all families with sections and a survey of any prefix. -/
theorem UnitRuns.Full.pool_mass_cap (h : UnitRuns.Full s U t b k) (n : ℕ)
    (v : Dense.Run ι) (eq : v.ε = h.mesh.η n) :
    ∃ A : ℝ, ∀ J, Nonempty (LongBudget.Sections v (launchSample h n false eq) J) →
      (∃ N ≤ (h.run n).last, Nonempty (SourceSplit.Survey (h.scene n) N s.chart.cMin v J)) →
      ∑ j ∈ J, (v.V j + v.S j) ≤ A := by
  let a := launchSample h n false eq
  let fan (f : Bool) := ∑ x ∈ a.mesh.nodes, mass ((a.packets f).fan x)
  have pos (f : Bool) : 0 ≤ fan f := Finset.sum_nonneg fun _ _ => mass_nonneg _
  refine ⟨fan false + fan true + (totals (h.scene n).event (h.run n).last).N, ?_⟩
  rintro J ⟨g⟩ ⟨N, le, ⟨q⟩⟩
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl g.read, Finset.sum_congr rfl q.source]
  apply add_le_add
  · refine (LongBudget.Initial.sum_le_fan a g.f g.initial).trans ?_
    change fan g.f ≤ fan false + fan true
    cases g.f
    · exact le_add_of_nonneg_right (pos true)
    · exact le_add_of_nonneg_left (pos false)
  · refine (Charge.Strip.sources_le_change q.cuts q.edit).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
      fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

end PeriodicEuler
end
end
