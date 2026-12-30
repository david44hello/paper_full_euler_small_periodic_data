-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open LongBudget
open UnitInteractions (mass)
/-- A common cap from the entire sampled fan, without any eligibility test. -/
theorem LongBudget.Initial.sum_le_fan {ε : ℝ} (s : Sample ε) (f : Bool)
    {α : Type} {J : Finset α} {p : α → Decay.Piece}
    (g : Initial (s.packets f) J p) :
    ∑ j ∈ J, g.strength j ≤ ∑ x ∈ s.mesh.nodes, mass ((s.packets f).fan x) := by
  let M : Multiset ℝ →+ ℝ := AddMonoidHom.mk' mass (by
    intro u v
    rw [UnitInteractions.mass_add])
  calc
    ∑ j ∈ J, g.strength j =
        ∑ j ∈ J, ∑ x ∈ s.mesh.nodes, M (g.take j x) := by
      rfl
    _ = ∑ x ∈ s.mesh.nodes, ∑ j ∈ J, M (g.take j x) :=
      Finset.sum_comm
    _ ≤ ∑ x ∈ s.mesh.nodes, M ((s.packets f).fan x) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨rest, hrest⟩ := g.allocated x hx
      rw [← map_sum, ← hrest, map_add]
      exact le_add_of_nonneg_right (UnitInteractions.mass_nonneg rest)

end PeriodicEuler
end
end
