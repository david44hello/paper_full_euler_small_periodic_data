-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageScene
public import PeriodicEuler.TerminalSections

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Cycle.Driver.End
open InitialBoundary (orient)
open Backward (Cut Inside)
open AssignedStrips (lo hi)
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (small : m.J * b < 1 / 2)

open AssignedStrips (initialFronts)
open UnitInteractions (mass)

private theorem pool_launch_mass {α : Type*} (S : Finset α) (σ : α → ℝ) :
    mass (S.val.map σ) = ∑ f ∈ S, |σ f| := by
  simp only [mass, Multiset.map_map]
  rfl

/-- The launch roster equals the sum over actual selected initial segments. -/
theorem Cycle.Driver.End.Division.pool_launch (keep : ℕ → Prop) :
    mass ((q.packetBook s hb w).occ.roster keep 0) =
      ∑ f ∈ (initialFronts (q.charts w)).filter (fun f => keep ((q.strandBook s w hb).name f)),
        |q.strength w f| := by
  let a := q.strandBook s w hb
  have h₀ : (a.live 0).val =
      (initialFronts (q.charts w)).val.map a.name := by
    exact a.initial
  have hσ : a.strength ∘ a.name = q.strength w := by
    funext f
    exact a.strength_name f
  change mass ((((q.packetBook s hb w).live 0).filter keep).val.map
    (q.packetBook s hb w).σ) = _
  rw [q.packet_live, q.packet_strength]
  change mass (((a.live 0).val.filter keep).map a.strength) = _
  rw [h₀, Multiset.filter_map, Multiset.map_map, hσ]
  exact pool_launch_mass
    ((initialFronts (q.charts w)).filter (fun f => keep (a.name f)))
    (q.strength w)

end PeriodicEuler
end
end
