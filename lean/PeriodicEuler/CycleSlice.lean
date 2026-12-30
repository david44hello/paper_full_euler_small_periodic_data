-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTrace

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry

/-- A row on the covering line, in the chosen order of the actual scene.
The sign comes from the side data, even when the same strength occurs
at different sites. A residual contributes to none of the three lists. -/
def display (F : Scene ℕ) (f : Data) (l : List ℕ) (k : Family) : List Crossings.Front :=
  l.filterMap fun i => match (f i).kind with
    | none => none
    | some a => if a.1 = k then some ⟨F.x i,a.2⟩ else none

/-- Different labels for a mixed crossing are allowed. Between two
physical edits the signed family and the lift of the path are retained. -/
structure Leg where
  length : ℝ
  speed : ℝ

namespace Leg

def duration (l : List Leg) := (l.map Leg.length).sum

def displacement : List Leg → ℝ → ℝ
  | [], _ => 0
  | z::zs,t => z.speed * min t z.length + displacement zs (max 0 (t - z.length))

def Valid (lo hi : ℝ) (l : List Leg) :=
  ∀ a ∈ l, 0 ≤ a.length ∧ a.speed ∈ Icc lo hi

end Leg

end Cycle

end PeriodicEuler
end
end
