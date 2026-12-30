-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleReadRow
public import PeriodicEuler.CycleEndpointTime
public import PeriodicEuler.CycleJoin

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open FreeFlight PrefixLink.CrossingGeometry Crossings Localize

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}

def rosterAt (r : RunInput.Row) : Family → List Front
  | .fast => r.signedFronts true
  | .slow => r.signedFronts false
  | .contact => ContactRoster.contacts r

def sliceAt (z : d.End) {L : LineSolver G base} (models : LineFans L) (R s t : ℝ) :=
  z.timelineRow s models R (fun a => z.specialRows models R (a-s)) (s+t)

/-- A readout strictly between physical events. Even an instant with
multiple mixed edits has a prescribed physical roster. -/
def Observed (z : d.End) (k : Family) (t : ℝ) (l : List Front) : Prop :=
  t < 1 → (∀ e ∈ Ticket.steps z.data, e.time ≠ t) →
    ∀ {L : LineSolver G base} (models : LineFans L) (R s : ℝ),
    Same (rosterAt (z.sliceAt models R s t) k) l

/-- A list of trajectories on a single physical stage. The observation
condition is inclusive at the end so that the lists can be concatenated
at mixed crossings, including the final one of a group. -/
def Passes (z : d.End) (k : Family) (t u : ℝ) (L M : List Front) : Prop :=
  t ≤ u ∧ ∃ tr : List Track,
    PrefixLink.CrossingGeometry.Cyclic L (tr.map (snapshot 0)) ∧
    PrefixLink.CrossingGeometry.Cyclic (tr.map (snapshot (u-t))) M ∧
    (∀ f ∈ tr, z.Piecewise k t (u-t) f) ∧
    ∀ a ∈ Ioc t u, z.Observed k a (tr.map (snapshot (a-t)))

namespace Passes
variable {z : d.End} {k : Family} {t u : ℝ} {L M : List Front}

theorem of_cyclic (h : PrefixLink.CrossingGeometry.Cyclic L M) : z.Passes k t t L M := by
  obtain ⟨tr,first,last,legs⟩ := (Connects.of_cyclic (z := z) (k := k) (t := t) h).tracks
  exact ⟨le_rfl,tr,first,last,legs,by simp⟩

theorem refl : z.Passes k t t L L := of_cyclic ⟨0,by simp⟩

theorem of_orders {s : Pending} {x y v : Speed} {l r : List ℕ} {f : Data} {F : Scene ℕ}
    (a : Order F v s x l) (b : Order F v s y r) (hs : F.Pending s) :
    z.Passes k t t (display F f l k) (display F f r k) :=
  of_cyclic (display_rotate (a.rotation b hs) k)

end Passes
end Cycle.Driver.End

end PeriodicEuler
end
end
