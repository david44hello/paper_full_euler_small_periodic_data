-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSchedule
public import PeriodicEuler.StripLoad

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
open AssignedStrips StripMoves
set_option autoImplicit false

namespace StripLoad
variable {D : Run} {σ : AssignedStrips.Segment D → ℝ} {L : List (Item D)}

private theorem restrict_fiber (h : Joins D) (P : Index D) (X : Point)
    (g : AssignedStrips.Segment D → Point) (k : ℕ) (u : Multiset (AssignedStrips.Segment D))
    (boundary : ∀ f, (0 < (g f).level ∧ (g f).level < D.length) ↔ (g f).level ≠ k)
    (balance : ((segments D).filter fun f => (g f).level = k) + u = segments D) :
    ((restrict h P u).filter fun f => g f = X) = restrict h P (interiorFiber g X) := by
  have rest : u = (segments D).filter fun f => (g f).level ≠ k :=
    add_left_cancel (balance.trans (Multiset.filter_add_not _ _).symm)
  unfold restrict
  rw [Multiset.filter_comm]
  apply congrArg (Multiset.filter fun f => owner h f = P)
  rw [rest, Multiset.filter_comm, interiorFiber]
  split
  · exact Multiset.filter_eq_self.mpr fun f hf =>
      (boundary f).mp (by rwa [Multiset.of_mem_filter hf])
  · apply Multiset.filter_eq_nil.mpr
    intro f hf ne
    have inside := (boundary f).mpr ne
    rw [Multiset.of_mem_filter hf] at inside
    contradiction

/-- The schedule counts precisely the incident segments at an interior
point, with the exterior traces removed at both ends. -/
theorem delta_eq_fibers (h : Joins D) (d : Schedule σ L) (P : Index D) (X : Point) :
    delta h d P X =
      ((restrict h P (interiorFiber Segment.foot X)).map σ).sum -
      ((restrict h P (interiorFiber Segment.top X)).map σ).sum := by
  have out := restrict_fiber h P X Segment.foot D.length (outputs d.moves) (by
    intro f
    change (0 < f.i.val + 1 ∧ f.i.val + 1 < D.length) ↔ f.i.val + 1 ≠ D.length
    omega) d.starts
  have inp := restrict_fiber h P X Segment.top 0 (inputs d.moves) (by
    intro f
    change (0 < f.i.val ∧ f.i.val < D.length) ↔ f.i.val ≠ 0
    omega) ((add_comm _ _).trans d.ends)
  rw [delta, net, out, inp]

end StripLoad

namespace Cycle.Driver.End.Division
open StripLoad
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)
    (P : Index (q.charts w))

/-- Away from physical edits a passing wave keeps both its strength and
its owner, so every active point comes from the observed prefix. -/
theorem active_subset :
    active (q.joins w) (q.schedule s hb w) P ⊆
      Finset.univ.image (fun i : z.PrefixIndex s b => q.point w (z.edit i)) := by
  intro X hX
  by_contra miss
  apply (Finset.mem_filter.mp hX).2
  rw [delta_eq_fibers]
  by_cases inside : 0 < X.level ∧ X.level < (q.charts w).length
  · have away (e : Ticket) (hm : e ∈ z.data.log) (hp : e.physical) (ht : e.time ∈ Set.Ioo 0 b) :
        q.point w e ≠ X := by
      obtain ⟨i, rfl⟩ := index_of_edit s e hm hp ht.2
      exact fun eq => miss (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, eq⟩)
    simp only [interiorFiber, ite_eq_left inside]
    rcases q.bystander_of_interior w X inside.1 inside.2 away with
      ⟨ins, outs⟩ | ⟨f, g, ins, outs, same⟩
    · rw [ins, outs, sub_self]
    have top : f.top = X := SlabMoves.mem_incoming.mp (by rw [SlabMoves.incoming, ins]; simp)
    have foot : g.foot = X := SlabMoves.mem_outgoing.mp (by rw [SlabMoves.outgoing, outs]; simp)
    have own := owner_through (q.joins w) (top.trans foot.symm)
    rw [ins, outs]
    by_cases kept : owner (q.joins w) g = P <;>
      simp [restrict, Multiset.filter_singleton, own, kept, same]
  simp only [interiorFiber, ite_eq_right inside, sub_self]

/-- Match active points to their physical ticket numbers. The charge
identity is needed only at tickets active for this strip. -/
def stripMatch {r : Charge.Run} (S : Charge.Strip r) {n : ℕ}
    (count : n = ((z.physicalRun s).stage (s+b)).val)
    (value : ∀ i : z.PrefixIndex s b,
      q.point w (z.edit i) ∈ active (q.joins w) (q.schedule s hb w) P →
      |delta (q.joins w) (q.schedule s hb w) P (q.point w (z.edit i))| = S.q i) :
    Match (q.joins w) (q.schedule s hb w) P S n := by
  let place := fun i : z.PrefixIndex s b => q.point w (z.edit i)
  have inj : Function.Injective place := by
    intro i k eq
    rcases lt_trichotomy i k with lt | eq' | lt
    · exact ((q.ordered hb w lt).2 eq).elim
    · exact eq'
    exact ((q.ordered hb w lt).2 eq.symm).elim
  let event := Function.extend place Fin.val (fun _ => 0)
  have read (i : z.PrefixIndex s b) : event (place i) = i.val := inj.extend_apply _ _ i
  have cover := q.active_subset s hb w P
  refine ⟨event, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (cover hX)
    rw [read, count]
    exact i.isLt
  · intro X hX Y hY eq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (cover hX)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (cover hY)
    rw [read, read] at eq
    exact congrArg place (Fin.ext eq)
  intro X hX
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (cover hX)
  rw [read]
  exact value i hX

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
