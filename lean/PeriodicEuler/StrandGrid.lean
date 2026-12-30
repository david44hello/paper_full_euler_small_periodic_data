-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSchedule
public import PeriodicEuler.SlabInitialNet

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Point Run)
open Cycle.SlabMoves
set_option autoImplicit false

namespace Strands
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ}

/-- Only physical edits are numbered. All other interior points
transmit a single wave of unchanged strength, or none. -/
structure Book (σ : AssignedStrips.Segment D → ℝ) (n : ℕ) where
  event : Fin n → Point
  length : 0 < D.length
  inside : ∀ i, 0 < (event i).level ∧ (event i).level < D.length
  sorted : ∀ i j, i < j → (event j).level ≤ (event i).level ∧ event i ≠ event j
  away : ∀ X : Point, 0 < X.level → X.level < D.length → (∀ i, event i ≠ X) →
    (incoming D X = 0 ∧ outgoing D X = 0) ∨
      ∃ f g, incoming D X = {f} ∧ outgoing D X = {g} ∧ σ f = σ g

namespace Book
variable (a : Book σ n) {f g : AssignedStrips.Segment D}

def hit (X : Point) := ∃ i, a.event i = X

theorem event_inj : Function.Injective a.event := by
  intro i j h
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((a.sorted i j lt).2 h).elim
  · exact eq
  exact ((a.sorted j i gt).2 h.symm).elim

theorem paired (join : f.top = g.foot) (free : ¬ a.hit f.top) :
    incoming D f.top = {f} ∧ outgoing D f.top = {g} ∧ σ f = σ g := by
  have hf : f ∈ incoming D f.top := mem_incoming.mpr rfl
  have hg : g ∈ outgoing D f.top := mem_outgoing.mpr join.symm
  have pos : 0 < f.top.level := by rw [join]; exact Nat.succ_pos _
  rcases a.away f.top pos f.i.isLt (not_exists.mp free) with ⟨e,_⟩ | ⟨x,y,hx,hy,eq⟩
  · rw [e] at hf
    exact (Multiset.notMem_zero f hf).elim
  rw [hx, Multiset.mem_singleton] at hf
  rw [hy, Multiset.mem_singleton] at hg
  subst x y
  exact ⟨hx,hy,eq⟩

end Book
end Strands

namespace Cycle.Driver.End.Division
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

def strandBook (hb : z.OrdinaryTime b) : Strands.Book (q.strength w)
    ((z.physicalRun s).stage (s+b)).val where
  event i := q.point w (z.edit (s := s) (b := b) i)
  length := by rw [q.length_charts]; exact (q.initialIndex hb.1.1).isLt
  inside i := q.edit_level w _ (z.edit_mem (s := s) (b := b) i)
    (z.encounter_time s hb i.isLt).1
  sorted _ _ lt := q.ordered hb w lt
  away X pos lt free := by
    apply q.bystander_of_interior w X pos lt
    intro e he hp time
    obtain ⟨i,rfl⟩ := index_of_edit s e he hp time.2
    exact free i

end Cycle.Driver.End.Division

end PeriodicEuler
end
end
