-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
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

open AssignedStrips (initialFronts initialEntry)
open ColumnInitial (chart)

private theorem pool_sum_abs {α : Type*} (S : Finset α) (v : α → Multiset ℝ) :
    ((∑ f ∈ S, v f).map (fun r : ℝ => |r|)).sum =
      ∑ f ∈ S, ((v f).map (fun r : ℝ => |r|)).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add,
      Multiset.sum_add, ih]

/-- Launch fronts can be allocated jointly in any disjoint subfamily,
even when the launch intervals collapse to a common fan node. -/
theorem Cycle.Driver.End.Division.pool_share {ι : Type} (J : Finset ι)
    (I : ι → Decay.Piece) (take : ι → Finset (AssignedStrips.Segment (q.charts w)))
    (sub : ∀ i, take i ⊆ initialFronts (q.charts w))
    (apart : (J : Set ι).PairwiseDisjoint take)
    (short : ∀ i ∈ J, FiniteStrips.Short (I i))
    (loc : ∀ i ∈ J, ∀ f ∈ take i, ∃ y ∈ Icc (I i).1 (I i).2, (y : Circle) = ColumnInitial.chart w f.foot.x) :
    ∃ a : LongBudget.Initial ((LongBudget.Sample.ofPlan p (p.meshFans j)).packets w) J I,
      ∀ i, a.strength i = ∑ f ∈ take i, |q.strength w f| := by
  let a : LongBudget.Initial ((LongBudget.Sample.ofPlan p (p.meshFans j)).packets w) J I :=
    { take := fun i x => ∑ f ∈ take i, initialEntry w (q.strength w) x f
      allocated := by
        intro x hx
        have subset : J.biUnion take ⊆ initialFronts (q.charts w) :=
          Finset.biUnion_subset.mpr fun i _ => sub i
        have subfan := Finset.sum_le_sum_of_subset_of_nonneg
          (f := initialEntry w (q.strength w) x)
          subset (fun _ _ _ => Multiset.zero_le _)
        obtain ⟨rest, eq⟩ := Multiset.le_iff_exists_add.mp
          (subfan.trans (q.terminalFan_le w x hx))
        rw [← Finset.sum_biUnion apart]
        exact ⟨rest, eq.symm⟩
      location := by
        intro i hi x _ hn
        rw [LongBudget.right_eq (short i hi)]
        by_contra miss
        apply hn
        refine Finset.sum_eq_zero fun f hf => ite_eq_right ?_
        intro eq
        obtain ⟨y, hy, site⟩ := loc i hi f hf
        exact miss ⟨y, hy, site.trans eq⟩ }
  refine ⟨a, ?_⟩
  intro i
  have total :
      ((∑ x ∈ (p.grid j).mesh.nodes,
        ∑ f ∈ take i, initialEntry w (q.strength w) x f).map
          (fun r : ℝ => |r|)).sum =
        ∑ f ∈ take i, |q.strength w f| := by
    rw [Finset.sum_comm, pool_sum_abs]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hx := q.terminalNode w f (sub i hf)
    rw [Finset.sum_eq_single_of_mem _ hx]
    · simp [initialEntry]
    · intro x _ hne
      simp [initialEntry, hne.symm]
  rw [pool_sum_abs] at total
  exact total

end PeriodicEuler
end
end
