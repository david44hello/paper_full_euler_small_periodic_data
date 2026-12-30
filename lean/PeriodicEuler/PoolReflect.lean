-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open FiniteStrips (Short Apart)
open LongBudget

private theorem pool_sum_neg {S T : Finset Circle} {F H : Circle → ℝ}
    (nodes : ∀ q, q ∈ S ↔ -q ∈ T)
    (terms : ∀ q ∈ S, F q = H (-q)) :
    (∑ q ∈ S, F q) = ∑ q ∈ T, H q := by
  refine Finset.sum_bij (fun q _ => -q) ?_ ?_ ?_ ?_
  · intro q hq
    exact (nodes q).mp hq
  · intro a _ b _ eq
    simpa only [neg_neg] using congrArg (fun q : Circle => -q) eq
  · intro q hq
    refine ⟨-q, (nodes (-q)).mpr ?_, neg_neg q⟩
    simpa only [neg_neg] using hq
  · exact terms

private theorem pool_reflected_take {ε : ℝ} (s : Sample ε) (f : Bool)
    {α : Type} {J : Finset α} {p : α → Decay.Piece}
    (g : Initial (s.packets f) J p) (short : ∀ j ∈ J, Short (p j)) :
    ∃ h : Initial (s.reflected.packets f) J (fun j => (-(p j).2, -(p j).1)),
      ∀ j q, h.take j q = g.take j (-q) := by
  refine ⟨⟨fun j q => g.take j (-q), ?_, ?_⟩, fun _ _ => rfl⟩
  · intro q hq
    have ha := g.allocated (-q) (by
      apply Sampling.Mesh.mem_reflected_nodes.mp
      exact hq)
    exact ha
  · intro j hj q hq hn
    obtain ⟨x, hx, he⟩ := g.location j hj (-q) (by
      apply Sampling.Mesh.mem_reflected_nodes.mp
      exact hq) hn
    have hs := short j hj
    have hr : Short (-(p j).2, -(p j).1) := by
      refine ⟨neg_le_neg hs.1, ?_⟩
      change -(p j).1 ≤ -(p j).2 + 1
      linarith only [hs.2]
    rw [right_eq hs] at hx
    refine ⟨-x, ?_, ?_⟩
    · rw [right_eq hr]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    · change -(x : Circle) = q
      rw [he, neg_neg]

/-- Reflect the whole initial allocation, preserving strengths of
individual fan pieces and keeping both boundary nodes. -/
theorem LongBudget.Initial.reflect_all {ε : ℝ} (s : Sample ε) (f : Bool)
    {α : Type} {J : Finset α} {p : α → Decay.Piece}
    (g : Initial (s.packets f) J p) (short : ∀ j ∈ J, Short (p j)) :
    ∃ h : Initial (s.reflected.packets f) J (fun j => (-(p j).2, -(p j).1)),
      ∀ j, h.strength j = g.strength j := by
  obtain ⟨h, ht⟩ := pool_reflected_take s f g short
  refine ⟨h, fun j => ?_⟩
  unfold LongBudget.Initial.strength
  refine pool_sum_neg ?_ ?_
  · intro q
    apply Sampling.Mesh.mem_reflected_nodes
  · intro q hq
    simp only [ht]

end PeriodicEuler
end
end
