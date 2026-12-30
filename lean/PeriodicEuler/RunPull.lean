-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Sampling
public import PeriodicEuler.WaveMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical

namespace Compression

private theorem run_retained_map (p : Scale) (J : Finset Arc)
    (f : Arc ↪ Arc) (U : Arc → Initial ℕ) :
    retained p (J.map f) U =
      (retained p J (fun j => U (f j))).map f := by
  simp only [retained, compressing, Finset.filter_map, Function.comp_def]

private theorem run_collected_map (p : Scale) (J : Finset Arc)
    (f : Arc ↪ Arc) (U : Arc → Initial ℕ) (i : ℕ) :
    collected p (J.map f) U i =
      collected p J (fun j => U (f j)) i := by
  simp only [collected, grouped, assigned, run_retained_map, Finset.filter_map,
    Finset.sum_map, Function.comp_def]

private theorem run_budget_map {J : Finset Arc} (f : Arc ↪ Arc)
    {d v : Arc → ℝ} {b R : ℝ}
    (h : Compression.Budget (J.map f) d v b R) :
    Compression.Budget J (fun j => d (f j)) (fun j => v (f j)) b R := by
  intro t ht htest
  have hsub : t.map f ⊆ J.map f := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨j, ht hj, rfl⟩
  have hb := @h (t.map f) hsub (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    exact @htest j hj)
  simpa only [Finset.sum_map] using hb

end Compression

theorem Compression.Run.reindex {J : Finset Arc} {a b : Arc → ℝ}
    {B K A σ R V L δ : ℝ} (e : Arc ≃ Arc) (ha : ∀ j, a j = b (e j))
    (r : Compression.Run ℕ (J.map e.toEmbedding) b B K A σ R V L δ) :
    Nonempty (Compression.Run ℕ J a B K A σ R V L δ) := by
  have hmem : ∀ j ∈ J, e j ∈ J.map e.toEmbedding := by
    intro j hj
    exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
  have hret := Compression.run_retained_map r.p J e.toEmbedding r.U
  have hsrc := r.srcY
  rw [hret] at hsrc
  refine ⟨{
    p := r.p
    I := r.I
    U := fun j => r.U (e j)
    X := r.X
    y := r.y
    threshold := r.threshold
    factorY := r.factorY
    factorX := r.factorX
    precision := r.precision
    move := by
      intro j hj
      rw [ha j]
      exact r.move (e j) (hmem j hj)
    dense := by
      intro j hj
      exact r.dense (e j) (hmem j hj)
    mid := by
      intro j hj
      apply r.mid (e j)
      rw [hret]
      exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
    geom := r.geom
    cover := by
      intro i hi
      have hc := r.cover i hi
      rw [Compression.run_collected_map] at hc
      exact hc
    total := by
      have ht := r.total
      rw [Finset.sum_map] at ht
      exact ht
    minus := r.minus
    plus := r.plus
    shocks := r.shocks
    count := r.count
    srcY := Compression.run_budget_map e.toEmbedding hsrc
    srcX := r.srcX
    rare₀ := Compression.run_budget_map e.toEmbedding r.rare₀
    rare := r.rare
    nonneg := r.nonneg
    restart := r.restart
  }⟩

end PeriodicEuler
end
end
