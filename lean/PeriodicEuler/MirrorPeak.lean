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

private theorem mirrorFamily {μ ν : WaveMass} (B : ℝ) (e : Arc ≃ Arc)
    (length : ∀ j, (e j).length = j.length)
    (size : ∀ j, WaveMass.amount μ j = WaveMass.amount ν (e j))
    (apart : ∀ i j : Arc, Disjoint i.carrier j.carrier ↔ Disjoint (e i).carrier (e j).carrier)
    (s : Finset Arc) :
    ∃ t : Finset Arc,
      ((t : Set Arc).PairwiseDisjoint Arc.carrier ↔
        (s : Set Arc).PairwiseDisjoint Arc.carrier) ∧
      ((∀ j ∈ t, B * j.length ≤ WaveMass.amount ν j) ↔
        (∀ j ∈ s, B * j.length ≤ WaveMass.amount μ j)) ∧
      (∑ j ∈ t, WaveMass.amount ν j ^ 3) =
        ∑ j ∈ s, WaveMass.amount μ j ^ 3 := by
  refine ⟨s.map e.toEmbedding, ?_, ?_, ?_⟩
  · constructor
    · intro h i hi j hj hij
      have hi' : e i ∈ s.map e.toEmbedding :=
        Finset.mem_map.mpr ⟨i, hi, rfl⟩
      have hj' : e j ∈ s.map e.toEmbedding :=
        Finset.mem_map.mpr ⟨j, hj, rfl⟩
      exact (apart i j).mpr (h hi' hj' (fun he => hij (e.injective he)))
    · intro h i hi j hj hij
      change i ∈ s.map e.toEmbedding at hi
      change j ∈ s.map e.toEmbedding at hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
      exact (apart a b).mp (h ha hb (fun hab => hij (congrArg e hab)))
  · constructor
    · intro h j hj
      have hj' : e j ∈ s.map e.toEmbedding :=
        Finset.mem_map.mpr ⟨j, hj, rfl⟩
      rw [size j, ← length j]
      exact h (e j) hj'
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      change B * (e i).length ≤ WaveMass.amount ν (e i)
      rw [length i, ← size i]
      exact h i hi
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x : ℝ => x ^ 3) (size j).symm

theorem concentration_equiv {μ ν : WaveMass} (B : ℝ) (e : Arc ≃ Arc)
    (length : ∀ j, (e j).length = j.length)
    (size : ∀ j, WaveMass.amount μ j = WaveMass.amount ν (e j))
    (apart : ∀ i j : Arc, Disjoint i.carrier j.carrier ↔ Disjoint (e i).carrier (e j).carrier) :
    concentration μ B = concentration ν B := by
  have forward := mirrorFamily (μ := μ) (ν := ν) B e length size apart
  have backward := mirrorFamily (μ := ν) (ν := μ) B e.symm
    (fun j => by
      simpa only [e.apply_symm_apply] using (length (e.symm j)).symm)
    (fun j => by
      simpa only [e.apply_symm_apply] using (size (e.symm j)).symm)
    (fun i j => by
      simpa only [e.apply_symm_apply] using (apart (e.symm i) (e.symm j)).symm)
  unfold concentration cubeConcentration
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro x ⟨s, hs⟩
    obtain ⟨t, hd, hb, hsum⟩ := forward s
    refine ⟨t, ?_⟩
    simpa only [Set.mem_ofPred_eq, hd, hb, hsum] using hs
  · rintro x ⟨s, hs⟩
    obtain ⟨t, hd, hb, hsum⟩ := backward s
    refine ⟨t, ?_⟩
    simpa only [Set.mem_ofPred_eq, hd, hb, hsum] using hs

end PeriodicEuler
end
end
