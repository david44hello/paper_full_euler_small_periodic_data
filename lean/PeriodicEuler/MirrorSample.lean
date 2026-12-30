-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LongBudget

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace PeriodicEuler

set_option autoImplicit false

/-! Reflection of the sampling comparison and the two resolved launch rosters.
Only the spatial coordinate changes. Each signed strength keeps its family
and sign, while the two sides of a mesh node exchange places. -/

namespace Sampling

theorem totalVariation_map_neg (μ : SignedMeasure Circle) :
    SignedMeasure.totalVariation (μ.map Neg.neg) = μ.totalVariation.map Neg.neg := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    measurableEmbedding_neg.variation_map]

theorem map_neg_singleton (μ : SignedMeasure Circle) (q : Circle) :
    μ.map Neg.neg {q} = μ {-q} := by
  rw [VectorMeasure.map_apply _ measurable_neg (measurableSet_singleton q),
    ← neg_involutive.image_eq_preimage_symm, image_singleton]

/-- Negating the coordinate pushes forward each Jordan part separately. -/
theorem Part.mass_map_neg (k : Part) (μ : SignedMeasure Circle) :
    k.mass (μ.map Neg.neg) = (k.mass μ).map Neg.neg := by
  let j : JordanDecomposition Circle := {
    posPart := μ.toJordanDecomposition.posPart.map Neg.neg
    negPart := μ.toJordanDecomposition.negPart.map Neg.neg
    mutuallySingular := by
      obtain ⟨s, hs, hp, hn⟩ := μ.toJordanDecomposition.mutuallySingular
      refine ⟨Neg.neg ⁻¹' s, measurable_neg hs, ?_, ?_⟩
      · rwa [measurableEmbedding_neg.map_apply, neg_involutive.preimage]
      · rwa [measurableEmbedding_neg.map_apply, preimage_compl, neg_involutive.preimage] }
  have hj : SignedMeasure.toJordanDecomposition (μ.map Neg.neg) = j := by
    apply SignedMeasure.toJordanDecomposition_eq
    refine VectorMeasure.ext fun s hs => ?_
    rw [VectorMeasure.map_apply _ measurable_neg hs,
      μ.apply_eq_posPart_real_sub_negPart_real (measurable_neg hs),
      JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs]
    simp only [j, measureReal_def, measurableEmbedding_neg.map_apply]
  apply Subtype.ext
  cases k
  · exact totalVariation_map_neg μ
  · exact congrArg JordanDecomposition.posPart hj
  · exact congrArg JordanDecomposition.negPart hj

namespace Mesh

variable {p : Mesh Circle} {W : Measure Circle} {μ ν : SignedMeasure Circle} {C ε : ℝ}

def reflected (p : Mesh Circle) : Mesh Circle where
  nodes := p.nodes.image Neg.neg
  side m b := Neg.neg ⁻¹' p.side (-m) (!b)

theorem mem_reflected_nodes {q : Circle} : q ∈ p.reflected.nodes ↔ -q ∈ p.nodes := by
  simp [reflected, neg_eq_iff_eq_neg]

theorem reflected_cell (p : Mesh Circle) (m : Circle) :
    p.reflected.cell m = Neg.neg ⁻¹' p.cell (-m) := by
  ext x
  simp [cell, reflected, or_comm]

theorem Partition.reflected (h : p.Partition) : p.reflected.Partition where
  measurable m hm := by
    rw [reflected_cell]
    exact (h.measurable _ (mem_reflected_nodes.mp hm)).preimage measurable_neg
  disjoint := by
    intro m hm n hn hne
    change Disjoint (p.reflected.cell m) (p.reflected.cell n)
    rw [reflected_cell, reflected_cell]
    exact (h.disjoint (mem_reflected_nodes.mp hm) (mem_reflected_nodes.mp hn)
      (fun he => hne (neg_inj.mp he))).preimage _
  cover := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨m, hm, hx⟩ := h.exists_cell (-x)
    refine mem_iUnion₂.mpr ⟨-m, mem_reflected_nodes.mpr (by simpa using hm), ?_⟩
    rwa [reflected_cell, neg_neg, mem_preimage]

theorem Fine.reflected (h : p.Fine W ε) : p.reflected.Fine (W.map Neg.neg) ε where
  toPartition := h.toPartition.reflected
  split m hm := (h.split _ (mem_reflected_nodes.mp hm)).symm.preimage _
  connected m hm b := by
    have hc := (h.connected _ (mem_reflected_nodes.mp hm) (!b)).image Neg.neg
      continuous_neg.continuousOn
    rw [image_insert_eq, neg_neg, neg_involutive.image_eq_preimage_symm] at hc
    exact hc
  small m hm b := by
    change (W.map Neg.neg).real (Neg.neg ⁻¹' p.side (-m) (!b)) ≤ ε
    rw [measureReal_def, measurableEmbedding_neg.map_apply, neg_involutive.preimage]
    exact h.small _ (mem_reflected_nodes.mp hm) _

/-- The same signed cell errors hold on the reversed mesh. -/
theorem Sample.reflected (h : p.Sample μ ν W C ε) :
    p.reflected.Sample (μ.map Neg.neg) (ν.map Neg.neg) (W.map Neg.neg) C ε where
  fine := h.fine.reflected
  dominates := by
    rw [totalVariation_map_neg]
    exact Measure.map_mono h.dominates measurable_neg
  supported := by
    have hn : (↑p.reflected.nodes : Set Circle) = Neg.neg ⁻¹' (↑p.nodes : Set Circle) :=
      Set.ext fun _ => mem_reflected_nodes
    rw [totalVariation_map_neg, measurableEmbedding_neg.map_apply, hn, preimage_compl,
      neg_involutive.preimage]
    exact h.supported
  local_error m hm := by
    rw [map_neg_singleton, VectorMeasure.map_apply _ measurable_neg (h.fine.reflected.measurable m hm),
      measureReal_def, measurableEmbedding_neg.map_apply, reflected_cell, neg_involutive.preimage]
    exact h.local_error _ (mem_reflected_nodes.mp hm)

end Mesh
end Sampling

theorem WaveMass.size_map_neg (W : WaveMass) : WaveMass.size (W.map Neg.neg) = W.size := by
  rw [WaveMass.size, WaveMass.size, FiniteMeasure.toMeasure_map, measureReal_def,
    measurableEmbedding_neg.map_apply, preimage_univ, measureReal_def]

def ShortLink.Sounds.reflected (s : ShortLink.Sounds) : ShortLink.Sounds :=
  ⟨s.w.map Neg.neg, s.z.map Neg.neg⟩

namespace LongBudget

theorem wave_reflected (s : ShortLink.Sounds) (f : Bool) :
    wave s.reflected f = (wave s f).map Neg.neg := by
  cases f <;> rfl

namespace Sample

variable {ε : ℝ} (s : Sample ε)

/-- Transport the sample and reindex each family's resolved fans by negation. -/
def reflected : Sample ε where
  sampled := s.sampled.reflected
  exact := s.exact.reflected
  control := s.control.map Neg.neg
  coeff := s.coeff
  positive := s.positive
  mesh := s.mesh.reflected
  comparison f := by
    rw [wave_reflected, wave_reflected]
    exact (s.comparison f).reflected
  packets f := {
    fan q := (s.packets f).fan (-q)
    split q hq := by
      rw [wave_reflected, Sampling.map_neg_singleton]
      exact (s.packets f).split _ (Sampling.Mesh.mem_reflected_nodes.mp hq) }

theorem reflected_exact :
    s.reflected.exact = ⟨s.exact.w.map Neg.neg, s.exact.z.map Neg.neg⟩ := rfl

theorem reflected_sampled :
    s.reflected.sampled = ⟨s.sampled.w.map Neg.neg, s.sampled.z.map Neg.neg⟩ := rfl

theorem reflected_cost : s.reflected.cost = s.cost := by
  simp only [cost, reflected, ShortLink.Sounds.reflected, ShortLink.Sounds.restartCoeff,
    ShortLink.restartCoeff, ShortLink.Sounds.waves, Sampling.Part.mass_map_neg,
    WaveMass.size_map_neg]

end Sample
end LongBudget
end PeriodicEuler
end
end
