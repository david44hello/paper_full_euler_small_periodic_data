-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SliceInterior

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open EntropySlice

def EntropySlice.siteCover (z : Site) : ℝ × ℝ := (z.1, (z.2:ℝ)+1)

theorem EntropySlice.siteCover_embedding : MeasurableEmbedding siteCover ∧
    range siteCover = Prod.snd ⁻¹' Ico (1:ℝ) 2 ∧
    ∀ (μ : Measure (ℝ × ℝ)) (d : ℝ × ℝ → ℝ), Integrable d μ →
      Integrable (d ∘ siteCover) (μ.comap siteCover) ∧
      (∫ z, d (siteCover z) ∂μ.comap siteCover) =
        ∫ z in Prod.snd ⁻¹' Ico (1:ℝ) 2, d z ∂μ := by
  have he : MeasurableEmbedding siteCover := by
    have : StandardBorelSpace Position := measurableSet_Ico.standardBorel
    apply Measurable.measurableEmbedding
    · unfold siteCover
      fun_prop
    intro z w h
    refine Prod.ext (congrArg (@Prod.fst ℝ ℝ) h) (Subtype.ext ?_)
    exact add_right_cancel (show (z.2 : ℝ) + 1 = (w.2 : ℝ) + 1 from
      congrArg (@Prod.snd ℝ ℝ) h)
  have hr : range siteCover = Prod.snd ⁻¹' Ico (1 : ℝ) 2 := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      have hz : (z.2 : ℝ) ∈ Ico (0 : ℝ) 1 := z.2.property
      change 1 ≤ (z.2 : ℝ) + 1 ∧ (z.2 : ℝ) + 1 < 2
      constructor <;> linarith [hz.1, hz.2]
    · intro hp
      change 1 ≤ p.2 ∧ p.2 < 2 at hp
      have hx : p.2 - 1 ∈ Ico (0 : ℝ) 1 := by
        constructor <;> linarith [hp.1, hp.2]
      refine ⟨(p.1, ⟨p.2 - 1, hx⟩), ?_⟩
      exact Prod.ext rfl (sub_add_cancel p.2 1)
  refine ⟨he, hr, ?_⟩
  intro μ d hd
  have hmap : (μ.comap siteCover).map siteCover =
      μ.restrict (Prod.snd ⁻¹' Ico (1 : ℝ) 2) := by
    rw [he.map_comap, hr]
  have hi : Integrable d ((μ.comap siteCover).map siteCover) := by
    rw [hmap]
    exact hd.restrict
  constructor
  · exact he.integrable_map_iff.mp hi
  · rw [← hmap, he.integral_map]

end PeriodicEuler
end
end
