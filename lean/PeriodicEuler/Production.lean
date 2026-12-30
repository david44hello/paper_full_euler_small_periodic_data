-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RestartTail
public import PeriodicEuler.EntropyProduction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler.Budget.Shocks

variable {ι : Type*} {F : Shocks ι} {U : Flow} {s t x c : ℝ}

def translate (F : Shocks ι) (x : ℝ) : Shocks ι where
  speed := shift F.speed x
  jump := shift F.jump x
  strength := shift F.strength x

private theorem translate_Icc (x s t : ℝ) :
    (fun y => x+y) ⁻¹' Icc (x+s) (x+t) = Icc s t := by
  ext y
  simp only [mem_preimage,mem_Icc,add_le_add_iff_left]

theorem OnInterval.translate (h : F.OnInterval c (x+s) (x+t)) :
    (F.translate x).OnInterval c s t := by
  have hp := (measurePreserving_add_left volume x).restrict_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding (Icc (x+s) (x+t))
  rw [translate_Icc] at hp
  refine ⟨h.positive,?_,?_,?_⟩
  · exact h.measurable.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  · exact (hp.integrable_comp_emb (Homeomorph.addLeft x).measurableEmbedding).mpr h.integrable
  · exact hp.quasiMeasurePreserving.ae h.pointwise

theorem ChainRule.translate (h : F.ChainRule U (x+s) (x+t)) :
    (F.translate x).ChainRule (shift U x) s t := by
  have hp := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding F.rate (Icc (x+s) (x+t))
  rw [translate_Icc] at hp
  exact h.trans hp.symm

end PeriodicEuler.Budget.Shocks
end
end
