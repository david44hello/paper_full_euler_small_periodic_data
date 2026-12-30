-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BothFamilies
public import PeriodicEuler.ZeroSound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace PeriodicEuler
open Sampling (Part)

variable {G : Gas} {base : State} {L : Localize.LineSolver G base} {F : RiemannSolver}
  {U : Flow} {Ω : Set State} {p : Parameters} {x k T : ℝ}

/-- With zero sound no pair of compression and rarefaction diagrams
is needed. The short histories remain the input for the independent
contact comparison on a controlled window. -/
def WindowInput.silent (models : LineModels L) (w : Working G base F Ω p.c)
    (g : Graphs G U Ω x T)
    (short : ∀ s ∈ Icc (0:ℝ) T, soundMass (F.W U) (x+s) ≤ 0 → F.K U (x+s) ≤ k →
      Nonempty (ShortDiagrams L models F (shift U x) s p)) :
    WindowInput L models F U Ω p x 0 k T w g where
  V := 0
  strips pos := (lt_irrefl _ pos).elim
  short := short

/-- At zero total sound both concentrations vanish with any test
threshold, with no division by either cap. -/
theorem Waves.silent {w : Waves} (h : w.total ≤ 0) (B : ℝ) : w.clusters B = 0 :=
  le_antisymm ((w.bound B).2.trans (by
    have hn : 0 ≤ w.total := add_nonneg measureReal_nonneg measureReal_nonneg
    rw [le_antisymm h hn]; norm_num)) (w.bound B).1

/-- A family all of whose members have strictly positive mass must
be empty if the total positive mass vanishes. No positive sound
parameter or strip model is required, even for the empty test. -/
theorem BackJoin.silent (W : ℝ → Waves) (B a k T t : ℝ)
    (c : CompressionLink.Constants) (μ : SignedMeasure Circle) (g : Set ℝ)
    (no_mass : WaveMass.size (Part.positive.mass μ) = 0) :
    BackJoin.Families W B a k T t c μ g := by
  intro J ne _ tests
  obtain ⟨j,hj⟩ := ne
  have le : WaveMass.amount (Part.positive.mass μ) j ≤ WaveMass.size (Part.positive.mass μ) :=
    measureReal_mono (subset_univ _)
  exact ((tests j hj).2.not_ge (le.trans_eq no_mass)).elim

end PeriodicEuler
end
end
