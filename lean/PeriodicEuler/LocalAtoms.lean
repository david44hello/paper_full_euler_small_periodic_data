-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageCap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
namespace RunInput.Row

def signedFronts (p : Row) (w : Bool) : List Crossings.Front :=
  (List.ofFn fun i => (⟨(p.front i).x, p.weight w i⟩ : Crossings.Front)).filter
    (fun f => decide (f.σ ≠ 0))

end RunInput.Row

private theorem sum_filter_zero_fronts (l : List Crossings.Front)
    (F : Crossings.Front → ℝ) (h : ∀ g, g.σ = 0 → F g = 0) :
    ((l.filter (fun g => decide (g.σ ≠ 0))).map F).sum = (l.map F).sum := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons, ih]
    · rename_i hg
      have hz : g.σ = 0 := by simpa using hg
      simp only [List.map_cons, List.sum_cons, h g hz, zero_add, ih]

private theorem local_atom_nonneg (x v : ℝ) (S : Set ℝ) :
    0 ≤ (if x ∈ S then |v| else 0) := by
  split
  · exact abs_nonneg _
  · exact le_rfl

private theorem local_dirac_variation (x v : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) :
    (VectorMeasure.dirac x v).variation S =
      ENNReal.ofReal (if x ∈ S then |v| else 0) := by
  rw [VectorMeasure.variation_dirac, smul_apply, Measure.dirac_apply' _ hS]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, ite_eq_left hx, ← Real.norm_eq_abs]
    have hcoe (r : NNReal) : ENNReal.ofReal (r : ℝ) = (r : ENNReal) := by
      simp
    exact (mul_one (‖v‖₊ : ENNReal)).trans (hcoe ‖v‖₊).symm
  · simp [hx]

private theorem local_atoms_variation {ι : Type} (I : Finset ι)
    (x v : ι → ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    (∑ i ∈ I, VectorMeasure.dirac (x i) (v i)).variation S ≤
      ENNReal.ofReal (∑ i ∈ I, if x i ∈ S then |v i| else 0) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ENNReal.ofReal_add (local_atom_nonneg (x i) (v i) S)
        (Finset.sum_nonneg fun j _ => local_atom_nonneg (x j) (v j) S)]
    have hadd (μ ν : VectorMeasure ℝ ℝ) :
        (μ + ν).variation ≤ μ.variation + ν.variation := by
      apply VectorMeasure.variation_add_le
    refine le_trans (hadd _ _ S) ?_
    rw [add_apply, local_dirac_variation (x i) (v i) S hS]
    exact add_le_add le_rfl ih

private theorem local_tv_eq (μ : SignedMeasure ℝ) (S : Set ℝ) :
    Limits.tv μ S = (μ.variation S).toReal := by
  rw [Limits.tv,SignedMeasure.totalVariation_eq_variation]
  rfl

private theorem local_tv_atoms {ι : Type} (I : Finset ι)
    (x v : ι → ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    Limits.tv (∑ i ∈ I, VectorMeasure.dirac (x i) (v i)) S ≤
      ∑ i ∈ I, if x i ∈ S then |v i| else 0 := by
  rw [local_tv_eq]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (local_atoms_variation I x v S hS)
  rw [ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun i _ => local_atom_nonneg (x i) (v i) S)] at h
  exact h

theorem RunInput.Row.local_atoms (p : RunInput.Row) (w : Bool) (z : ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) :
    Limits.tv (p.lift z w) S ≤ ((p.signedFronts w).map fun g =>
      if RunInput.liftAt z (g.x : Circle) ∈ S then |g.σ| else 0).sum := by
  unfold RunInput.Row.signedFronts
  rw [sum_filter_zero_fronts]
  · rw [List.map_ofFn, List.sum_ofFn]
    exact local_tv_atoms Finset.univ
      (fun i : Fin p.m => RunInput.liftAt z ((p.front i).x : Circle))
      (p.weight w) S hS
  · intro g hg
    simp [hg]

end PeriodicEuler
end
end
