-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StartSection

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace PeriodicEuler
namespace ArcTransfer

set_option autoImplicit false

open RunInput (Row)
open Decay (Piece)
open FiniteStrips (Short)
open Sound.SliceLink (arc)

/-- Signed strengths add even at coincident sites. -/
theorem atoms_apply (r : Row) (v : Fin r.m → ℝ) {s : Set Circle} (hs : MeasurableSet s) :
    atoms r v s = ∑ i, if ((r.front i).x : Circle) ∈ s then v i else 0 := by
  rw [atoms, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact VectorMeasure.dirac_apply_of_mem hs ‹_›
  · exact VectorMeasure.dirac_apply_of_notMem ‹_›

/-- For distinct positions on the circle, the variation on a measurable
set is the sum of the absolute strengths at the sites it contains. -/
theorem atoms_totalVariation (r : Row) (v : Fin r.m → ℝ)
    (hinj : Function.Injective fun i => ((r.front i).x : Circle))
    {s : Set Circle} (hs : MeasurableSet s) :
    (atoms r v).totalVariation.real s =
      ∑ i, if ((r.front i).x : Circle) ∈ s then |v i| else 0 := by
  let x (i : Fin r.m) := ((r.front i).x : Circle)
  let t := Finset.univ.filter (fun i => x i ∈ s)
  let a := ⋃ i ∈ t, ({x i} : Set Circle)
  have ha : MeasurableSet a := MeasurableSet.biUnion t.countable_toSet fun i _ => .singleton _
  have sub : a ⊆ s := iUnion₂_subset fun i hi =>
    singleton_subset_iff.mpr (Finset.mem_filter.mp hi).2
  have off : (atoms r v).totalVariation (s \ a) = 0 := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_eq_zero (hs.diff ha)]
    intro u hu hmeas
    rw [atoms_apply r v hmeas]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => ?_
    have h := hu hi
    exact h.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1⟩, rfl⟩)
  have dis : (t : Set (Fin r.m)).PairwiseDisjoint (fun i => ({x i} : Set Circle)) :=
    fun _ _ _ _ h => disjoint_singleton.mpr (hinj.ne h)
  calc
    _ = (atoms r v).totalVariation.real a := by
      apply sub_eq_zero.mp
      rw [← measureReal_sdiff sub ha, measureReal_def, off, ENNReal.toReal_zero]
    _ = ∑ i ∈ t, (atoms r v).totalVariation.real {x i} :=
      measureReal_biUnion_finset dis (fun _ _ => .singleton _)
    _ = ∑ i ∈ t, |v i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ShockMesh.atom_mass, atoms_apply r v (measurableSet_singleton _)]
      simp [x, hinj.eq_iff]
    _ = _ := Finset.sum_filter _ _

private theorem sum_signedFronts (r : Row) (b : Bool) (F : Crossings.Front → ℝ)
    (hz : ∀ f, f.σ = 0 → F f = 0) :
    ((r.signedFronts b).map F).sum =
      ∑ i, F ⟨(r.front i).x, r.weight b i⟩ := by
  have he (f : Crossings.Front) : (if f.σ ≠ 0 then F f else 0) = F f := by
    by_cases h : f.σ = 0
    · simp [h, hz f h]
    · exact ite_eq_left h
  let l := List.ofFn fun i => (⟨(r.front i).x, r.weight b i⟩ : Crossings.Front)
  have h := List.sum_map_ite (fun f : Crossings.Front => f.σ ≠ 0) F (fun _ => 0) l
  simpa only [he, List.sum_map_zero, add_zero, l, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, RunInput.Row.signedFronts] using h.symm

private theorem sound_row (r : Row) (b : Bool) :
    sound (rowMeasures r) b = atoms r (r.weight b) := by
  cases b <;> rfl

variable (r : Row) (w : Bool) {I : Piece}

private theorem measurable_arc (hI : Short I) : MeasurableSet (arc w I) := by
  rw [← StripSampling.carrier_pieceArc w hI]
  exact (StripSampling.pieceArc w hI).measurable

/-- The signed net reads the principal family on the physical half-open arc. -/
theorem rowWaves_net (hI : Short I) :
    (rowWaves r w I).net = ((r.signedFronts w).map fun f =>
      if (f.x : Circle) ∈ arc w I then f.σ else 0).sum := by
  change sound (rowMeasures r) w (arc w I) = _
  rw [sound_row, sum_signedFronts]
  · exact atoms_apply r _ (measurable_arc w hI)
  · intro f hf
    simp [hf]

variable (hinj : Function.Injective fun i => ((r.front i).x : Circle))
include hinj

private theorem sound_mass (b : Bool) (hI : Short I) :
    (sound (rowMeasures r) b).totalVariation.real (arc w I) =
      ((r.signedFronts b).map fun f => if (f.x : Circle) ∈ arc w I then |f.σ| else 0).sum := by
  rw [sound_row, sum_signedFronts]
  · exact atoms_totalVariation r _ hinj (measurable_arc w hI)
  · intro f hf
    simp [hf]

theorem rowWaves_mass_w (hI : Short I) :
    (rowWaves r w I).mass .w = ((r.signedFronts w).map fun f =>
      if (f.x : Circle) ∈ arc w I then |f.σ| else 0).sum :=
  sound_mass r w hinj w hI

/-- Changing the family leaves the physical arc fixed. -/
theorem rowWaves_mass_z (hI : Short I) :
    (rowWaves r w I).mass .z = ((r.signedFronts (!w)).map fun f =>
      if (f.x : Circle) ∈ arc w I then |f.σ| else 0).sum :=
  sound_mass r w hinj (!w) hI

theorem rowWaves_mass_contact (hI : Short I) :
    (rowWaves r w I).mass .contact =
      ∑ i, if ((r.front i).x : Circle) ∈ arc w I then |contactWeight (r.front i)| else 0 :=
  atoms_totalVariation r (fun i => contactWeight (r.front i)) hinj (measurable_arc w hI)

end ArcTransfer
end PeriodicEuler
end
end
