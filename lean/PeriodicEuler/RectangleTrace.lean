-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Rectangle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace RectBV.Data
set_option autoImplicit false

/-- Every open one-sided neighborhood of an interior point contains a point
where the section representative agrees with the given profile. -/
private theorem frequently_eq_on_side {v u : Profile} {x : ℝ}
    (heq : v =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] u) (hx : x ∈ Ioo (0 : ℝ) 2)
    {S : Set ℝ} (ho : IsOpen S) [hne : NeBot (𝓝[S] x)] :
    ∃ᶠ y in 𝓝[S] x, v y = u y := by
  have dense := Measure.dense_of_ae (ae_imp_of_ae_restrict heq)
  have basis := nhdsWithin_basis_open x S
  apply basis.frequently_iff.mpr
  rintro U ⟨hU, hOpen⟩
  have hit : ((U ∩ Ioo (0 : ℝ) 2) ∩ S).Nonempty :=
    basis.neBot_iff.mp hne ⟨⟨hU, hx⟩, hOpen.inter isOpen_Ioo⟩
  obtain ⟨y, hy, ⟨hyU, hyI⟩, hyS⟩ :=
    dense.exists_mem_open ((hOpen.inter isOpen_Ioo).inter ho) hit
  exact ⟨y, ⟨hyU, hyS⟩, hy hyI⟩

/-- The jump set and its oriented traces agree with those of the
right-continuous periodic BV profile at every interior point of a section. -/
theorem Section.traces {D : Data} {u : Profile} {t : ℝ} (s : D.Section u t)
    (bv : PeriodBV u) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 2) :
    ((t,x) ∈ D.J ↔ ¬ ContinuousAt u x) ∧
      ((t,x) ∈ D.J → 0 < D.nx (t,x) ∧ D.plus (t,x) = u x ∧
        D.minus (t,x) = Function.leftLim u x) := by
  obtain ⟨v, heq, hv⟩ := s
  obtain ⟨jump, traces⟩ := hv x hx
  have hr := ((bv.2.1 x).mono Ioi_subset_Ici_self).tendsto
  have hl := Acoustic.tendsto_left bv x
  have right {a : State} (h : Tendsto v (𝓝[>] x) (𝓝 a)) : a = u x :=
    tendsto_nhds_unique_of_frequently_eq h hr (frequently_eq_on_side heq hx isOpen_Ioi)
  have left {a : State} (h : Tendsto v (𝓝[<] x) (𝓝 a)) : a = Function.leftLim u x :=
    tendsto_nhds_unique_of_frequently_eq h hl (frequently_eq_on_side heq hx isOpen_Iio)
  by_cases hj : (t,x) ∈ D.J
  · obtain ⟨hn, ne, hp, hm⟩ := traces hj
    refine ⟨⟨fun _ hc => ne ?_, fun _ => hj⟩, fun _ => ⟨hn, right hp, left hm⟩⟩
    rw [right hp, left hm, hc.continuousWithinAt.leftLim_eq]
  · have hc : ContinuousAt v x := by_contra fun h => hj (jump.mpr h)
    have same : Function.leftLim u x = u x :=
      (left hc.continuousWithinAt.tendsto).symm.trans (right hc.continuousWithinAt.tendsto)
    rw [same] at hl
    have hu := continuousAt_iff_continuous_left'_right'.mpr ⟨hl, hr⟩
    exact ⟨iff_of_false hj (not_not.mpr hu), fun h => (hj h).elim⟩

end RectBV.Data
end PeriodicEuler
end
end
