-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RunInput

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private theorem mem_clamped_Ioc (z x y t : ℝ) :
    t ∈ Ioc (Localize.clampAt z (z+1) x) (Localize.clampAt z (z+1) y) ↔
      t ∈ Ioc z (z+1) ∧ t ∈ Ioc x y := by
  simp only [mem_Ioc, Localize.clampAt, max_lt_iff, min_lt_iff, le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hz, hx⟩, hy⟩
    obtain ⟨hty, ht⟩ := hy.resolve_left (not_le.mpr hz)
    exact ⟨⟨hz, ht⟩, hx.resolve_right (not_lt.mpr ht), hty⟩
  · rintro ⟨⟨hz, ht⟩, hx, hy⟩
    exact ⟨⟨hz, Or.inl hx⟩, Or.inr ⟨hy, ht⟩⟩

theorem RunInput.preimage_liftAt_Ioc (z x y : ℝ) :
    RunInput.liftAt z ⁻¹' Ioc x y =
      (fun t : ℝ => (t : Circle)) ''
        Ioc (Localize.clampAt z (z+1) x) (Localize.clampAt z (z+1) y) := by
  ext q
  change RunInput.liftAt z q ∈ Ioc x y ↔ _
  constructor
  · intro hq
    refine ⟨RunInput.liftAt z q, (mem_clamped_Ioc z x y _).2 ⟨?_, hq⟩, ?_⟩
    · exact (AddCircle.equivIoc (1 : ℝ) z q).property
    · exact (AddCircle.equivIoc (1 : ℝ) z).symm_apply_apply q
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htz, hxy⟩ := (mem_clamped_Ioc z x y t).1 ht
    have he := congrArg Subtype.val
      ((AddCircle.equivIoc (1 : ℝ) z).apply_symm_apply ⟨t, htz⟩)
    change RunInput.liftAt z (t : Circle) = t at he
    change RunInput.liftAt z (t : Circle) ∈ Ioc x y
    rw [he]
    exact hxy

theorem RunInput.map_liftAt_Ioc (μ : SignedMeasure Circle) (z x y : ℝ) :
    (μ.map (RunInput.liftAt z)) (Ioc x y) =
      μ ((fun t : ℝ => (t : Circle)) ''
        Ioc (Localize.clampAt z (z+1) x) (Localize.clampAt z (z+1) y)) := by
  rw [← RunInput.preimage_liftAt_Ioc]
  exact VectorMeasure.map_apply _ (measurable_subtypeVal.comp
    (AddCircle.measurableEquivIoc (1 : ℝ) z).measurable) measurableSet_Ioc

theorem RunInput.Exact.lift_sum {F : RiemannSolver} {u : Profile} {a k B C : ℝ}
    (h : RunInput.Exact F u a k B C) (z x y : ℝ) (hxy : x ≤ y) :
    (h.lift z true) (Ioc x y) + (h.lift z false) (Ioc x y) =
      velocity (u (Localize.clampAt z (z+1) y)) -
      velocity (u (Localize.clampAt z (z+1) x)) := by
  change (h.profile.acoustic.μw.map (RunInput.liftAt z)) (Ioc x y) +
      (h.profile.acoustic.μz.map (RunInput.liftAt z)) (Ioc x y) = _
  rw [map_liftAt_Ioc, map_liftAt_Ioc]
  have hle := Localize.clamp_mono z (z+1) hxy
  have hx : z ≤ Localize.clampAt z (z+1) x := by
    unfold Localize.clampAt
    exact le_max_left _ _
  have hy : Localize.clampAt z (z+1) y ≤ z+1 := by
    unfold Localize.clampAt
    exact max_le (by linarith) (min_le_right _ _)
  have hlen : Localize.clampAt z (z+1) y - Localize.clampAt z (z+1) x ≤ 1 := by
    linarith
  exact h.profile.acoustic.sum_arc hle hlen

end PeriodicEuler
end
end
