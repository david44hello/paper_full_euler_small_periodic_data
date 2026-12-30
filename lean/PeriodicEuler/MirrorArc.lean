-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Sampling
public import PeriodicEuler.WaveMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private theorem reflection_carrier (s : Set ℝ) :
    (fun x : ℝ => (x : Circle)) '' ((fun x : ℝ => -x) ⁻¹' s) =
      (fun z : Circle => -z) ⁻¹' ((fun x : ℝ => (x : Circle)) '' s) := by
  ext z
  change (∃ x : ℝ, -x ∈ s ∧ (x : Circle) = z) ↔
    ∃ x : ℝ, x ∈ s ∧ (x : Circle) = -z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, hx, rfl⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨-x, ?_, ?_⟩
    · rwa [neg_neg]
    · change -(x : Circle) = z
      rw [he, neg_neg]

private def reflectedArc (j : Arc) : Arc where
  lift := (fun x : ℝ => -x) ⁻¹' j.lift
  connected := by
    constructor
    intro x hx y hy z hz
    change -x ∈ j.lift at hx
    change -y ∈ j.lift at hy
    change -z ∈ j.lift
    exact j.connected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  short := by
    intro x hx y hy
    linarith only [j.short (-y) hy (-x) hx]
  measurable := by
    rw [reflection_carrier]
    exact j.measurable.preimage
      (show Measurable (fun z : Circle => -z) from continuous_neg.measurable)

private theorem arc_eq_of_lift_eq {i j : Arc} (h : i.lift = j.lift) : i = j := by
  rcases i with ⟨s, hs, hshort, hm⟩
  rcases j with ⟨t, ht, hshort', hm'⟩
  change s = t at h
  subst t
  rfl

private theorem reflectedArc_involutive : Function.Involutive reflectedArc := by
  intro j
  apply arc_eq_of_lift_eq
  ext x
  change - -x ∈ j.lift ↔ x ∈ j.lift
  rw [neg_neg]

open scoped Pointwise in
open MeasureTheory.Measure in
private theorem reflection_volume (s : Set ℝ) :
    volume ((fun x : ℝ => -x) ⁻¹' s) = volume s := by
  change volume (-s) = volume s
  rw [measure_neg]

theorem Arc.reflection :
    ∃ e : Arc ≃ Arc, (∀ j : Arc, (e j).carrier = (fun z : Circle => -z) ⁻¹' j.carrier) ∧
      (∀ j : Arc, (e j).length = j.length) ∧
      (∀ j : Arc, (e j).lift = (fun x : ℝ => -x) ⁻¹' j.lift) := by
  let e : Arc ≃ Arc :=
    { toFun := reflectedArc
      invFun := reflectedArc
      left_inv := reflectedArc_involutive
      right_inv := reflectedArc_involutive }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro j
    exact reflection_carrier j.lift
  · intro j
    exact congrArg ENNReal.toReal (reflection_volume j.lift)
  · intro j
    rfl

end PeriodicEuler
end
end
