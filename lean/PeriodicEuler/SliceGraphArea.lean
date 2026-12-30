-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SliceListing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open EntropySlice
open scoped ENNReal Classical

private theorem slice_count_bijOn {D : Set ℕ} {J : Set Position}
    {f : ℕ → Position} (h : Set.BijOn f D J) (P : Position → Prop) :
    (∑' n : ℕ, if P (f n) ∧ n ∈ D then (1 : ℝ≥0∞) else 0) =
      ∑' x : Position, if P x ∧ x ∈ J then (1 : ℝ≥0∞) else 0 := by
  let g : D → J := fun n => ⟨f n, h.1 n.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact h.2.1 a.property b.property
        (congrArg (fun x : J => x.val) hab)
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn, rfl⟩ := h.2.2 hx
      exact ⟨⟨n, hn⟩, rfl⟩
  let e : D ≃ J := Equiv.ofBijective g hg
  let w : Position → ℝ≥0∞ := fun x => if P x then 1 else 0
  calc
    _ = ∑' n : D, w (f n) := by
      rw [tsum_subtype D (fun n => w (f n))]
      apply tsum_congr
      intro n
      by_cases hn : n ∈ D <;> simp [hn, w]
    _ = ∑' x : J, w x := e.tsum_eq (fun x : J => w x)
    _ = _ := by
      rw [tsum_subtype J w]
      apply tsum_congr
      intro x
      by_cases hx : x ∈ J <;> simp [hx, w]

private theorem slice_graph_data {U : Flow} {H : ℝ} {C : Curves}
    (cover : ∀ t ∈ Icc 0 H, C.Covers U t) :
    ∃ X : ℝ × ℕ → Position,
      C.measure 0 H =
        (((volume.restrict (Icc (0 : ℝ) H)).prod
          (Measure.count : Measure ℕ)).restrict C.active).map
            (fun z => (z.1, X z)) ∧
      MeasurableSet C.active ∧
      Measurable (fun z : ℝ × ℕ => (z.1, X z)) ∧
      ∀ t ∈ Icc 0 H, Set.BijOn (fun n => X (t, n))
        {n | (t, n) ∈ C.active}
        {x : Position | ¬ ContinuousAt (U t) x} := by
  exact ⟨C.pos, rfl, C.measurable, measurable_fst.prodMk C.measurable_pos, cover⟩

theorem EntropySlice.Curves.measure_apply_slices {U : Flow} {H : ℝ} {C : Curves}
    (cover : ∀ t ∈ Icc 0 H, C.Covers U t) {A : Set Site} (hA : MeasurableSet A) :
    C.measure 0 H A = ∫⁻ t in Icc 0 H, ∑' x : Position,
      if (t,x) ∈ A ∧ ¬ ContinuousAt (U t) x then (1 : ℝ≥0∞) else 0 := by
  obtain ⟨X, hμ, hactive, hm, hbij⟩ := slice_graph_data cover
  let E : Set (ℝ × ℕ) :=
    (fun z : ℝ × ℕ => (z.1, X z)) ⁻¹' A ∩ C.active
  have hE : MeasurableSet E := (hm hA).inter hactive
  rw [hμ, Measure.map_apply hm hA, Measure.restrict_apply (hm hA),
    Measure.prod_apply hE]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hsec : MeasurableSet (Prod.mk t ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator_one hsec, lintegral_count]
  refine Eq.trans ?_ (Eq.trans
    (slice_count_bijOn (hbij t ht) (fun x => (t, x) ∈ A)) ?_)
  · apply tsum_congr
    intro n
    by_cases ha : (t, X (t, n)) ∈ A <;>
      by_cases hn : (t, n) ∈ C.active <;>
      simp [E, Set.indicator, ha, hn]
  · apply tsum_congr
    intro x
    by_cases ha : (t, x) ∈ A <;>
      by_cases hx : ContinuousAt (U t) x <;>
      simp [ha, hx]

end PeriodicEuler
end
end
