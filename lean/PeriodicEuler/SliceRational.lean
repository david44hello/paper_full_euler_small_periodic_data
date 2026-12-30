-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology
namespace PeriodicEuler
namespace EntropySlice

/-- Test the rational point d for membership in a ball, with 1 as fallback.
The search may start to the left of zero to catch a jump at the seam. -/
private def rationalProbe (u : Profile) (a q : ℚ) (c : State) (d : ℚ) : ℝ :=
  if (d : ℝ) ∈ Ioo (a : ℝ) 1 ∧ dist (u d) c < (q : ℝ) then (d : ℝ) else 1

private def firstHit (u : Profile) (a q : ℚ) (c : State) : ℝ :=
  ⨅ d : ℚ, rationalProbe u a q c d

private theorem measurable_firstHit {T : ℝ} {U : Flow}
    (meas : Measurable (fun p : ↥(Icc (0 : ℝ) T) × ℝ => U p.1 p.2))
    (a q : ℚ) (c : State) :
    Measurable (fun t : ↥(Icc (0 : ℝ) T) => firstHit (U t) a q c) := by
  unfold firstHit
  apply Measurable.iInf
  intro d
  have hd : Measurable (fun t : ↥(Icc (0 : ℝ) T) => U t d) :=
    meas.comp (measurable_id.prodMk measurable_const)
  unfold rationalProbe
  exact Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_lt (hd.dist measurable_const) measurable_const)) measurable_const measurable_const

/-- A ball missed just to the left and hit just to the right detects the
boundary point exactly, even when its coordinate is irrational. -/
private theorem firstHit_eq {u : Profile} {x : ℝ} (hx : x < 1) {q : ℚ} {c : State}
    (hl : ∀ᶠ y in 𝓝[<] x, (q : ℝ) < dist (u y) c)
    (hr : ∀ᶠ y in 𝓝[>] x, dist (u y) c < (q : ℝ)) :
    ∃ a : ℚ, firstHit u a q c = x := by
  obtain ⟨l, hlx, left⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨r, hxr, right⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  obtain ⟨a, hla, hax⟩ := exists_rat_btwn hlx
  have lower (d : ℚ) : x ≤ rationalProbe u a q c d := by
    unfold rationalProbe
    split
    · rename_i hit
      by_contra! h
      exact (left ⟨hla.trans hit.1.1, h⟩).not_gt hit.2
    · exact hx.le
  refine ⟨a, le_antisymm ?_ (le_ciInf lower)⟩
  by_contra! h
  obtain ⟨d, hxd, hd⟩ := exists_rat_btwn (lt_min hxr (lt_min hx h))
  simp only [lt_min_iff] at hd
  have bound : BddBelow (range (rationalProbe u a q c)) := by
    refine ⟨x, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact lower e
  have hit : (d : ℝ) ∈ Ioo (a : ℝ) 1 ∧ dist (u d) c < (q : ℝ) :=
    ⟨⟨hax.trans hxd, hd.2.1⟩, right ⟨hxd, hd.1⟩⟩
  have upper : firstHit u a q c ≤ rationalProbe u a q c d := ciInf_le bound d
  rw [rationalProbe, ite_eq_left hit] at upper
  exact upper.not_gt hd.2.2

private theorem jump_firstHit {u : Profile} (hu : PeriodBV u) (p : Position)
    (jump : ¬ ContinuousAt u p) :
    ∃ a q : ℚ, ∃ i : ℕ, firstHit u a q (denseSeq State i) = p := by
  have hl := Acoustic.tendsto_left hu p
  have hr := ((hu.2.1 p).mono Ioi_subset_Ici_self).tendsto
  have ne : u p ≠ Function.leftLim u p := by
    intro he
    apply jump
    apply continuousAt_iff_continuous_left'_right'.mpr
    exact ⟨by simpa only [ContinuousWithinAt, he] using hl, hr⟩
  obtain ⟨i, hi⟩ := (denseRange_denseSeq State).exists_dist_lt (u p)
    (half_pos (dist_pos.mpr ne))
  have sep : dist (u p) (denseSeq State i) < dist (Function.leftLim u p) (denseSeq State i) := by
    linarith [dist_triangle_right (u p) (Function.leftLim u p) (denseSeq State i)]
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn sep
  obtain ⟨a, ha⟩ := firstHit_eq (u := u) p.property.2
    ((hl.dist tendsto_const_nhds).eventually_const_lt hq')
    ((hr.dist tendsto_const_nhds).eventually_lt_const hq)
  exact ⟨a, q, i, ha⟩

/-- A countable measurable list covering every spatial jump on every slice.
Repetitions and positions where the profile is continuous are allowed. -/
theorem jump_candidates {T : ℝ} {U : Flow} (bv : ∀ t ∈ Icc 0 T, PeriodBV (U t))
    (meas : Measurable (fun p : ↥(Icc (0 : ℝ) T) × ℝ => U p.1 p.2)) :
    ∃ x : ℕ → ℝ → Position, (∀ n, Measurable (x n)) ∧
      ∀ t ∈ Icc 0 T, ∀ p : Position, ¬ ContinuousAt (U t) p → ∃ n, x n t = p := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ × ℕ)
  let zero : Position := ⟨0, le_rfl, zero_lt_one⟩
  let pos : ℝ → Position := fun y => if h : y ∈ Ico (0 : ℝ) 1 then ⟨y, h⟩ else zero
  have hp : Measurable pos :=
    Measurable.dite (f := fun y : Position => y) (g := fun _ => zero)
      measurable_id measurable_const measurableSet_Ico
  let f (n : ℕ) (t : ↥(Icc (0 : ℝ) T)) :=
    pos (firstHit (U t) (e n).1 (e n).2.1 (denseSeq State (e n).2.2))
  refine ⟨fun n t => if h : t ∈ Icc 0 T then f n ⟨t, h⟩ else zero, ?_, ?_⟩
  · intro n
    exact Measurable.dite (f := f n) (g := fun _ => zero)
      (hp.comp (measurable_firstHit meas _ _ _)) measurable_const measurableSet_Icc
  intro t ht p jump
  obtain ⟨a, q, i, hit⟩ := jump_firstHit (bv t ht) p jump
  obtain ⟨n, hn⟩ := he (a, q, i)
  exact ⟨n, by simp only [dite_eq_left ht, f, hn, hit, pos, dite_eq_left p.property]⟩

end EntropySlice
end PeriodicEuler
end
end
