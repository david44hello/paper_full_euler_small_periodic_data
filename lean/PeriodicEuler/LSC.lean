-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PeriodicEuler

variable {X : Type*} [MetricSpace X]

/-- Moving the cut of a period preserves the variation, including the jump at the cut. -/
theorem eVariationOn_Icc_shift {f : ℝ → X} (hp : Function.Periodic f 1)
    {h : ℝ} (hh : h ∈ Icc 0 1) :
    eVariationOn f (Icc h (h + 1)) = eVariationOn f (Icc 0 1) := by
  have split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hab hbc (mem_univ b)
  have wrap : eVariationOn f (Icc 1 (h + 1)) = eVariationOn f (Icc 0 h) := by
    have he := eVariationOn.comp_eq_of_monotoneOn f (OrderIso.addRight (1 : ℝ))
      ((OrderIso.addRight (1 : ℝ)).monotone.monotoneOn (Icc 0 h))
    rw [OrderIso.image_Icc, show f ∘ OrderIso.addRight (1 : ℝ) = f from funext hp] at he
    simpa only [OrderIso.addRight_apply, zero_add] using he.symm
  rw [← split hh.2 (le_add_of_nonneg_left hh.1), wrap, add_comm, split hh.1 hh.2]

private theorem tendsto_partition_sum {ι : Type*} {l : Filter ι} {v : ℕ → ι → X} {u : ℕ → X}
    (hv : ∀ i, Tendsto (v i) l (𝓝 (u i))) (n : ℕ) :
    Tendsto (fun j => ∑ i ∈ Finset.range n, edist (v (i + 1) j) (v i j)) l
      (𝓝 (∑ i ∈ Finset.range n, edist (u (i + 1)) (u i))) :=
  tendsto_finsetSum _ fun i _ => (hv (i + 1)).edist (hv i)

/-- Lower semicontinuity for a.e. convergence on the line. Only the approximants
need to be periodic and only the limit needs to be right continuous. -/
theorem eVariationOn_le_liminf_of_ae_tendsto {F : ℕ → ℝ → X} {f : ℝ → X}
    (hp : ∀ k, Function.Periodic (F k) 1)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hae : ∀ᵐ x : ℝ, Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    eVariationOn f (Icc 0 1) ≤ liminf (fun k => eVariationOn (F k) (Icc 0 1)) atTop := by
  apply iSup_le
  rintro ⟨n, u, hu, us⟩
  -- All partition points can use the same translation, even at the two endpoints.
  have good : ∀ᵐ h : ℝ, ∀ i, Tendsto (fun k => F k (h + u i)) atTop (𝓝 (f (h + u i))) :=
    ae_all_iff.mpr fun i => (measurePreserving_add_right volume (u i)).quasiMeasurePreserving.ae hae
  have right (i : ℕ) : Tendsto (fun h => f (h + u i)) (𝓝[>] (0 : ℝ)) (𝓝 (f (u i))) := by
    apply (hr (u i)).tendsto.comp (f := fun h => h + u i)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, zero_add] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).add_const (u i)
    · exact eventually_nhdsWithin_of_forall fun h hh => le_add_of_nonneg_left (le_of_lt hh)
  apply le_of_tendsto_of_frequently (tendsto_partition_sum right n)
  rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
  intro δ hδ
  obtain ⟨h, ⟨h0, hδ'⟩, hconv⟩ := exists_good_time (lt_min hδ zero_lt_one) good
  refine ⟨h, ⟨h0, (lt_min_iff.mp hδ').1⟩, ?_⟩
  have hh : h ∈ Icc 0 1 := ⟨h0.le, (lt_min_iff.mp hδ').2.le⟩
  refine (tendsto_partition_sum hconv n).liminf_eq.ge.trans (liminf_le_liminf ?_)
  refine Eventually.of_forall fun k => ?_
  rw [← eVariationOn_Icc_shift (hp k) hh]
  exact eVariationOn.sum_le (u := fun i => h + u i) (fun _ _ hij => add_le_add_right (hu hij) h)
    fun i => ⟨le_add_of_nonneg_right (us i).1, add_le_add_right (us i).2 h⟩

/-- A uniform variation bound passes to the right-continuous representative. -/
theorem varLe_of_ae_tendsto {F : ℕ → ℝ → X} {f : ℝ → X} {b : ℝ}
    (hp : ∀ k, Function.Periodic (F k) 1)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hae : ∀ᵐ x : ℝ, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hb : ∀ k, VarLe (F k) b) : VarLe f b :=
  ⟨(hb 0).1, (eVariationOn_le_liminf_of_ae_tendsto hp hr hae).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun k => (hb k).2))⟩

/-- A subsequence converging a.e. along every sequence of times approaching from
the right suffices for the variation step in continuation. -/
theorem lowerVariation_of_ae_subseq {U : Flow}
    (hU : ∀ t : ℝ, 0 ≤ t → PeriodBV (U t))
    (hsub : ∀ t : ℝ, 0 ≤ t → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] t) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ x : ℝ, Tendsto (fun k => U (s (φ k)) x) atTop (𝓝 (U t x))) :
    LowerVariation U := by
  intro t b ht hb
  have often : ∃ᶠ s in 𝓝[>] t, 0 ≤ s ∧ VarLe (U s) b := by
    rw [(nhdsGT_basis t).frequently_iff]
    intro y hy
    obtain ⟨s, hs, hv⟩ := hb (y - t) (sub_pos.mpr hy)
    rw [add_sub_cancel] at hs
    exact ⟨s, hs, ht.trans hs.1.le, hv⟩
  obtain ⟨s, hs, hv⟩ := exists_seq_forall_of_frequently often
  obtain ⟨φ, -, hφ⟩ := hsub t ht s hs
  exact varLe_of_ae_tendsto (F := fun k => U (s (φ k)))
    (fun k => (hU _ (hv (φ k)).1).1) (hU t ht).2.1 hφ (fun k => (hv (φ k)).2)

/-- Extend convergence on one period to the line using countably many integer translates. -/
theorem ae_tendsto_of_periodic_Icc {F : ℕ → ℝ → X} {f : ℝ → X}
    (hp : ∀ᶠ k in atTop, Function.Periodic (F k) 1) (hf : Function.Periodic f 1)
    (hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    ∀ᵐ x : ℝ, Tendsto (fun k => F k x) atTop (𝓝 (f x)) := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp hae
  have hall : ∀ᵐ x : ℝ, ∀ m : ℤ, x - m ∈ Icc (0 : ℝ) 1 →
      Tendsto (fun k => F k (x - m)) atTop (𝓝 (f (x - m))) :=
    ae_all_iff.mpr fun m => (measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [hall] with x hx
  have hc := hx ⌊x⌋ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have he : f (x - ⌊x⌋) = f x := by simpa only [mul_one] using hf.sub_int_mul_eq (x := x) ⌊x⌋
  rw [he] at hc
  refine hc.congr' ?_
  filter_upwards [hp] with k hk
  simpa only [mul_one] using hk.sub_int_mul_eq (x := x) ⌊x⌋

/-- Right continuity in measure on one period supplies the a.e. subsequences. -/
theorem lowerVariation_of_tendstoInMeasure {U : Flow}
    (hU : ∀ t : ℝ, 0 ≤ t → PeriodBV (U t))
    (hc : ∀ t : ℝ, 0 ≤ t →
      TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) U (𝓝[>] t) (U t)) :
    LowerVariation U := by
  apply lowerVariation_of_ae_subseq hU
  intro t ht s hs
  obtain ⟨φ, hφ, hae⟩ := ((hc t ht).comp hs).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ae_tendsto_of_periodic_Icc ?_ (hU t ht).1 hae⟩
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin (hs.comp hφ.tendsto_atTop)] with k hk
  exact (hU _ (ht.trans (le_of_lt hk))).1

/-- Right continuity in spatial L¹ on a single period suffices for continuation. -/
theorem lowerVariation_of_L1 {U : Flow}
    (hU : ∀ t : ℝ, 0 ≤ t → PeriodBV (U t))
    (hc : ∀ t : ℝ, 0 ≤ t → Tendsto
      (fun s => eLpNorm (U s - U t) 1 (volume.restrict (Icc (0 : ℝ) 1))) (𝓝[>] t) (𝓝 0)) :
    LowerVariation U :=
  lowerVariation_of_tendstoInMeasure hU fun t ht =>
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hc t ht)

end PeriodicEuler
end
end
