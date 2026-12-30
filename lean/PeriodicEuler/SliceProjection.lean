-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped ENNReal

private theorem slice_bound_Ioo {μ : Measure ℝ} {H K : ℝ}
    (nn : 0 ≤ K) (inside : ∀ᵐ t ∂μ, t ∈ Ioo 0 H)
    (bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ H →
      μ (Ioo a b) ≤ ENNReal.ofReal (K * (b-a))) (a b : ℝ) :
    μ (Ioo a b) ≤ ENNReal.ofReal (K * (b-a)) := by
  calc
    μ (Ioo a b) ≤ μ (Ioo (max a 0) (min b H)) := by
      apply measure_mono_ae
      filter_upwards [inside] with t ht
      intro h
      exact ⟨max_lt h.1 ht.1, lt_min h.2 ht.2⟩
    _ ≤ ENNReal.ofReal (K * (b-a)) := by
      by_cases h : max a 0 ≤ min b H
      · refine (bound _ _ (le_max_right _ _) h (min_le_right _ _)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub (min_le_left _ _) (le_max_left _ _)) nn
      · have he : Ioo (max a 0) (min b H) = ∅ := by
          ext x
          constructor
          · intro hx
            exact (h (hx.1.trans hx.2).le).elim
          · intro hx
            exact False.elim hx
        rw [he, measure_empty]
        exact zero_le

private theorem slice_bound_Ioc {μ : Measure ℝ} {K : ℝ}
    (nn : 0 ≤ K)
    (hopen : ∀ a b : ℝ, μ (Ioo a b) ≤ ENNReal.ofReal (K * (b-a)))
    (a b : ℝ) (hab : a ≤ b) :
    (μ (Ioc a b)).toReal ≤ K * (b-a) := by
  have hc : Continuous (fun c : ℝ => K * (c-a)) := by
    fun_prop
  have hlim : Tendsto (fun c : ℝ => K * (c-a)) (𝓝[>] b)
      (𝓝 (K * (b-a))) :=
    (hc.tendsto b).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c hc'
  have hbc : b < c := hc'
  have hsub : Ioc a b ⊆ Ioo a c := by
    intro x hx
    exact ⟨hx.1, lt_of_le_of_lt hx.2 hbc⟩
  have hle := (measure_mono hsub).trans (hopen a c)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal
    (mul_nonneg nn (sub_nonneg.mpr (hab.trans hbc.le)))] at hr
  exact hr

private theorem slice_cumulative_diff (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℝ) (hab : a ≤ b) :
    (μ (Iic b)).toReal - (μ (Iic a)).toReal = (μ (Ioc a b)).toReal := by
  have hsplit : Iic b = Iic a ∪ Ioc a b := by
    ext x
    simp only [mem_Iic, mem_union, mem_Ioc]
    constructor
    · intro hxb
      rcases le_or_gt x a with hxa | hax
      · exact Or.inl hxa
      · exact Or.inr ⟨hax, hxb⟩
    · rintro (h | h)
      · exact h.trans hab
      · exact h.2
  have hd : Disjoint (Iic a) (Ioc a b) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx) hy.1
  rw [hsplit, measure_union hd measurableSet_Ioc,
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  ring

private theorem slice_measure_ext {μ ν : Measure ℝ}
    (h : ∀ a b : ℝ, μ (Ioc a b) = ν (Ioc a b))
    (hfin : ∀ a b : ℝ, ν (Ioc a b) < ∞) : μ = ν := by
  have hlocal (ρ : Measure ℝ) (hρ : ∀ a b : ℝ, ρ (Ioc a b) < ∞) :
      IsLocallyFiniteMeasure ρ := by
    refine ⟨fun x => ⟨Ioc (x-1) (x+1), ?_, hρ _ _⟩⟩
    exact Ioc_mem_nhds (by linarith) (by linarith)
  have : IsLocallyFiniteMeasure μ := hlocal μ (by
    intro a b
    rw [h a b]
    exact hfin a b)
  have : IsLocallyFiniteMeasure ν := hlocal ν hfin
  apply Measure.ext_of_Ioc
  intros
  apply h

private theorem slice_dominating_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : ℝ} (nn : 0 ≤ K)
    (hopen : ∀ a b : ℝ, μ (Ioo a b) ≤ ENNReal.ofReal (K * (b-a))) :
    ∃ ν : Measure ℝ, μ + ν = ENNReal.ofReal K • (volume : Measure ℝ) := by
  let F : ℝ → ℝ := fun x => (μ (Iic x)).toReal
  let g : ℝ → ℝ := fun x => K * x - F x
  have hsub (a b : ℝ) (hab : a ≤ b) :
      F b - F a = (μ (Ioc a b)).toReal :=
    slice_cumulative_diff μ a b hab
  have hg (a b : ℝ) (hab : a ≤ b) :
      0 ≤ g b - g a ∧ g b - g a ≤ K * (b-a) := by
    have h₁ : 0 ≤ F b - F a := by
      rw [hsub a b hab]
      exact ENNReal.toReal_nonneg
    have h₂ := slice_bound_Ioc nn hopen a b hab
    rw [← hsub a b hab] at h₂
    dsimp only [g]
    constructor <;> linarith
  have hmono : Monotone g := by
    intro a b hab
    exact sub_nonneg.mp (hg a b hab).1
  have hcont (a : ℝ) : ContinuousWithinAt g (Ici a) a := by
    change Tendsto g (𝓝[≥] a) (𝓝 (g a))
    have hu : Continuous (fun b : ℝ => g a + K * (b-a)) := by
      fun_prop
    have hlim : Tendsto (fun b : ℝ => g a + K * (b-a)) (𝓝[≥] a)
        (𝓝 (g a)) := by
      simpa only [sub_self, mul_zero, add_zero] using
        ((hu.tendsto a).mono_left (nhdsWithin_le_nhds (s := Ici a)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact hmono (show a ≤ b from hb)
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have h := (hg a b hb).2
      change g b ≤ g a + K * (b-a)
      linarith
  let f : StieltjesFunction ℝ := ⟨g, hmono, hcont⟩
  refine ⟨f.measure, slice_measure_ext ?_ ?_⟩
  · intro a b
    rcases le_total a b with hab | hba
    · rw [add_apply, f.measure_Ioc, smul_apply,
        smul_eq_mul, Real.volume_Ioc, ← ENNReal.ofReal_mul nn]
      change μ (Ioc a b) + ENNReal.ofReal (g b - g a) =
        ENNReal.ofReal (K * (b-a))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Ioc a b)),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (hg a b hab).1]
      congr 1
      rw [← hsub a b hab]
      dsimp only [g]
      ring
    · have he : Ioc a b = ∅ := by
        ext x
        constructor
        · intro hx
          exact ((not_lt_of_ge hba) (lt_of_lt_of_le hx.1 hx.2)).elim
        · intro hx
          exact False.elim hx
      simp only [he, measure_empty]
  · intro a b
    rw [smul_apply, smul_eq_mul, Real.volume_Ioc,
      ← ENNReal.ofReal_mul nn]
    exact ENNReal.ofReal_lt_top

theorem null_time_projection {μ : Measure ℝ} {H K : ℝ} (pos : 0 < H)
    (nn : 0 ≤ K) (inside : ∀ᵐ t ∂μ, t ∈ Ioo 0 H)
    (bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ H →
      μ (Ioo a b) ≤ ENNReal.ofReal (K * (b-a))) : μ ≪ volume := by
  have hopen := slice_bound_Ioo nn inside bound
  have : IsFiniteMeasure μ := by
    constructor
    calc
      μ univ ≤ μ (Ioo 0 H) := by
        apply measure_mono_ae
        filter_upwards [inside] with t ht
        exact fun _ => ht
      _ ≤ ENNReal.ofReal (K * (H-0)) := bound 0 H le_rfl pos.le le_rfl
      _ < ∞ := ENNReal.ofReal_lt_top
  obtain ⟨ν, heq⟩ := slice_dominating_measure nn hopen
  intro s hs
  have hle : μ s ≤ (ENNReal.ofReal K • (volume : Measure ℝ)) s := by
    rw [← heq, add_apply]
    exact le_add_of_nonneg_right zero_le
  rw [smul_apply, hs, smul_zero] at hle
  exact le_antisymm hle zero_le

end PeriodicEuler
end
end
