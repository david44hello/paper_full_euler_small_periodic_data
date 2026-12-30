-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RunInput

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private theorem entropy_tails (u : Profile) (z : ℝ) :
    (∀ x ≤ z, RunInput.leftEntropy u z x = RunInput.leftEntropy u z z) ∧
    (∀ x ≥ z+1, RunInput.leftEntropy u z x = RunInput.leftEntropy u z (z+1)) := by
  have hz : z ≤ z+1 := by linarith
  constructor
  · intro x hx
    have he : Localize.clampAt z (z+1) x = z := by
      unfold Localize.clampAt
      exact max_eq_left ((min_le_left x (z+1)).trans hx)
    unfold RunInput.leftEntropy
    rw [he, Localize.clamp_eq (show z ∈ Icc z (z+1) from ⟨le_rfl, hz⟩)]
  · intro x hx
    have he : Localize.clampAt z (z+1) x = z+1 := by
      unfold Localize.clampAt
      rw [min_eq_right hx, max_eq_right hz]
    unfold RunInput.leftEntropy
    rw [he, Localize.clamp_eq (show z+1 ∈ Icc z (z+1) from ⟨hz, le_rfl⟩)]

private theorem entropy_right_inside {u : Profile} (hu : PeriodBV u)
    {z x r : ℝ} (hx : x ∈ Ico z (z+1)) (hr : 0 < r) :
    ∃ b c : ℝ, x < b ∧
      ∀ y ∈ Ioc x b, dist (RunInput.leftEntropy u z y) c ≤ r := by
  let v : Profile := Localize.truncate (u x) u z (z+1)
  have he : EqOn v u (Icc z (z+1)) :=
    Localize.truncate_eq (u x) u z (z+1)
  have hv : ContinuousWithinAt v (Ici x) x :=
    Localize.truncate_right (u x) hu z (z+1) x
  have hc : Continuous entropy := by
    change Continuous (fun w : ℝ × ℝ × ℝ => w.2.2)
    fun_prop
  have hcv : ContinuousWithinAt (entropy ∘ v) (Ici x) x :=
    (hc.tendsto (v x)).comp hv
  obtain ⟨d, hd, hclose⟩ := Metric.continuousWithinAt_iff.mp hcv r hr
  refine ⟨min (z+1) (x+d), entropy (v x), lt_min hx.2 (by linarith), ?_⟩
  rintro y ⟨hxy, hy⟩
  have hyz : y ≤ z+1 := hy.trans (min_le_left _ _)
  have hyd : y ≤ x+d := hy.trans (min_le_right _ _)
  have hyI : y ∈ Icc z (z+1) := ⟨hx.1.trans hxy.le, hyz⟩
  unfold RunInput.leftEntropy
  rw [Localize.clamp_eq hyI]
  have hu' : Tendsto u (𝓝[<] y) (𝓝 (Function.leftLim u y)) :=
    Acoustic.tendsto_left hu y
  have ht : Tendsto (fun t => dist (entropy (u t)) (entropy (v x)))
      (𝓝[<] y) (𝓝 (dist (entropy (Function.leftLim u y)) (entropy (v x)))) :=
    ((hc.tendsto _).comp hu').dist tendsto_const_nhds
  apply le_of_tendsto ht
  have hl : Ioi x ∈ 𝓝[<] y :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hxy)
  have hupp : Iio y ∈ 𝓝[<] y := self_mem_nhdsWithin
  filter_upwards [hl, hupp] with t hxt hty
  change x < t at hxt
  change t < y at hty
  have htI : t ∈ Icc z (z+1) :=
    ⟨hx.1.trans hxt.le, hty.le.trans hyz⟩
  have hdt : dist t x < d := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxt)]
    linarith
  change dist (entropy (u t)) (entropy (v x)) ≤ r
  rw [← he htI]
  exact (@hclose t hxt.le hdt).le

private theorem entropy_right_piece {u : Profile} (hu : PeriodBV u)
    (z x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ b c : ℝ, x < b ∧
      ∀ y ∈ Ioc x b, dist (RunInput.leftEntropy u z y) c ≤ r := by
  obtain ⟨before, after⟩ := entropy_tails u z
  rcases lt_or_ge x z with hx | hx
  · refine ⟨z, RunInput.leftEntropy u z z, hx, ?_⟩
    intro y hy
    rw [before y hy.2, dist_self]
    exact hr.le
  rcases lt_or_ge x (z+1) with hx' | hx'
  · exact entropy_right_inside hu (z := z) ⟨hx, hx'⟩ hr
  · refine ⟨x+1, RunInput.leftEntropy u z (z+1), by linarith, ?_⟩
    intro y hy
    rw [after y (hx'.trans hy.1.le), dist_self]
    exact hr.le

private theorem entropy_window (S : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (left : ∀ x, ContinuousWithinAt S (Iic x) x)
    (right : ∀ x, ∃ b c : ℝ, x < b ∧
      ∀ y ∈ Ioc x b, dist (S y) c ≤ ε / 2) (x : ℝ) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧
      ∀ p q : ℝ, a < p → p ≤ q → q ≤ b → (p ≤ x → q ≤ x) →
        dist (S p) (S q) ≤ ε := by
  obtain ⟨d, hd, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (left x) (ε / 2) (half_pos hε)
  obtain ⟨b, c, hxb, hright⟩ := right x
  have hleft : ∀ y ∈ Ioc (x-d) x, dist (S y) (S x) ≤ ε / 2 := by
    rintro y ⟨hy, hyx⟩
    have hdy : dist y x < d := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact (@hclose y hyx hdy).le
  have join (p q w : ℝ) (hp : dist (S p) w ≤ ε / 2)
      (hq : dist (S q) w ≤ ε / 2) : dist (S p) (S q) ≤ ε := by
    have htri := dist_triangle (S p) w (S q)
    rw [dist_comm w (S q)] at htri
    linarith
  refine ⟨x-d, b, ⟨by linarith, hxb⟩, ?_⟩
  intro p q hp hpq hq hcut
  by_cases hpx : p ≤ x
  · exact join p q (S x) (hleft p ⟨hp, hpx⟩)
      (hleft q ⟨hp.trans_le hpq, hcut hpx⟩)
  · have hxp : x < p := lt_of_not_ge hpx
    exact join p q c (hright p ⟨hxp, hpq.trans hq⟩)
      (hright q ⟨hxp.trans_le hpq, hq⟩)

private theorem frozen_close_of_windows (S : ℝ → ℝ) (z : ℝ)
    (before : ∀ x ≤ z, S x = S z)
    (after : ∀ x ≥ z+1, S x = S (z+1))
    {ε : ℝ} (hε : 0 < ε)
    (windows : ∀ x : ℝ, ∃ a b : ℝ, x ∈ Ioo a b ∧
      ∀ p q : ℝ, a < p → p ≤ q → q ≤ b → (p ≤ x → q ≤ x) →
        dist (S p) (S q) ≤ ε) :
    ∃ f : Limits.Frozen, ∀ x, |S x - f.S x| ≤ ε := by
  classical
  choose a b hw using windows
  obtain ⟨t, ht⟩ := (isCompact_Icc : IsCompact (Icc z (z+1))).elim_finite_subcover
    (fun x : ℝ => Ioo (a x) (b x)) (fun _ => isOpen_Ioo) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, (hw x).1⟩)
  let F : Finset ℝ := insert z (insert (z+1) (t ∪ t.image b))
  have hz : z ∈ F := by simp [F]
  have hz' : z+1 ∈ F := by simp [F]
  have hcuts : ∀ i ∈ t, i ∈ F ∧ b i ∈ F := by
    intro i hi
    simp only [F, Finset.mem_insert, Finset.mem_union]
    exact ⟨Or.inr (Or.inr (Or.inl hi)),
      Or.inr (Or.inr (Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))⟩
  let nextCuts : ℝ → Finset ℝ := fun x => F.filter (fun m => x ≤ m)
  let sample : Finset ℝ → ℝ := fun A =>
    if h : A.Nonempty then S (A.min' h) else S (z+1)
  have hflat : ∀ x y : ℝ, x < y → (∀ m ∈ F, m ∉ Ioo x y) →
      ∀ w ∈ Ioc x y, sample (nextCuts w) = sample (nextCuts y) := by
    intro x y _ hempty w hw'
    apply congrArg sample
    apply Finset.ext
    intro m
    simp only [nextCuts, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hwm⟩
      refine ⟨hm, le_of_not_gt ?_⟩
      intro hmy
      exact hempty m hm ⟨hw'.1.trans_le hwm, hmy⟩
    · rintro ⟨hm, hym⟩
      exact ⟨hm, hw'.2.trans hym⟩
  refine ⟨⟨fun x => sample (nextCuts x), F, hflat⟩, ?_⟩
  intro x
  change |S x - sample (nextCuts x)| ≤ ε
  rw [← Real.dist_eq]
  by_cases h : (nextCuts x).Nonempty
  · let y := (nextCuts x).min' h
    have hval : sample (nextCuts x) = S y := by
      simp only [sample, dite_eq_left h, y]
    rw [hval]
    have hymem : y ∈ nextCuts x := Finset.min'_mem _ h
    have hxy : x ≤ y := (Finset.mem_filter.mp hymem).2
    have hnext : ∀ m ∈ F, x ≤ m → y ≤ m := by
      intro m hm hxm
      exact Finset.min'_le (nextCuts x) m (Finset.mem_filter.mpr ⟨hm, hxm⟩)
    rcases le_or_gt x z with hx | hx
    · rw [before x hx, before y (hnext z hz hx), dist_self]
      exact hε.le
    rcases le_or_gt x (z+1) with hx' | hx'
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (show x ∈ Icc z (z+1) from ⟨hx.le, hx'⟩))
      obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
      have hxi' : x ∈ Ioo (a i) (b i) := hxi
      obtain ⟨hic, hbc⟩ := hcuts i hit
      exact (hw i).2 x y hxi'.1 hxy (hnext (b i) hbc hxi'.2.le)
        (fun hxi'' => hnext i hic hxi'')
    · rw [after x hx'.le, after y (hx'.le.trans hxy), dist_self]
      exact hε.le
  · have hx : z+1 ≤ x := by
      apply le_of_not_gt
      intro hlt
      exact h ⟨z+1, Finset.mem_filter.mpr ⟨hz', hlt.le⟩⟩
    have hval : sample (nextCuts x) = S (z+1) := by
      simp only [sample, dite_eq_right h]
    rw [hval, after x hx, dist_self]
    exact hε.le

private theorem frozen_entropy_close {u : Profile} (hu : PeriodBV u)
    (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Limits.Frozen, ∀ x, |RunInput.leftEntropy u z x - f.S x| ≤ ε := by
  obtain ⟨before, after⟩ := entropy_tails u z
  apply frozen_close_of_windows (RunInput.leftEntropy u z) z before after hε
  exact entropy_window (RunInput.leftEntropy u z) hε
    (RunInput.leftEntropy_left hu z)
    (fun x => entropy_right_piece hu z x (half_pos hε))

theorem RunInput.frozen_exists {u : Profile} (hu : PeriodBV u) (z : ℝ) :
    ∃ f : ℕ → Limits.Frozen, ∀ (j : ℕ) x,
      |RunInput.leftEntropy u z x - (f j).S x| ≤ 1 / ((j : ℝ) + 1) := by
  have h : ∀ j : ℕ, ∃ f : Limits.Frozen, ∀ x,
      |RunInput.leftEntropy u z x - f.S x| ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    exact frozen_entropy_close hu z (by positivity)
  choose f hf using h
  exact ⟨f, hf⟩

end PeriodicEuler
end
end
