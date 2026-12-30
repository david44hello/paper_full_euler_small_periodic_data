-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Budget
public import PeriodicEuler.Clusters
public import PeriodicEuler.Waves
public import PeriodicEuler.Finite
public import PeriodicEuler.Exhaustion

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
open Budget

/-- Supremum of the gains in mean entropy, measured from the initial slice. -/
def entropyGainSup (U : Flow) (I : Set ℝ) : ℝ :=
  sSup ((fun t => periodEntropy U t - periodEntropy U 0) '' I)

/-- The unit windows include both endpoints. A null window has peak zero. -/
def unitPeaks (W : ℝ → Waves) (B : ℝ) (D : Set ℝ) (n : ℕ) : ℝ :=
  peak (clusterSize W B) (window D n (n + 1))

/-- A common constant for the entropy and initial-size estimates in Corollary 4.2. -/
def Parameters.sumConstant (p : Parameters) := max (4 * p.factor * p.D) (6 * p.D)

theorem Parameters.sumConstant_pos (p : Parameters) : 0 < p.sumConstant :=
  lt_of_lt_of_le (mul_pos (by norm_num) (zero_lt_one.trans_le p.hD)) (le_max_right _ _)

/-- Corollary 4.2. The peak windows are cut by the closed time domain D.
The supremum of the entropy gains uses I, which omits a finite right endpoint. -/
structure SharpSum (U : Flow) (W : ℝ → Waves) (p : Parameters) (δ a : ℝ)
    (D I : Set ℝ) : Prop where
  isPeak : ∀ n : ℕ, IsPeak (clusterSize W p.B) (window D n (n + 1)) (unitPeaks W p.B D n)
  summable : Summable (unitPeaks W p.B D)
  gain_nonneg : 0 ≤ entropyGainSup U I
  gain_le : entropyGainSup U I ≤ p.D * δ^2
  bound : (∑' n, unitPeaks W p.B D n) ≤ 4 * p.factor * entropyGainSup U I + 6 * (p.D * a^3)
  sharp : (∑' n, unitPeaks W p.B D n) ≤ p.sumConstant * (entropyGainSup U I + a^3)
  quadratic : (∑' n, unitPeaks W p.B D n) ≤ p.sumConstant * (δ^2 + a^3)

variable {G : Gas} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ} {p : Parameters}
    {δ a k T : ℝ}

/-- This includes a window meeting the time domain only at the final endpoint. -/
theorem SharpSum.eq_zero_of_null {D I : Set ℝ} (h : SharpSum U W p δ a D I) (n : ℕ)
    (hn : volume (window D n (n + 1)) = 0) : unitPeaks W p.B D n = 0 := by
  have hnull : ∀ᵐ t : ℝ, t ∉ window D n (n + 1) := by simpa [ae_iff] using hn
  exact le_antisymm ((h.isPeak n).least 0 le_rfl
    (hnull.mono fun _ ht hm => (ht hm).elim)) (h.isPeak n).nonneg

/-- The production identity gives continuity up to the final trace. -/
theorem Segment.entropyGainSup_eq (d : Segment G U W K p δ a k T) (hT : 0 < T) :
    entropyGainSup U (Ico 0 T) = periodEntropy U T - periodEntropy U 0 := by
  let f := fun t => periodEntropy U t - periodEntropy U 0
  have hc : ContinuousOn f (Icc 0 T) := by
    apply (intervalIntegral.continuousOn_primitive_Icc
      (d.production 0 T le_rfl hT.le le_rfl).1.integrable).congr
    exact fun t ht => (d.production 0 t le_rfl ht.1 ht.2).2
  have hm : MonotoneOn f (Ico 0 T) := by
    intro s hs t ht hst
    obtain ⟨hp,he⟩ := d.production s t hs.1 hst ht.2.le
    exact sub_le_sub_right (hp.budget he).1 _
  exact ((isLUB_Ico hT).isLUB_of_tendsto hm (nonempty_Ico.mpr hT)
    ((hc T (right_mem_Icc.mpr hT.le)).mono Ico_subset_Icc_self)).sSup_eq

private theorem sharpSum_of_control {D I : Set ℝ} {E : ℝ → ℝ} {e : ℝ}
    (h : ClusterControl D (clusterSize W p.B) E p.factor e (p.D * a^3) (p.D * δ^2))
    (ha : 0 ≤ a) (hupper : entropyGainSup U I ≤ p.D * δ^2)
    (hgain : ∀ t ≥ 0, E t - E 0 ≤ entropyGainSup U I) :
    SharpSum U W p δ a D I := by
  have hs : ClusterControl D (clusterSize W p.B) E p.factor e (p.D * a^3)
      (entropyGainSup U I) := { h with gain := hgain }
  obtain ⟨hsum,hbound⟩ := hs.sum_peaks
  have hg : 0 ≤ entropyGainSup U I := by simpa using hgain 0 le_rfl
  have hf : 0 ≤ 4 * p.factor := mul_nonneg (by norm_num) h.coeff
  have hC : 4 * p.factor * p.D ≤ p.sumConstant := le_max_left _ _
  have hm : 6 * (p.D * a^3) ≤ p.sumConstant * a^3 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ha 3)
  refine ⟨?_,hsum,hg,hupper,hbound,hbound.trans ?_,hbound.trans ?_⟩
  · intro n
    apply peak_spec h.cap
    filter_upwards [h.bounded] with t ht using fun hm => ht hm.1
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right hf p.hD).trans hC) hg) hm
  · rw [mul_add]
    refine add_le_add ((mul_le_mul_of_nonneg_left hupper hf).trans ?_) hm
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg δ)

private theorem sound_cap_nonneg (h : Controlled G U (fun t => (W t).total) K a k T) :
    0 ≤ a :=
  le_trans (show 0 ≤ (W 0).total from add_nonneg measureReal_nonneg measureReal_nonneg)
    h.start.1

/-- Corollary 4.2 on a single finite segment, including horizons shorter than one. -/
theorem Segment.sharpSum (d : Segment G U W K p δ a k T) (hT : 0 < T)
    (run : Controlled G U (fun t => (W t).total) K a k T) :
    SharpSum U W p δ a (Icc 0 T) (Ico 0 T) := by
  have ha := sound_cap_nonneg run
  apply sharpSum_of_control (d.control ha hT.le run) ha
  · rw [d.entropyGainSup_eq hT]
    exact d.thermal.gain T (right_mem_Icc.mpr hT.le)
  · intro t ht
    rw [d.entropyGainSup_eq hT, stoppedMean, stoppedMean, min_eq_left hT.le]
    obtain ⟨hp,he⟩ := d.production (min t T) T (le_min ht hT.le) (min_le_right _ _) le_rfl
    exact sub_le_sub_right (hp.budget he).1 _

/-- The finite estimates hold with the same constant at every positive horizon. -/
theorem SegmentFamily.sharpSum_finite (hf : SegmentFamily G U W K p δ a k)
    (run : ∀ T ≥ 0, Controlled G U (fun t => (W t).total) K a k T) (T : ℝ) (hT : 0 < T) :
    SharpSum U W p δ a (Icc 0 T) (Ico 0 T) :=
  (hf T hT).some.sharpSum hT (run T hT.le)

/-- Corollary 4.2 on the whole half-line. Exhaustion supplies the interior
estimate, and the uniform entropy budget bounds the supremum on the half-line. -/
theorem SegmentFamily.sharpSum (hf : SegmentFamily G U W K p δ a k)
    (run : ∀ T ≥ 0, Controlled G U (fun t => (W t).total) K a k T) :
    SharpSum U W p δ a (Ici 0) (Ici 0) := by
  have ha := sound_cap_nonneg (run 0 le_rfl)
  have h := hf.control ha run
  have hub : p.D * δ^2 ∈ upperBounds ((fun t => periodEntropy U t - periodEntropy U 0) '' Ici 0) := by
    rintro _ ⟨t,ht,rfl⟩
    exact h.gain t ht
  apply sharpSum_of_control h ha
  · exact csSup_le (nonempty_Ici.image _) hub
  · exact fun t ht => le_csSup ⟨_,hub⟩ (mem_image_of_mem _ ht)

end PeriodicEuler
end
end
