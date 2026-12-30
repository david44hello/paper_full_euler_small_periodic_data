-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Chain
public import PeriodicEuler.Contact
public import PeriodicEuler.Limit
public import PeriodicEuler.Clusters

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

private theorem sub_bound (f g : ℝ → ℝ) :
    eVariationOn (f - g) (Icc 0 1) ≤ eVariationOn f (Icc 0 1) + eVariationOn g (Icc 0 1) := by
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := f) (n := n) hu hs)
    (eVariationOn.sum_le (f := g) (n := n) hu hs))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => edist_vsub_vsub_le (f (u (i + 1))) (g (u (i + 1))) _ _

private theorem sub_bv {f g : ℝ → ℝ} (hf : PeriodBV f) (hg : PeriodBV g) :
    BoundedVariationOn (f - g) (Icc 0 1) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2.2,hg.2.2⟩) (sub_bound _ _)

private theorem sub_triangle {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f (Icc 0 1)) (hg : BoundedVariationOn g (Icc 0 1)) :
    variation (f - g) ≤ variation f + variation g := by
  unfold variation
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)
    (sub_bound _ _)).trans_eq (ENNReal.toReal_add hf hg)

theorem VarLe.weaken {X : Type*} [MetricSpace X] {f : ℝ → X} {a b : ℝ}
    (h : VarLe f a) (hab : a ≤ b) : VarLe f b :=
  ⟨h.1.trans hab,h.2.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem VarLe.real {f : ℝ → ℝ} {a : ℝ} (h : VarLe f a) : variation f ≤ a :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans_eq (ENNReal.toReal_ofReal h.1)

theorem variation_step {f g z : ℝ → ℝ} (hf : PeriodBV f) (hg : PeriodBV g) (hz : PeriodBV z)
    {b : ℝ} (h : VarLe (f - g) b) :
    dist (variation (f - z)) (variation (g - z)) ≤ b := by
  have hneg : variation (z - g) = variation (g - z) := by
    have neg (a : ℝ → ℝ) (ha : BoundedVariationOn a (Icc 0 1)) :
        variation (-a) ≤ variation a := by
      have hc : BoundedVariationOn (0 : ℝ → ℝ) (Icc 0 1) := (periodBV_const (0:ℝ)).2.2
      have h0 : variation 0 = 0 := by
        change (eVariationOn (fun _ : ℝ => (0 : ℝ)) _).toReal = 0
        rw [variation_const, ENNReal.toReal_zero]
      simpa [h0] using sub_triangle hc ha
    exact le_antisymm (by simpa using neg _ (sub_bv hg hz)) (by simpa using neg _ (sub_bv hz hg))
  have hu := sub_triangle (sub_bv hf hg) (sub_bv hz hg)
  have hl := sub_triangle (sub_bv hf hz) (sub_bv hf hg)
  rw [sub_sub_sub_cancel_right, hneg] at hu
  rw [sub_sub_sub_cancel_left] at hl
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h.real]

theorem variation_dist_zero {f z : ℝ → ℝ} (hf : PeriodBV f) (hz : PeriodBV z)
    {b : ℝ} (h : dist (variation (f - z)) (variation (z - z)) ≤ b) : VarLe (f - z) b := by
  have hz' : variation (z - z) = 0 := by
    rw [sub_self]
    change (eVariationOn (fun _ : ℝ => (0 : ℝ)) _).toReal = 0
    rw [variation_const, ENNReal.toReal_zero]
  have hp := dist_nonneg.trans h
  rw [hz',Real.dist_eq,sub_zero] at h
  exact ⟨hp,(ENNReal.le_ofReal_iff_toReal_le (sub_bv hf hz) hp).mpr ((le_abs_self _).trans h)⟩

/-- The short-time variation bound of Lemma 4.8 and summability of the unit
maxima imply the variation Cauchy criterion, uniformly in the two times. -/
theorem entropy_cauchy {S : ScalarField} {θ C : ℝ} {a : ℕ → ℝ}
    (hθ : 0 < θ) (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    (hbv : ∀ t ≥ 0, PeriodBV (S t))
    (hstep : ∀ᵐ s : ℝ, 0 ≤ s → ∀ t ∈ Icc s (s + θ), VarLe (S t - S s) (C * a ⌊s⌋₊)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t ≥ T, ∀ s ≥ T, VarLe (S t - S s) ε := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => 2 * (⌈1 / θ⌉₊ : ℝ) * C * ∑' i, a (i + n))
      atTop (𝓝 0) := by
    simpa using (tendsto_sum_nat_add a).const_mul (2 * (⌈1 / θ⌉₊ : ℝ) * C)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨n + 1, ?_⟩
  intro t ht s hs
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  apply variation_dist_zero (hbv _ ht0) (hbv _ hs0)
  refine (unit_averaging_tail (f := fun u => variation (S u - S s))
    hθ hC ha hsum ?_ n ht hs).trans (le_of_lt hn)
  filter_upwards [hstep] with r hr
  intro hr0 u hu
  exact variation_step (hbv u (hr0.trans hu.1)) (hbv _ hr0) (hbv _ hs0) (hr hr0 u hu)

/-- Convergence in both variation and L¹ from the short-step bound and
Corollary 4.2, with monotone bounded mean entropy. -/
theorem ClusterControl.entropyLimit {U : Flow} {g : ℝ → ℝ} {B k m budget θ C : ℝ}
    (h : ClusterControl (Ici 0) g (fun t => ∫ x in (0 : ℝ)..1, field U PeriodicEuler.entropy t x)
      B k m budget) (hθ : 0 < θ) (hC : 0 ≤ C)
    (hbv : ∀ t ≥ 0, PeriodBV (U t))
    (hstep : ∀ᵐ s : ℝ, 0 ≤ s → ∀ t ∈ Icc s (s + θ),
      VarLe (field U PeriodicEuler.entropy t - field U PeriodicEuler.entropy s) (C * g s)) :
    ∃ S, EntropyLimit U S := by
  let a (n : ℕ) := peak g (window (Ici 0) n (n + 1))
  have hpk (n : ℕ) : IsPeak g (window (Ici 0) n (n + 1)) (a n) := by
    apply peak_spec h.cap
    filter_upwards [h.bounded] with r hr using fun hmem => hr hmem.1
  have hpa := ae_all_iff.mpr (fun n => (hpk n).upper)
  let E (t : ℝ) := ∫ x in (0 : ℝ)..1, field U PeriodicEuler.entropy t x
  have hmono : Monotone fun t : ℝ => E (max t 0) :=
    fun _ _ ht => h.entropy (le_max_right _ _) (le_max_right _ _) (max_le_max ht le_rfl)
  have hbounded : BddAbove (range fun t : ℝ => E (max t 0)) := by
    refine ⟨budget + E 0, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact sub_le_iff_le_add.mp (h.gain _ (le_max_right t 0))
  have hmean := tendsto_atTop_ciSup hmono hbounded
  have hs (t : ℝ) (ht : 0 ≤ t) : PeriodBV (field U PeriodicEuler.entropy t) :=
    (hbv _ ht).entropy_profile
  refine exists_entropyLimit_of_varLe_cauchy U hs (hmean.congr' ?_)
    (entropy_cauchy hθ hC (fun i => (hpk i).nonneg) h.sum_peaks.1 hs ?_)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [E,max_eq_left ht]
  · filter_upwards [hpa,hstep] with s hp hst
    intro hs0 t ht
    exact (hst hs0 _ ht).weaken (mul_le_mul_of_nonneg_left
      (hp ⌊s⌋₊ ⟨hs0,Nat.floor_le hs0,(Nat.lt_floor_add_one s).le⟩) hC)

end PeriodicEuler
end
end
