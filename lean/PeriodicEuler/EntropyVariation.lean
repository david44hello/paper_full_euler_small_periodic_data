-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Variation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

theorem variation_difference {f g : ℝ → ℝ} (hf : PeriodBV f) (hg : PeriodBV g) {b : ℝ}
    (h : VarLe (f - g) b) : variation f ≤ variation g + b := by
  have hv := variation_step hf hg (periodBV_const 0) h
  change dist (variation (f - 0)) (variation (g - 0)) ≤ b at hv
  rw [sub_zero,sub_zero,Real.dist_eq,abs_le] at hv
  linarith

def accumulated (θ C B m H : ℝ) :=
  C * m + (⌈1 / θ⌉₊ : ℝ) * C * (4 * B * H + 6 * m)

/-- The finite-time form of the entropy variation argument. The final
partial unit is allowed to be arbitrarily short. -/
theorem variation_on_interval {S : ScalarField} {g E : ℝ → ℝ} {B k m H T θ C : ℝ}
    (hc : ClusterControl (Icc 0 T) g E B k m H) (hθ : 0 < θ) (hC : 0 ≤ C)
    (hbv : ∀ t ∈ Icc 0 T, PeriodBV (S t))
    (h0 : ∀ t ∈ Icc 0 θ, t ≤ T → VarLe (S t - S 0) (C * m))
    (hstep : ∀ᵐ s : ℝ, s ∈ Icc 0 T → ∀ t ∈ Icc s (s + θ), t ≤ T →
      VarLe (S t - S s) (C * g s))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    VarLe (S t - S 0) (accumulated θ C B m H) := by
  let a (i : ℕ) := peak g (window (Icc 0 T) i (i + 1))
  let f (r : ℝ) := variation (S r - S 0)
  have hpk (i : ℕ) : IsPeak g (window (Icc 0 T) i (i + 1)) (a i) := by
    apply peak_spec hc.cap
    filter_upwards [hc.bounded] with r hr using fun x => hr x.1
  have hs := hbv 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hbase : ∀ u ∈ Ico ((0 : ℕ) : ℝ) (↑(0 : ℕ) + θ), u ≤ T →
      dist (f u) (f 0) ≤ C * m := by
    simp only [Nat.cast_zero,zero_add]
    intro u hu huT
    exact variation_step (hbv _ ⟨hu.1,huT⟩) hs hs (h0 u (Ico_subset_Icc_self hu) huT)
  have hlocal : ∀ᵐ s : ℝ, 0 ≤ s → ∀ u ∈ Icc s (s + θ), u ≤ T →
      dist (f u) (f s) ≤ C * a ⌊s⌋₊ := by
    filter_upwards [hstep,ae_all_iff.mpr (fun n => (hpk n).upper)] with s hst hpeak
    intro hs0 u hu huT
    have hsT : s ∈ Icc 0 T := ⟨hs0,hu.1.trans huT⟩
    apply variation_step (hbv _ ⟨hs0.trans hu.1,huT⟩) (hbv _ hsT) hs
    exact (hst hsT _ hu huT).weaken (mul_le_mul_of_nonneg_left
      (hpeak _ ⟨hsT,Nat.floor_le hs0,(Nat.lt_floor_add_one s).le⟩) hC)
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hfin := unit_averaging_fin hθ hC (fun i => (hpk i).nonneg) hlocal hbase n t
    (by simp only [Nat.add_zero,Nat.cast_zero,mem_Ico]; exact ⟨ht.1,by linarith⟩) ht.2
  simp only [Nat.add_zero] at hfin
  obtain ⟨hsum,hbound⟩ := hc.sum_peaks
  apply variation_dist_zero (hbv t ht) hs
  exact hfin.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    ((hsum.sum_le_tsum (Finset.range n) (fun i _ => (hpk i).nonneg)).trans hbound)
    (by positivity)) _)

/-- The two comparisons between contact strength and entropy variation
cost only the cubic sound error at the initial and final times. -/
theorem contact_increase {S : ScalarField} {K : ℝ → ℝ} {T err V : ℝ}
    (hbv : ∀ t ∈ Icc 0 T, PeriodBV (S t))
    (h0 : variation (S 0) ≤ K 0 + err)
    (hk : ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ variation (S t) + err)
    (hv : ∀ t ∈ Icc 0 T, VarLe (S t - S 0) V) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ K 0 + (V + 2 * err) := by
  filter_upwards [hk] with t ht
  intro hm
  have hdiff := variation_difference (hbv _ hm)
    (hbv 0 (left_mem_Icc.mpr (hm.1.trans hm.2))) (hv _ hm)
  linarith only [hdiff,h0,ht hm]

def contactFactor (θ C B D : ℝ) :=
  C * D + (⌈1 / θ⌉₊ : ℝ) * C * (4 * B * D + 6 * D) + 2 * D

/-- Proposition 5.1 from the short-step and cluster bounds. Here D is a
common upper constant for the cubic errors and the entropy budget. -/
theorem contact_on_interval {S : ScalarField} {g E K : ℝ → ℝ} {B k D T θ C a δ : ℝ}
    (hc : ClusterControl (Icc 0 T) g E B k (D * a^3) (D * δ^2))
    (hθ : 0 < θ) (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hbv : ∀ t ∈ Icc 0 T, PeriodBV (S t))
    (h0 : ∀ t ∈ Icc 0 θ, t ≤ T → VarLe (S t - S 0) (C * (D * a^3)))
    (hstep : ∀ᵐ s : ℝ, s ∈ Icc 0 T → ∀ t ∈ Icc s (s + θ), t ≤ T →
      VarLe (S t - S s) (C * g s))
    (hinit : variation (S 0) ≤ K 0 + D * a^3)
    (hk : ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ variation (S t) + D * a^3) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ K 0 + contactFactor θ C B D * (δ^2 + a^3) := by
  have hv := variation_on_interval hc hθ hC hbv h0 hstep
  filter_upwards [contact_increase hbv hinit hk hv] with t ht
  intro hm
  refine (ht hm).trans (add_le_add_right ?_ _)
  have hB := hc.coeff
  unfold accumulated contactFactor
  let n : ℝ := ⌈1 / θ⌉₊
  have hn : 0 ≤ n := by unfold n; positivity
  have h₁ : 0 ≤ (C * D + n * C * (6 * D) + 2 * D) * δ^2 := by positivity
  have h₂ : 0 ≤ n * C * (4 * B * D) * a^3 := by positivity
  unfold n at h₁ h₂
  linarith only [h₁,h₂]

end PeriodicEuler
end
end
