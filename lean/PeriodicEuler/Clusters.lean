-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Series

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Finset (range sum_range_succ range_zero sum_empty mul_sum)
namespace PeriodicEuler

theorem peak_spec {g : ℝ → ℝ} {I : Set ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hu : ∀ᵐ t : ℝ, t ∈ I → g t ≤ m) : IsPeak g I (peak g I) := by
  let S := {p : ℝ | 0 ≤ p ∧ ∀ᵐ t : ℝ, t ∈ I → g t ≤ p}
  have hS : S.Nonempty := ⟨m, hm, hu⟩
  have hb : BddBelow S := ⟨0, fun _ hp => hp.1⟩
  obtain ⟨u, _, ht, h⟩ := exists_seq_tendsto_sInf hS hb
  refine ⟨le_csInf hS (fun _ hp => hp.1), ?_, fun b h0 hu' => csInf_le hb ⟨h0, hu'⟩⟩
  have hall : ∀ᵐ t : ℝ, ∀ n, t ∈ I → g t ≤ u n :=
    ae_all_iff.mpr fun n => (h n).2
  filter_upwards [hall] with t hu'
  exact fun hi => ge_of_tendsto ht (Eventually.of_forall fun n => hu' n hi)

/-- The time interval may be finite or infinite. The mean entropy E extends
constantly beyond a finite right endpoint. The parameter k is the coefficient
of the neighbouring essential supremum, including the cubic small factor. -/
structure ClusterControl (D : Set ℝ) (g E : ℝ → ℝ) (C k m budget : ℝ) : Prop where
  initial : ∀ ⦃x y : ℝ⦄, y ∈ D → 0 ≤ x → x ≤ y → x ∈ D
  coeff : 0 ≤ C
  small : 0 ≤ k ∧ 6 * k ≤ 1
  cap : 0 ≤ m
  entropy : MonotoneOn E (Ici 0)
  gain : ∀ t : ℝ, 0 ≤ t → E t - E 0 ≤ budget
  bounded : ∀ᵐ t : ℝ, t ∈ D → g t ≤ m
  interior : ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ∈ D → ∃ p : ℝ,
    IsPeak g (window D (t - 1) (t + 1)) p ∧
    g t ≤ C * (E (t + 1) - E t) + k * p

namespace ClusterControl
variable {D : Set ℝ} {g E : ℝ → ℝ} {C k m budget : ℝ} {a : ℕ → ℝ}

theorem neighbours (h : ClusterControl D g E C k m budget)
    (peaks : ∀ i : ℕ, IsPeak g (window D i (i + 1)) (a i))
    {i : ℕ} (hi : 1 ≤ i) (hend : (i : ℝ) + 2 ∈ D) :
    a i ≤ C * (E (i + 2) - E i) + k * (a (i - 1) + a i + a (i + 1)) := by
  have hp := (peaks (i - 1)).nonneg
  have hc := (peaks i).nonneg
  have hn := (peaks (i + 1)).nonneg
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hg := sub_nonneg.mpr (h.entropy (show (i : ℝ) ∈ Ici 0 from by simp)
    (show (i : ℝ) + 2 ∈ Ici 0 from by simp only [mem_Ici]; linarith) (by linarith))
  apply (peaks i).least
  · exact add_nonneg (mul_nonneg h.coeff hg)
      (mul_nonneg h.small.1 (add_nonneg (add_nonneg hp hc) hn))
  filter_upwards [h.interior] with t ht
  rintro ⟨_, hil, hir⟩
  obtain ⟨p, hw, hloc⟩ := ht (by linarith) (h.initial hend (by linarith) (by linarith))
  have hnb : p ≤ a (i - 1) + a i + a (i + 1) := by
    apply hw.least _ (by linarith)
    filter_upwards [(peaks (i - 1)).upper, (peaks i).upper, (peaks (i + 1)).upper]
      with r hprev hcur hnext
    rintro ⟨hr, hrl, hrr⟩
    rcases le_total r i with hri | hri
    · have hsub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi]; simp
      have := hprev ⟨hr, by linarith, by linarith⟩
      linarith
    rcases le_total r ((i : ℝ) + 1) with hri' | hri'
    · have := hcur ⟨hr, hri, hri'⟩
      linarith
    · have hadd : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by simp
      have := hnext ⟨hr, by linarith, by linarith⟩
      linarith
  refine hloc.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ h.coeff)
    (mul_le_mul_of_nonneg_left hnb h.small.1))
  apply sub_le_sub
  · exact h.entropy (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  · exact h.entropy (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)

theorem telescope (h : ClusterControl D g E C k m budget) (n : ℕ) :
    (∑ i ∈ range n, C * (E ((i : ℝ) + 2) - E i)) ≤ 2 * C * budget := by
  have ident : (∑ i ∈ range n, (E ((i : ℝ) + 2) - E i)) =
      E (n + 1) + E n - E 1 - E 0 := by
    induction n with
    | zero => simp
    | succ j ih =>
        rw [sum_range_succ, ih, Nat.cast_succ, show (j : ℝ) + 1 + 1 = j + 2 by ring]
        ring
  rw [← mul_sum, ident, show 2 * C * budget = C * (2 * budget) by ring]
  apply mul_le_mul_of_nonneg_left _ h.coeff
  have h01 := h.entropy (show (0 : ℝ) ∈ Ici 0 by simp)
    (show (1 : ℝ) ∈ Ici 0 by simp) (by norm_num)
  linarith [h.gain (n + 1) (by positivity), h.gain n (by positivity)]

/-- Corollary 4.2, time summation. The hypotheses separate Theorem 4.1
and the entropy and wave bounds from the summation argument. -/
theorem sum (h : ClusterControl D g E C k m budget)
    (peaks : ∀ i : ℕ, IsPeak g (window D i (i + 1)) (a i)) :
    Summable a ∧ (∑' i, a i) ≤ 4 * C * budget + 6 * m := by
  have ha (i : ℕ) := (peaks i).nonneg
  have hcap (i : ℕ) : a i ≤ m := by
    apply (peaks i).least _ h.cap
    filter_upwards [h.bounded] with r hr using fun x => hr x.1
  have hb : 0 ≤ budget := by simpa using h.gain 0 le_rfl
  have hcb := mul_nonneg h.coeff hb
  have hm := h.cap
  have hp (n : ℕ) : (∑ i ∈ range n, a i) ≤ 4 * C * budget + 6 * m := by
    induction n with
    | zero => simp only [range_zero, sum_empty]; linarith
    | succ N ih =>
      by_cases hn : (N : ℝ) ∈ D
      · by_cases hN : 3 ≤ N
        · let e (i : ℕ) := C * (E ((i : ℝ) + 2) - E i)
          have he (i : ℕ) : 0 ≤ e i := by
            apply mul_nonneg h.coeff
            apply sub_nonneg.mpr
            exact h.entropy (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by linarith)
          have hs := tridiagonal a e m k N ha he hm h.small.1 h.small.2 hN
            (hcap 0) (hcap _) (hcap _) (fun i hi hiN =>
              h.neighbours peaks hi (h.initial hn (by positivity)
                (by exact_mod_cast (show i + 2 ≤ N by omega))))
          have ht : (∑ i ∈ range (N + 1), e i) ≤ 2 * C * budget := h.telescope _
          linarith only [hs, ht]
        · rw [sum_range_succ]
          linarith [show (∑ i ∈ range N, a i) ≤ 2 * m from calc
            _ ≤ ∑ _i ∈ range N, m := Finset.sum_le_sum fun i _ => hcap i
            _ = (N : ℝ) * m := by simp
            _ ≤ 2 * m := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show N ≤ 2 by omega)) hm, hcap N]
      · have hz : a N ≤ 0 := by
          apply (peaks N).least _ le_rfl
          exact Eventually.of_forall fun t ht =>
            (hn (h.initial ht.1 (by positivity) ht.2.1)).elim
        rw [sum_range_succ]
        linarith
  have hs := summable_of_sum_range_le ha hp
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hp)⟩

theorem sum_peaks (h : ClusterControl D g E C k m budget) :
    let b := fun i : ℕ => peak g (window D i (i + 1))
    Summable b ∧ (∑' i, b i) ≤ 4 * C * budget + 6 * m := by
  apply h.sum
  intro i
  apply peak_spec h.cap
  filter_upwards [h.bounded] with t ht using fun x => ht x.1

end ClusterControl
end PeriodicEuler
end
end
