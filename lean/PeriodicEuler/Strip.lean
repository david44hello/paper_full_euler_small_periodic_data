-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

set_option autoImplicit false

/-- Inputs to the one-strip argument in Lemma 3.6. The oscillation bound (L1)
and the error in the width evolution (L4) are uniform on the closed interval.
Only the product occurring in the integral needs to be integrable. -/
structure StripControl (D n θ : ℝ → ℝ) (t₀ t₁ Dstar c C S E κ : ℝ) : Prop where
  time : t₀ ≤ t₁
  nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ D t
  sup : IsLUB (D '' Icc t₀ t₁) Dstar
  c_pos : 0 < c
  theta : ∀ t ∈ Icc t₀ t₁, c ≤ θ t ∧ θ t ≤ C
  source : 0 ≤ S
  error : 0 ≤ E
  small : 0 ≤ κ ∧ κ ≤ 1 / 2
  absorb : 4 * κ * C ≤ c
  integrable : IntervalIntegrable (fun r => θ r * n r) volume t₀ t₁
  osc : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, |n s - n t| ≤ S
  evolution : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, s < t →
    |D t - D s - (∫ r in s..t, θ r * n r)| ≤ κ * Dstar + E

variable {D n θ : ℝ → ℝ} {t₀ t₁ Dstar c C S E κ : ℝ}

namespace StripControl

private theorem star_nonneg (h : StripControl D n θ t₀ t₁ Dstar c C S E κ) : 0 ≤ Dstar :=
  (h.nonneg t₀ (left_mem_Icc.mpr h.time)).trans
    (h.sup.1 ⟨t₀, left_mem_Icc.mpr h.time, rfl⟩)

private theorem evolution_le (h : StripControl D n θ t₀ t₁ Dstar c C S E κ)
    {s t : ℝ} (hs : s ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁) (hst : s ≤ t) :
    |D t - D s - (∫ r in s..t, θ r * n r)| ≤ κ * Dstar + E := by
  rcases hst.eq_or_lt with rfl | hlt
  · simpa using add_nonneg (mul_nonneg h.small.1 h.star_nonneg) h.error
  exact h.evolution s hs t ht hlt

private theorem integral_abs_le (h : StripControl D n θ t₀ t₁ Dstar c C S E κ)
    {x s t : ℝ} (hx : x ∈ Icc t₀ t₁) (hs : s ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁)
    (hst : s ≤ t) :
    |∫ r in s..t, θ r * n r| ≤ C * (t₁ - t₀) * (|n x| + S) := by
  have sub : Icc s t ⊆ Icc t₀ t₁ := Icc_subset_Icc hs.1 ht.2
  have hi : IntervalIntegrable (fun r => θ r * n r) volume s t :=
    h.integrable.mono_set (by rwa [uIcc_of_le hst, uIcc_of_le h.time])
  have hC := h.c_pos.le.trans ((h.theta x hx).1.trans (h.theta x hx).2)
  calc
    _ ≤ ∫ r in s..t, |θ r * n r| := intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ _ in s..t, C * (|n x| + S) := by
      apply intervalIntegral.integral_mono_on hst hi.abs intervalIntegrable_const
      intro r hr
      obtain ⟨hl, hu⟩ := h.theta r (sub hr)
      rw [abs_mul, abs_of_nonneg (h.c_pos.le.trans hl)]
      refine mul_le_mul hu ?_ (abs_nonneg _) hC
      linarith only [abs_sub_abs_le_abs_sub (n r) (n x), h.osc r (sub hr) x hx]
    _ = (t - s) * (C * (|n x| + S)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (t₁ - t₀) * (C * (|n x| + S)) :=
      mul_le_mul_of_nonneg_right (sub_le_sub ht.2 hs.1)
        (mul_nonneg hC (add_nonneg (abs_nonneg _) h.source))
    _ = _ := by ring

/-- (L2) holds with any reference point of the strip, including both endpoints. -/
theorem width (h : StripControl D n θ t₀ t₁ Dstar c C S E κ)
    {x : ℝ} (hx : x ∈ Icc t₀ t₁) :
    Dstar ≤ 2 * (D x + C * (t₁ - t₀) * (|n x| + S) + E) := by
  have diff (s t : ℝ) (hs : s ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁) (hst : s ≤ t) :
      |D t - D s| ≤ C * (t₁ - t₀) * (|n x| + S) + (κ * Dstar + E) := by
    linarith only [abs_sub_abs_le_abs_sub (D t - D s) (∫ r in s..t, θ r * n r),
      h.evolution_le hs ht hst, h.integral_abs_le hx hs ht hst]
  have bound : Dstar ≤ D x + C * (t₁ - t₀) * (|n x| + S) + (κ * Dstar + E) := by
    apply h.sup.2
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total x t with hxt | htx
    · linarith only [(abs_le.mp (diff x t hx ht hxt)).2]
    · linarith only [(abs_le.mp (diff t x ht hx htx)).1]
  linarith only [bound, mul_le_mul_of_nonneg_right h.small.2 h.star_nonneg]

-- Apply this comparison to n at the right endpoint and to -n at the left.
private theorem integral_lower (h : StripControl D n θ t₀ t₁ Dstar c C S E κ)
    {f : ℝ → ℝ} {v : ℝ} (hi : IntervalIntegrable (fun r => θ r * f r) volume t₀ t₁)
    (hv : S ≤ v) (hf : ∀ r ∈ Icc t₀ t₁, v - f r ≤ S) :
    c * (t₁ - t₀) * (v - S) ≤ ∫ r in t₀..t₁, θ r * f r := by
  calc
    _ = ∫ _ in t₀..t₁, c * (v - S) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on h.time intervalIntegrable_const hi
      intro r hr
      have hl := (h.theta r hr).1
      exact mul_le_mul hl (by linarith only [hf r hr]) (sub_nonneg.mpr hv) (h.c_pos.le.trans hl)

-- Once v exceeds the oscillation, absorb the part of κ Dstar proportional to a v.
private theorem endpoint_algebra {a d v : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hc : 0 < c) (hS : 0 ≤ S) (hE : 0 ≤ E) (hκ : 0 ≤ κ ∧ κ ≤ 1 / 2)
    (hsmall : 4 * κ * C ≤ c) (hw : Dstar ≤ 2 * (d + C * a * (|v| + S) + E))
    (hl : S ≤ v → c * a * (v - S) ≤ d + κ * Dstar + E) :
    a * v ≤ 4 / c * (d + E) + 3 * a * S := by
  rcases le_total v S with hv | hv
  · have h0 : 0 ≤ 4 / c * (d + E) := by positivity
    linarith only [h0, mul_le_mul_of_nonneg_left hv ha, mul_nonneg ha hS]
  have hpos := hS.trans hv
  rw [abs_of_nonneg hpos] at hw
  have hD := mul_le_mul_of_nonneg_left hw hκ.1
  have he := mul_le_mul_of_nonneg_right hκ.2 (add_nonneg hd hE)
  have hn := mul_le_mul_of_nonneg_right hsmall (mul_nonneg ha (add_nonneg hpos hS))
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hl hv, hD, he, hn]

end StripControl

/-- T4, right endpoint of the composite strip, (L2) and (L3) of Lemma 3.6. -/
theorem oneStrip_right (h : StripControl D n θ t₀ t₁ Dstar c C S E κ) :
    Dstar ≤ 2 * (D t₁ + C * (t₁ - t₀) * (|n t₁| + S) + E) ∧
    (t₁ - t₀) * n t₁ ≤ 4 / c * (D t₁ + E) + 3 * (t₁ - t₀) * S := by
  have h₀ := left_mem_Icc.mpr h.time
  have h₁ := right_mem_Icc.mpr h.time
  have hw := h.width h₁
  refine ⟨hw, StripControl.endpoint_algebra (sub_nonneg.mpr h.time) (h.nonneg t₁ h₁)
    h.c_pos h.source h.error h.small h.absorb hw ?_⟩
  intro hv
  have hl := h.integral_lower h.integrable hv fun r hr => (abs_le.mp (h.osc t₁ h₁ r hr)).2
  linarith only [hl, (abs_le.mp (h.evolution_le h₀ h₁ h.time)).1, h.nonneg t₀ h₀]

/-- T4, left endpoint of the composite strip, with the sign of n reversed. -/
theorem oneStrip_left (h : StripControl D n θ t₀ t₁ Dstar c C S E κ) :
    Dstar ≤ 2 * (D t₀ + C * (t₁ - t₀) * (|n t₀| + S) + E) ∧
    (t₁ - t₀) * (-n t₀) ≤ 4 / c * (D t₀ + E) + 3 * (t₁ - t₀) * S := by
  have h₀ := left_mem_Icc.mpr h.time
  have h₁ := right_mem_Icc.mpr h.time
  have hw := h.width h₀
  refine ⟨hw, StripControl.endpoint_algebra (sub_nonneg.mpr h.time) (h.nonneg t₀ h₀)
    h.c_pos h.source h.error h.small h.absorb (by simpa only [abs_neg] using hw) ?_⟩
  intro hv
  have hi : IntervalIntegrable (fun r => θ r * (-n r)) volume t₀ t₁ := by
    simp only [mul_neg]
    exact h.integrable.neg
  have hl := h.integral_lower (f := fun r => -n r) hi hv fun r hr => by
    linarith only [(abs_le.mp (h.osc r hr t₀ h₀)).2]
  simp only [mul_neg, intervalIntegral.integral_neg] at hl
  linarith only [hl, (abs_le.mp (h.evolution_le h₀ h₁ h.time)).2, h.nonneg t₁ h₁]

end PeriodicEuler
end
end
