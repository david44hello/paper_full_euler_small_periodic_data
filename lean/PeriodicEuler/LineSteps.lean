-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineFanData

@[expose] public section
noncomputable section
open Set Filter
namespace PeriodicEuler
namespace LineFans

set_option autoImplicit false

/-- If the only possible cut in (-1,1) is zero, the profile agrees with
its left trace on (-1,0) and with its value at zero on [0,1). -/
theorem partition_states {p : Profile} {F : Finset ℝ}
    (step : ∀ x y, x ≤ y → (∀ r ∈ F, r ∉ Ioc x y) → p x = p y)
    (sep : ∀ z ∈ F, z ≠ 0 → 1 ≤ |z|) :
    (∀ x ∈ Ioo (-1 : ℝ) 0, p x = Function.leftLim p 0) ∧
    (∀ x ∈ Ico (0 : ℝ) 1, p x = p 0) := by
  have exclude (z : ℝ) (hz : z ∈ F) (hne : z ≠ 0) (hl : -1 < z) (hr : z < 1) : False :=
    (abs_lt.mpr ⟨hl, hr⟩).not_ge (sep z hz hne)
  constructor
  · intro x hx
    symm
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    apply step x y hy.1.le
    intro z hz h
    have neg := h.2.trans_lt hy.2
    exact exclude z hz neg.ne (hx.1.trans h.1) (neg.trans zero_lt_one)
  · intro x hx
    symm
    apply step 0 x hx.1
    intro z hz h
    exact exclude z hz h.1.ne' (neg_one_lt_zero.trans h.1) (h.2.trans_lt hx.2)

/-- The cutoff has a finite right-continuous step partition with the
central cut isolated by one unit on either side, even for equal states. -/
theorem steps_partition (base u v : State) :
    ∃ F : Finset ℝ, (0 : ℝ) ∈ F ∧
      (∀ x y, x ≤ y → (∀ r ∈ F, r ∉ Ioc x y) → cutoff base u v x = cutoff base u v y) ∧
      (∀ z ∈ F, z ≠ 0 → 1 ≤ |z|) ∧
      Function.leftLim (cutoff base u v) 0 = u ∧ cutoff base u v 0 = v := by
  refine ⟨{-1, 0, 1}, by simp, ?_, ?_, ?_, ?_⟩
  · intro x y hxy h
    have same (z : ℝ) (hz : z ∈ ({-1, 0, 1} : Finset ℝ)) : x < z ↔ y < z :=
      ⟨fun hx => lt_of_not_ge fun hy => h z hz ⟨hx, hy⟩, fun hy => hxy.trans_lt hy⟩
    simp only [cutoff, same (-1) (by simp), same 0 (by simp), same 1 (by simp)]
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  · apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_one_lt_zero : (-1 : ℝ) < 0)] with x hx
    simp [cutoff, hx.1.not_gt, hx.2]
  · simp [cutoff]

end LineFans
end PeriodicEuler
end
end
