-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Family

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

namespace FiniteStrips
def accuracyAt (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
end FiniteStrips

open FiniteStrips

theorem FiniteStrips.accuracy_filter :
    (∀ x ∈ range accuracyAt, 0 < x) ∧
    (∀ b > 0, ∃ x ∈ range accuracyAt, x < b) ∧
    Function.Injective accuracyAt ∧
    Tendsto (Function.invFun accuracyAt) (𝓝[range accuracyAt] 0) atTop := by
  have hpos : ∀ n : ℕ, 0 < accuracyAt n := by
    intro n
    unfold accuracyAt
    positivity
  have hanti : StrictAnti accuracyAt := by
    intro m n hmn
    unfold accuracyAt
    apply one_div_lt_one_div_of_lt (by positivity)
    have hcast : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hlim : Tendsto accuracyAt atTop (𝓝 0) := by
    unfold accuracyAt
    apply tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, ?_, hanti.injective, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hpos n
  · intro b hb
    have hs : ∀ᶠ n in atTop, accuracyAt n ∈ Iio b :=
      hlim.eventually (Iio_mem_nhds hb)
    obtain ⟨n, hn⟩ := hs.exists
    exact ⟨accuracyAt n, ⟨n, rfl⟩, hn⟩
  · refine tendsto_atTop.2 ?_
    intro N
    change {e | N ≤ Function.invFun accuracyAt e} ∈ 𝓝[range accuracyAt] (0 : ℝ)
    refine mem_nhdsWithin.mpr ⟨Iio (accuracyAt N), isOpen_Iio, hpos N, ?_⟩
    rintro _ ⟨he, ⟨n, rfl⟩⟩
    change accuracyAt n < accuracyAt N at he
    change N ≤ Function.invFun accuracyAt (accuracyAt n)
    rw [Function.leftInverse_invFun hanti.injective n]
    apply le_of_not_gt
    intro hn
    exact (not_lt_of_ge (hanti hn).le) he

end PeriodicEuler
end
end
