-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace EntropySlice

/-- The two terms of the weak integral after integration in space. -/
def weakRate (u v φ : ScalarField) (t : ℝ) :=
  (∫ x in (0:ℝ)..1, weightedTime u φ t x) + ∫ x in (0:ℝ)..1, weightedSpace v φ t x

/-- The time density of the action against a fixed test. -/
def actionRate (u v φ : ScalarField) (t : ℝ) :=
  deriv (pairing u φ) t - weakRate u v φ t

variable {H : ℝ} {u v φ : ScalarField}

/-- Restrict the boxes before swapping the integration order, allowing the cut at zero. -/
private theorem weakRate_on (hu : Box u H) (hv : Box v H) (test : Test φ)
    {r : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) :
    IntervalIntegrable (weakRate u v φ) volume 0 r ∧
      weakIntegral u v φ r = ∫ y in (0:ℝ)..r, weakRate u v φ y := by
  have sub : Icc 0 r ×ˢ Icc (0:ℝ) 1 ⊆ Icc 0 H ×ˢ Icc (0:ℝ) 1 :=
    prod_mono_left (Icc_subset_Icc le_rfl hrH)
  have bu : Box u r := IntegrableOn.mono_set hu sub
  have bv : Box v r := IntegrableOn.mono_set hv sub
  have bt : Box (weightedTime u φ) r := (WeakPeriod.integrableOn_mul_derivs bu test.1).1
  have bx : Box (weightedSpace v φ) r := (WeakPeriod.integrableOn_mul_derivs bv test.1).2
  have it := bt.iterable hr
  have ix := bx.iterable hr
  refine ⟨it.add ix, ?_⟩
  rw [iterated_eq hr bu test]
  exact (intervalIntegral.integral_add it ix).symm

theorem weakRate_integrable (pos : 0 < H) (hu : Box u H) (hv : Box v H) (test : Test φ) :
    IntervalIntegrable (weakRate u v φ) volume 0 H :=
  (weakRate_on hu hv test pos.le le_rfl).1

theorem weakIntegral_eq (pos : 0 < H) (hu : Box u H) (hv : Box v H) (test : Test φ) :
    weakIntegral u v φ H = ∫ r in (0:ℝ)..H, weakRate u v φ r :=
  (weakRate_on hu hv test pos.le le_rfl).2

theorem actionRate_integrable (pos : 0 < H) (hu : Box u H) (hv : Box v H) (test : Test φ)
    (ac : AbsolutelyContinuousOnInterval (pairing u φ) 0 H) :
    IntervalIntegrable (actionRate u v φ) volume 0 H :=
  ac.intervalIntegrable_deriv.sub (weakRate_integrable pos hu hv test)

/-- The action increment on any closed subinterval, including both endpoint traces. -/
theorem action_eq (pos : 0 < H) (hu : Box u H) (hv : Box v H) (test : Test φ)
    (ac : AbsolutelyContinuousOnInterval (pairing u φ) 0 H)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) :
    action u v φ t - action u v φ s = ∫ r in s..t, actionRate u v φ r := by
  have ws := weakRate_on hu hv test hs (hst.trans ht)
  have wt := weakRate_on hu hv test (hs.trans hst) ht
  have iw := ws.1.symm.trans wt.1
  have cut := ac.mono (show uIcc s t ⊆ uIcc 0 H by
    rw [uIcc_of_le hst, uIcc_of_le pos.le]
    exact Icc_subset_Icc hs ht)
  unfold action actionRate
  rw [wt.2, ws.2, ← intervalIntegral.integral_add_adjacent_intervals ws.1 iw,
    intervalIntegral.integral_sub cut.intervalIntegrable_deriv iw, cut.integral_deriv_eq_sub]
  ring

end EntropySlice
end PeriodicEuler
end
end
