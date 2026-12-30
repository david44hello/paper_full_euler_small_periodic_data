-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cauchy

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace Cauchy
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

private theorem translate_seed {δ : ℝ} {u : Profile} (hu : LineStart G base δ u) (r : ℝ) :
    LineStart G base δ (fun x => u (x+r)) := by
  let f : ℝ → ℝ := fun x => x+r
  have hm : Monotone f := (OrderIso.addRight r).monotone
  refine ⟨?_, fun x => hu.2.1 (x+r), ?_, ?_⟩
  · intro x
    have hc : Continuous f := continuous_id.add continuous_const
    exact (hu.1 (f x)).comp hc.continuousWithinAt (fun _ hy => hm hy)
  · exact (eVariationOn.comp_le_of_monotoneOn (conservedProfile G u) f
      (hm.monotoneOn univ) (fun _ _ => mem_univ _)).trans hu.2.2.1
  · obtain ⟨l, b, hlb, tail⟩ := hu.2.2.2
    refine ⟨l-r, b-r, sub_le_sub_right hlb r, fun x hx => tail (x+r) ?_⟩
    exact fun h => hx ⟨sub_le_iff_le_add.mpr h.1, le_sub_iff_add_le.mpr h.2⟩

/-- All nonnegative time slices from sufficiently small seeds form an invariant
domain. The variation estimate is applied once, from each original seed. -/
theorem invariant_domain (a : Cauchy G base R) (hr : 0 < R)
    (chart : ChartBounds G (closedBall base R) C) :
    ∃ (δ : ℝ) (dom : Set Profile), 0 < δ ∧
      (∀ u, LineStart G base δ u → u ∈ dom) ∧
      (∀ u ∈ dom, LineStart G base a.δ u) ∧
      (∀ u ∈ dom, ∀ t ≥ 0, a.S u t ∈ dom) ∧
      (∀ u ∈ dom, ∀ r : ℝ, (fun x => u (x+r)) ∈ dom) := by
  have hM : 0 < a.M := zero_lt_one.trans_le a.one
  let δ := min R (min a.δ (a.δ / C) / a.M)
  have hδ : 0 < δ := lt_min hr (div_pos (lt_min a.radius (div_pos a.radius chart.positive)) hM)
  have bound : a.M * δ ≤ min a.δ (a.δ / C) := (le_div_iff₀' hM).mp (min_le_right _ _)
  have tv_le : a.M * δ ≤ a.δ := bound.trans (min_le_left _ _)
  have state_le : C * (a.M * δ) ≤ a.δ :=
    (le_div_iff₀' chart.positive).mp (bound.trans (min_le_right _ _))
  have small : δ ≤ a.δ := (le_mul_of_one_le_left hδ.le a.one).trans tv_le
  have seed {u : Profile} (hu : LineStart G base δ u) : LineStart G base a.δ u :=
    ⟨hu.1, fun x => (hu.2.1 x).trans small,
      hu.2.2.1.trans (ENNReal.ofReal_le_ofReal small), hu.2.2.2⟩
  have slice {u : Profile} (hu : LineStart G base δ u) {s : ℝ} (hs : 0 ≤ s) :
      LineStart G base a.δ (a.S u s) := by
    have tv : eVariationOn (conservedProfile G (a.S u s)) univ ≤ ENNReal.ofReal (a.M * δ) := by
      rw [ENNReal.ofReal_mul hM.le]
      exact (a.tv u (seed hu) s hs).trans (mul_le_mul_right hu.2.2.1 _)
    have tails := a.tails u (seed hu) s hs
    refine ⟨a.right u (seed hu) s hs, ?_, tv.trans (ENNReal.ofReal_le_ofReal tv_le), tails⟩
    have variation := (chart.var_backward (a.range u (seed hu) s hs) tv).trans
      (ENNReal.ofReal_le_ofReal state_le)
    obtain ⟨l, b, _, tail⟩ := tails
    have far := tail (b+1) (fun h => (lt_add_one b).not_ge h.2)
    intro x
    have dist_le := (edist_le_ofReal a.radius.le).mp
      ((eVariationOn.edist_le (a.S u s) (mem_univ x) (mem_univ (b+1))).trans variation)
    rwa [far] at dist_le
  let dom : Set Profile := {v | ∃ u, LineStart G base δ u ∧ ∃ s ≥ 0, a.S u s = v}
  refine ⟨δ, dom, hδ, ?_, ?_, ?_, ?_⟩
  · exact fun u hu => ⟨u, hu, 0, le_rfl, a.initial u (seed hu)⟩
  · rintro _ ⟨u, hu, s, hs, rfl⟩
    exact slice hu hs
  · rintro _ ⟨u, hu, s, hs, rfl⟩ t ht
    exact ⟨u, hu, s+t, add_nonneg hs ht, (a.compose u (seed hu) s t hs ht (slice hu hs)).symm⟩
  · rintro _ ⟨u, hu, s, hs, rfl⟩ r
    exact ⟨_, translate_seed hu r, s, hs, a.shift u (seed hu) r s hs⟩

end Cauchy
end PeriodicEuler
end
end
