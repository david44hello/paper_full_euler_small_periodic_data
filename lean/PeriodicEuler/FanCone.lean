-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cauchy
public import PeriodicEuler.LineHeight

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PeriodicEuler
namespace Cauchy.Elementary
open LineFans

set_option autoImplicit false

/-- On the solver's small ball the elementary fan has the semigroup's
propagation bound. Compare the central cut with each constant pair. -/
theorem exterior {G : Gas} {base : State} {R C : ℝ} {q : Cauchy G base R}
    (fan : q.Elementary) (a : SmallSemigroup G base R) (same : a.S = q.S)
    (seeds : ∀ u ∈ a.dom, LineStart G base q.δ u)
    (hr : 0 < R) (chart : ChartBounds G (closedBall base R) C)
    (valid : ∀ x ∈ closedBall base R, InChart G x) {l r : State}
    (hl : dist l base ≤ (a.solver hr chart valid).smallRadius)
    (hr' : dist r base ≤ (a.solver hr chart valid).smallRadius) :
    (∀ z, z < -a.speed → fan.fan l r z = l) ∧
    (∀ z, a.speed < z → fan.fan l r z = r) := by
  let L := a.solver hr chart valid
  have sub : L.smallRadius ≤ R := by
    have h : L.radius ≤ R := min_le_left _ _
    linarith only [four_mul_smallRadius_le L, L.smallRadius_pos, h]
  let P (u v : State) := a.path (cutoff base u v)
  have model (u v : State) (hu : dist u base ≤ L.smallRadius)
      (hv : dist v base ≤ L.smallRadius) :
      L.line (P u v) ∧ P u v 0 = cutoff base u v ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (-(1/2)) (1/2),
        P u v t x = fan.fan u v (x/t) := by
    have mem := a.mem_of_data chart (cutoff_data L hu hv)
    have run : L.line (P u v) := ⟨_, mem, rfl⟩
    refine ⟨run, a.at_start mem, ?_⟩
    obtain ⟨F, hF, pieces, away, lo, hi⟩ := steps_partition base u v
    have step := fan.consistent _ (seeds _ mem) F hF pieces away
    rw [lo, hi, ← same] at step
    filter_upwards [step, Ioc_mem_nhdsGT zero_lt_one] with t h ht
    have time := Ioc_subset_Icc_self ht
    refine fan_agrees ht.1 (L.right run t time)
      (fan.right u (hu.trans sub) v (hv.trans sub)) ?_
    unfold P
    rw [a.path_eq time]
    exact h
  obtain ⟨run, init, mid⟩ := model l r hl hr'
  obtain ⟨runL, initL, left⟩ := model l l hl hl
  obtain ⟨runR, initR, right⟩ := model r r hr' hr'
  have eqL : EqOn (P l r 0) (P l l 0) (Ioo (-1) 0) := by
    rw [init, initL]
    intro x hx
    simp [cutoff, hx.2]
  have eqR : EqOn (P l r 0) (P r r 0) (Ioo 0 1) := by
    rw [init, initR]
    intro x hx
    simp [cutoff, hx.1.not_gt]
  -- At any fixed similarity coordinate, take a common time so small that
  -- both the observation point and the cone displacement lie in the window.
  have near (w : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), w*t ∈ Ioo (-(1/2)) (1/2) := by
    have tid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have lim : Tendsto (fun t => w*t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tid.const_mul w
    exact lim.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have time : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  rw [← forall_and]
  intro z
  obtain ⟨t, ht, hx, hd, hm, hL, hR⟩ :=
    (time.and ((near z).and ((near L.speed).and (mid.and (left.and right))))).exists
  have read := hm (z*t) hx
  rw [mul_div_cancel_right₀ _ ht.1.ne'] at read
  rw [← read]
  constructor
  · intro hz
    have lt : z < -L.speed := hz
    have inside : z*t ∈ L.cone (-1) 0 t :=
      ⟨by linarith only [hx.1, hd.2], by linarith only [mul_lt_mul_of_pos_right lt ht.1]⟩
    rw [L.line_agree run runL eqL (Ioc_subset_Icc_self ht) inside, hL _ hx]
    exact fan.diagonal l (hl.trans sub) _
  · intro hz
    have lt : L.speed < z := hz
    have inside : z*t ∈ L.cone 0 1 t :=
      ⟨by linarith only [mul_lt_mul_of_pos_right lt ht.1], by linarith only [hx.2, hd.2]⟩
    rw [L.line_agree run runR eqR (Ioc_subset_Icc_self ht) inside, hR _ hx]
    exact fan.diagonal r (hr'.trans sub) _

end Cauchy.Elementary
end PeriodicEuler
end
end
