-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Exhaustion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

variable {G : Gas} {u : Profile} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ}
    {p : Parameters} {a k C D B ρ η₀ : ℝ} {S : ℝ → ℝ}

theorem limit_difference (hu : ∀ t ≥ 0, PeriodBV (U t)) (hS : EntropyLimit U S)
    {r b : ℝ} (hr : 0 ≤ r)
    (h : ∀ t ≥ r, VarLe (field U entropy t - field U entropy r) b) :
    VarLe (field U entropy r - S) b := by
  have hs := (hu _ hr).entropy_profile
  apply variation_dist_zero hs hS.1
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨t,ht,hlim⟩ := ((eventually_ge_atTop r).and (hS.2 ε he)).exists
  have htv := (hu t (hr.trans ht)).entropy_profile
  have h1 := variation_step htv hs hS.1 (h t ht)
  have h2 := variation_step htv hS.1 hS.1 hlim.1
  exact (dist_triangle _ (variation (field U entropy t - S)) _).trans
    (add_le_add ((dist_comm _ _).le.trans h1) h2)

def tailPeak (f : ℝ → ℝ) (s : ℝ) := essSup f (volume.restrict (Ici s))

def shift {α : Type*} (f : ℝ → α) (s : ℝ) (t : ℝ) := f (s+t)

/-- The same cluster construction after restarting the trajectory at a
regular time. The data-size term now uses the oscillation of that slice. -/
def LaterSegments (G : Gas) (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Parameters) (r : ℝ) : Prop :=
  ∀ s a k : ℝ, 0 ≤ s → 0 ≤ a → 0 ≤ k → a + k ≤ r →
    (∀ᵐ t : ℝ, s ≤ t → WaveBounds (fun v => (W v).total) K a k t) →
    ∀ᵐ x : ℝ, s ≤ x → WaveBounds (fun v => (W v).total) K a k x →
      SegmentFamily G (shift U x) (shift W x) (shift K x) p (a+k) a k

theorem variation_after_restart {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (htot : a + k ≤ 1)
    (hsol : EntropySolution G u U)
    (seg : SegmentFamily G (shift U x) (shift W x) (shift K x) p (a+k) a k)
    (hxw : WaveBounds (fun v => (W v).total) K a k x)
    (hw : ∀ᵐ t : ℝ, x ≤ t → WaveBounds (fun v => (W v).total) K a k t)
    (t : ℝ) (ht : x ≤ t) :
    VarLe (field U entropy t - field U entropy x) (p.total * (a+k)^2) := by
  rcases ht.eq_or_lt with heq | hlt
  · subst t
    have hD := zero_le_one.trans p.hD
    have hH := p.hH
    have hc := p.hc
    have hτ := p.hτ
    refine ⟨by unfold Parameters.total contactFactor Parameters.factor; positivity, ?_⟩
    rw [sub_self]
    exact (variation_const (0:ℝ)).le.trans bot_le
  have hT := sub_pos.mpr hlt
  obtain ⟨d⟩ := seg _ hT
  have start : WaveBounds (fun v => (shift W x v).total) (shift K x) a k 0 := by
    simpa [shift,WaveBounds] using hxw
  have bounds : ∀ᵐ y : ℝ, y ∈ Icc 0 (t-x) →
      WaveBounds (fun v => (shift W x v).total) (shift K x) a k y := by
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae hw] with y hy
    exact fun hmem => hy (le_add_of_nonneg_right hmem.1)
  have co := d.control_of_bounds ha hT.le (by
    filter_upwards [bounds] with y hy using fun hmem => (hy hmem).1)
  have vb := variation_on_interval co p.hθ p.hH
    (S := field (shift U x) entropy)
    (fun v hv => (hsol.2 (x+v) (add_nonneg hx hv.1)).1.entropy_profile)
    (fun v hv hv' => (d.shortStep 0 (left_mem_Icc.mpr hT.le) start.1 start.2 v
      (by simpa using hv) hv').weaken (mul_le_mul_of_nonneg_left (cluster_cap p start.1) p.hH))
    (by
      filter_upwards [bounds] with s hs
      exact fun hm => d.shortStep s hm (hs hm).1 (hs hm).2)
    (t-x) (right_mem_Icc.mpr hT.le)
  have htime : field (shift U x) entropy (t-x) = field U entropy t := by
    funext y; simp [field,shift]
  have hzero : field (shift U x) entropy 0 = field U entropy x := by funext y; simp [field,shift]
  rw [htime,hzero] at vb
  apply vb.weaken
  have hD := zero_le_one.trans p.hD
  have hH := p.hH
  have hcube : a^3 ≤ (a+k)^2 := by
    calc
      _ ≤ a^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
      _ ≤ _ := pow_le_pow_left₀ ha (le_add_of_nonneg_right hk) 2
  let n : ℝ := ⌈1 / p.θ⌉₊
  have hmul : 0 ≤ (p.H + n * p.H * 6) * p.D := by unfold n; positivity
  have hh := mul_le_mul_of_nonneg_left hcube hmul
  unfold n at hh
  unfold accumulated Parameters.total contactFactor
  linarith only [hh,mul_nonneg hD (sq_nonneg (a+k))]

end PeriodicEuler
end
end
