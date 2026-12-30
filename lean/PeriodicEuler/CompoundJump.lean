-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasSolver
public import PeriodicEuler.FrozenFront
public import PeriodicEuler.LiftMass
public import PeriodicEuler.Jump

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace PeriodicEuler

/-! # Both acoustic strengths at compound jumps

The two velocity strengths can cancel. Control the absolute increments of
velocity and pressure together on ordinary slices, transfer this bound to
both traces at every later time, then invert the two jump equations. -/

variable {G : Gas} {base : State} {F : RiemannSolver} {U : Flow}

/-- The pressure increment uses the signed derivative on (x,y]. Its
variation on the projected closed arc is controlled by both wave masses. -/
theorem RiemannSolver.OnProfile.pressure_charge {u : Profile} {B D J : ℝ}
    (h : F.OnProfile u B D) (speed : ∀ x, F.speed (u x) ≤ J)
    (jumps : F.PressureJumps u J) {x y : ℝ} (hxy : x ≤ y) (hlen : y - x ≤ 1) :
    |pressure (u y) - pressure (u x)| ≤ J *
      (WaveMass.amount h.waves.w (closedArc x y hlen) +
       WaveMass.amount h.waves.z (closedArc x y hlen)) := by
  have hp := Acoustic.abs_le_amount (Acoustic.dp h.bv) hlen
  rw [Acoustic.dp, Acoustic.derivative_arc _ hxy hlen] at hp
  exact hp.trans (h.pressure_mass_on speed jumps (closedArc x y hlen).measurable)

namespace CompoundJump

private def increment (l r : State) : ℝ :=
  |velocity r - velocity l| + |pressure r - pressure l|

private theorem increment_le (box : MeasuredBox F base) {t : ℝ} (bv : PeriodBV (U t))
    (inside : ∀ x, U t x ∈ closedBall base box.radius)
    {x y : ℝ} (hxy : x ≤ y) (hlen : y - x ≤ 1) :
    increment (U t x) (U t y) ≤ (1 + box.J) *
      (WaveMass.amount (F.W U t).w (closedArc x y hlen) +
       WaveMass.amount (F.W U t).z (closedArc x y hlen)) := by
  have h := box.solver.onProfile box.nonneg bv inside
  obtain ⟨c, hc, lower⟩ := h.positive
  have speed (z : ℝ) : F.speed (U t z) ≤ box.J :=
    (inv_le_inv₀ (zero_lt_one.trans_le box.one) (hc.trans_le (lower z))).mp
      (box.solver.lower _ (inside z))
  have jumps : F.PressureJumps (U t) box.J := fun z _ =>
    box.solver.pressure _ (SolverEstimates.traces box.solver.closed bv inside z) _ (inside z)
  have hv := h.acoustic.charge hxy hlen
  rw [dist_comm, Real.dist_eq] at hv
  rw [h.W_eq, add_mul, one_mul]
  exact add_le_add hv (h.pressure_charge speed jumps hxy hlen)

private theorem sound_le (box : MeasuredBox F base) {l r : State}
    (hl : l ∈ closedBall base box.radius) (hr : r ∈ closedBall base box.radius) :
    |F.β l r| + |F.α l r| ≤ max 1 box.slope * increment l r := by
  obtain ⟨a, b, ha, hb, sep, hp⟩ := box.separated l hl r hr
  have hv : F.β l r + F.α l r = velocity r - velocity l :=
    sub_add_sub_cancel _ _ _
  exact Acoustic.sound_jump_le (le_max_left _ _) hv hp ha hb
    (sep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg ha hb)))

private theorem tendsto_increment {l r : ℕ → State} {a b : State}
    (hl : Tendsto l atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝 b)) :
    Tendsto (fun n => increment (l n) (r n)) atTop (𝓝 (increment a b)) := by
  have hv : Continuous velocity := continuous_fst
  have hp : Continuous pressure := continuous_fst.comp continuous_snd
  exact (((hv.tendsto _).comp hr).sub ((hv.tendsto _).comp hl)).abs.add
    (((hp.tendsto _).comp hr).sub ((hp.tendsto _).comp hl)).abs

/-- The same spatial points can be used for both components along the
subsequence obtained by right L¹ continuity. -/
private theorem trace_le (bv : ∀ t > 0, PeriodBV (U t)) (hc : RightL1 U)
    {ε d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (h : ∀ᵐ r : ℝ, t ≤ r → ∀ y z : ℝ, y < z → z - y ≤ d →
      increment (U r y) (U r z) ≤ ε) (x : ℝ) :
    increment (Function.leftLim (U t) x) (U t x) ≤ ε := by
  have ho : ∃ᶠ r in 𝓝[>] t, 0 < r ∧ ∀ y z : ℝ, y < z → z - y ≤ d →
      increment (U r y) (U r z) ≤ ε := by
    rw [(nhdsGT_basis t).frequently_iff]
    intro s hs
    obtain ⟨r, hr, good⟩ := exists_good_time hs h
    exact ⟨r, hr, ht.trans hr.1, good hr.1.le⟩
  obtain ⟨s, hs, good⟩ := exists_seq_forall_of_frequently ho
  have hm := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hc t ht.le)
  obtain ⟨φ, _, hφ⟩ := (hm.comp hs).exists_seq_tendsto_ae
  have hae := ae_tendsto_of_periodic_Icc (F := fun n => U (s (φ n)))
    (Eventually.of_forall fun n => (bv _ (good (φ n)).1).1) (bv _ ht).1 hφ
  obtain ⟨l, hl, hpl⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ y in 𝓝[<] x, Tendsto (fun n => U (s (φ n)) y) atTop (𝓝 (U t y)) from by
      rw [(nhdsLT_basis x).frequently_iff]
      exact fun _ hy => exists_good_time hy hae)
  obtain ⟨r, hr, hpr⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ z in 𝓝[>] x, Tendsto (fun n => U (s (φ n)) z) atTop (𝓝 (U t z)) from by
      rw [(nhdsGT_basis x).frequently_iff]
      exact fun _ hz => exists_good_time hz hae)
  have left := (Acoustic.tendsto_left (bv _ ht) x).comp hl
  have right := (((bv _ ht).2.1 x).tendsto.mono_left
    (nhdsWithin_mono x Ioi_subset_Ici_self)).comp hr
  have gap : Tendsto (fun n => r n - l n) atTop (𝓝 0) := by
    simpa using (hr.mono_right nhdsWithin_le_nhds).sub (hl.mono_right nhdsWithin_le_nhds)
  apply le_of_tendsto (tendsto_increment left right)
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hl,
    eventually_mem_of_tendsto_nhdsWithin hr, gap.eventually_lt_const hd] with n h₁ h₂ h₃
  apply le_of_tendsto (tendsto_increment (hpl n) (hpr n))
  exact Eventually.of_forall fun k =>
    (good (φ k)).2 _ _ (lt_trans (show l n < x from h₁) h₂) h₃.le

/-- Small unit-window peaks give one length scale for both families,
uniform over all arcs and almost every time on a common tail. -/
private theorem small_arcs {W : ℝ → Waves} {E : ℝ → ℝ} {B C k M H : ℝ}
    (h : ClusterControl (Ici 0) (clusterSize W B) E C k M H) {b : ℝ} (hb : 0 < b) :
    ∃ d > 0, ∀ᶠ t : ℝ in atTop, ∀ᵐ r : ℝ, t ≤ r → ∀ j : Arc, j.length ≤ d →
      WaveMass.amount (W r).w j + WaveMass.amount (W r).z j ≤ b := by
  have upper (i : ℕ) := (peak_spec (I := window (Ici 0) i (i + 1)) (g := clusterSize W B)
    h.cap (by filter_upwards [h.bounded] with r hr using fun hmem => hr hmem.1)).upper
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.sum_peaks.1.tendsto_atTop_zero.eventually_lt_const (pow_pos (half_pos hb) 3))
  refine ⟨(b / 2) / (|B| + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
  filter_upwards [ae_all_iff.mpr upper] with r hr
  intro htr j hj
  have hr₀ := (Nat.cast_nonneg N).trans (ht.trans htr)
  have hsize := (hr ⌊r⌋₊ ⟨hr₀, Nat.floor_le hr₀, (Nat.lt_floor_add_one r).le⟩).trans
    (hN _ (Nat.le_floor (ht.trans htr))).le
  have hlen : B * j.length ≤ b / 2 := by
    have h1 := (le_div_iff₀ (show 0 < |B| + 1 by positivity)).mp hj
    exact (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
      (show 0 ≤ j.length from measureReal_nonneg)).trans (by rwa [mul_comm])
  have hw := ((le_add_of_nonneg_right (concentration_bounds (W r).z B).1 :
    concentration (W r).w B ≤ clusterSize W B r)).trans hsize
  have hz := ((le_add_of_nonneg_left (concentration_bounds (W r).w B).1 :
    concentration (W r).z B ≤ clusterSize W B r)).trans hsize
  exact (add_le_add (amount_small (half_pos hb).le hw hlen)
    (amount_small (half_pos hb).le hz hlen)).trans_eq (add_halves b)

end CompoundJump

open CompoundJump in
/-- Theorem 5.5(ii) for the full Riemann problem. Both acoustic strengths
decay uniformly, including compound jumps at exceptional times and jumps
at the period seam. No control of the entropy jump is required. -/
theorem GasSolver.compound_jump_decay (m : GasSolver G base)
    (bv : ∀ t > 0, PeriodBV (U t))
    (inside : ∀ t > 0, ∀ x, U t x ∈ closedBall base m.frozenBox.radius)
    (hc : RightL1 U) {E : ℝ → ℝ} {B C k M H : ℝ}
    (h : ClusterControl (Ici 0) (clusterSize (m.F.W U) B) E C k M H) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ x : ℝ,
      |m.F.β (Function.leftLim (U t) x) (U t x)| +
      |m.F.α (Function.leftLim (U t) x) (U t x)| ≤ ε := by
  intro ε hε
  have range_box (t : ℝ) (ht : 0 < t) (x : ℝ) : U t x ∈ closedBall base m.box.radius :=
    closedBall_subset_closedBall m.inside (m.frozenBox.subset (inside t ht x))
  have hL : 0 < max 1 m.box.slope := zero_lt_one.trans_le (le_max_left _ _)
  have hJ : 0 < 1 + m.box.J := add_pos zero_lt_one (zero_lt_one.trans_le m.box.one)
  obtain ⟨d, hd, tail⟩ := small_arcs h (div_pos (div_pos hε hL) hJ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), tail] with t ht htail
  intro x
  have left := SolverEstimates.traces isClosed_closedBall (bv t ht) (range_box t ht) x
  refine (sound_le m.box left (range_box t ht x)).trans
    ((mul_le_mul_of_nonneg_left (trace_le bv hc (lt_min zero_lt_one hd) ht ?_ x) hL.le).trans_eq
      (mul_div_cancel₀ ε hL.ne'))
  filter_upwards [htail] with r hr
  intro htr y z hyz hlen
  have hr₀ := ht.trans_le htr
  have h1 := hlen.trans (min_le_left _ _)
  have hj : (closedArc y z h1).length = z - y := Real.volume_real_Icc_of_le hyz.le
  exact (increment_le m.box (bv r hr₀) (range_box r hr₀) hyz.le h1).trans
    ((mul_le_mul_of_nonneg_left (hr htr _ (hj.trans_le (hlen.trans (min_le_right _ _))))
      hJ.le).trans_eq (mul_div_cancel₀ _ hJ.ne'))

end PeriodicEuler
end
end
