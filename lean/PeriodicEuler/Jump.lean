-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Waves
public import PeriodicEuler.Trace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

def closedArc (x y : ℝ) (h : y - x ≤ 1) : Arc where
  lift := Icc x y
  connected := ordConnected_Icc
  short := fun _ hu _ hv => (sub_le_sub hu.2 hv.1).trans h
  measurable := (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).measurableSet

/-- On ordinary time slices velocity increments are paid for by the
two acoustic wave measures. Contacts contribute zero. -/
def VelocityCharge (U : Flow) (W : ℝ → Waves) : Prop :=
  ∀ᵐ t : ℝ, 0 ≤ t → ∀ x y : ℝ, x < y → ∀ h : y - x ≤ 1,
    dist (field U velocity t x) (field U velocity t y) ≤
      WaveMass.amount (W t).w (closedArc x y h) + WaveMass.amount (W t).z (closedArc x y h)

theorem amount_small {μ : WaveMass} {B b : ℝ} (hb : 0 ≤ b)
    (hc : concentration μ B ≤ b^3) {j : Arc} (hj : B * j.length ≤ b) :
    WaveMass.amount μ j ≤ b := by
  by_cases hd : B * j.length ≤ WaveMass.amount μ j
  · have h : WaveMass.amount μ j ^ 3 ≤ concentration μ B := by
      simpa [concentration] using sum_cubes_le_cubeConcentration (I := Arc.carrier) (s := {j})
        (d := Arc.length) (x := WaveMass.amount μ) (B := B) (M := WaveMass.size μ)
        (fun _ => measureReal_nonneg)
        (fun _ h => sum_measureReal_le_measureReal_univ (fun i _ => i.measurable) h)
        (by simp) (by simpa)
    exact le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) hb (h.trans hc)
  exact (le_of_not_ge hd).trans hj

theorem PeriodBV.velocity_left {u : Profile} (hu : PeriodBV u) (x : ℝ) :
    Tendsto (velocity ∘ u) (𝓝[<] x) (𝓝 (Function.leftLim (velocity ∘ u) x)) := by
  let k : ℤ := ⌈x⌉ - 1
  have hy₀ : 0 < x - k := by
    unfold k; push_cast; linarith [Int.ceil_lt_add_one x]
  have hy₁ : x - k ≤ 1 := by
    unfold k; push_cast; linarith [Int.le_ceil x]
  obtain ⟨v,hv⟩ := hu.2.2.exists_tendsto_left (x-k)
  have hshift : Tendsto (fun r : ℝ => r - k) (𝓝[<] x)
      (𝓝[Icc 0 1 ∩ Iio (x - (k : ℝ))] (x - k)) := by
    have ht : Tendsto (fun r : ℝ => r - k) (𝓝[<] x) (𝓝 (x-k)) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds hy₀), self_mem_nhdsWithin] with r hr hrx
    have hlt := sub_lt_sub_right (show r < x from hrx) (k:ℝ)
    exact ⟨⟨hr.le,hlt.le.trans hy₁⟩,hlt⟩
  have hv' : Tendsto u (𝓝[<] x) (𝓝 v) := by
    refine (hv.comp hshift).congr' (Eventually.of_forall fun r => ?_)
    simpa only [Function.comp_apply,mul_one] using hu.1.sub_int_mul_eq (x := r) k
  have ht : Tendsto (velocity ∘ u) (𝓝[<] x) (𝓝 (velocity v)) :=
    (continuous_fst.tendsto _).comp hv'
  rw [leftLim_eq_of_tendsto ht]
  exact ht

private theorem side_sequences {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ, p x) (x : ℝ) :
    (∃ l : ℕ → ℝ, Tendsto l atTop (𝓝[<] x) ∧ ∀ n, p (l n)) ∧
    (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] x) ∧ ∀ n, p (r n)) := by
  constructor
  · apply exists_seq_forall_of_frequently
    rw [(nhdsLT_basis x).frequently_iff]
    intro y hy
    exact exists_good_time hy hp
  · apply exists_seq_forall_of_frequently
    rw [(nhdsGT_basis x).frequently_iff]
    intro y hy
    exact exists_good_time hy hp

/-- Values on a full-measure set of spatial points determine both traces. -/
theorem jump_le_of_modulus {u : Profile} (hu : PeriodBV u) {ε d : ℝ} (hd : 0 < d)
    {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ, p x)
    (h : ∀ y z, p y → p z → y < z → z-y ≤ d →
      dist (velocity (u y)) (velocity (u z)) ≤ ε) (x : ℝ) :
    Function.leftLim (velocity ∘ u) x - velocity (u x) ≤ ε := by
  obtain ⟨⟨l,hl,hpl⟩,r,hr,hpr⟩ := side_sequences hp x
  have left := (hu.velocity_left x).comp hl
  have right : Tendsto (fun n => velocity (u (r n))) atTop (𝓝 (velocity (u x))) :=
    (continuous_fst.tendsto _).comp (((hu.2.1 x).tendsto.mono_left
      (nhdsWithin_mono x Ioi_subset_Ici_self)).comp hr)
  have ht : Tendsto (fun n => r n - l n) atTop (𝓝 0) := by
    simpa using (hr.mono_right nhdsWithin_le_nhds).sub (hl.mono_right nhdsWithin_le_nhds)
  apply le_of_tendsto (left.sub right)
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hl,
    eventually_mem_of_tendsto_nhdsWithin hr,ht.eventually_lt_const hd] with n h₁ h₂ h₃
  have hi := h _ _ (hpl n) (hpr n) (lt_trans (show l n < x from h₁) h₂) h₃.le
  rw [Real.dist_eq] at hi
  exact (le_abs_self _).trans hi

/-- Uniform control on ordinary time slices transfers to the jumps of
every later trace, including an exceptional time. -/
theorem jump_le_of_ae_modulus {U : Flow} (hbv : ∀ t ≥ 0, PeriodBV (U t)) (hc : RightL1 U)
    {ε d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (h : ∀ᵐ r : ℝ, t ≤ r → ∀ y z : ℝ, y < z → z-y ≤ d →
      dist (field U velocity r y) (field U velocity r z) ≤ ε)
    (x : ℝ) : Function.leftLim (field U velocity t) x - field U velocity t x ≤ ε := by
  have ho : ∃ᶠ r in 𝓝[>] t, 0 ≤ r ∧ ∀ y z : ℝ, y < z → z-y ≤ d →
      dist (field U velocity r y) (field U velocity r z) ≤ ε := by
    rw [(nhdsGT_basis t).frequently_iff]
    intro s hs
    obtain ⟨r,hr,hgood⟩ := exists_good_time hs h
    exact ⟨r,hr,ht.trans hr.1.le,hgood hr.1.le⟩
  obtain ⟨s,hs,hgood⟩ := exists_seq_forall_of_frequently ho
  have hm := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hc t ht)
  obtain ⟨φ, _, hφ⟩ := (hm.comp hs).exists_seq_tendsto_ae
  have hae := ae_tendsto_of_periodic_Icc (F := fun n => U (s (φ n)))
    (Eventually.of_forall fun n => (hbv _ (hgood (φ n)).1).1) (hbv _ ht).1 hφ
  apply jump_le_of_modulus (hbv _ ht) hd hae _ x
  intro y z hy hz hyz hlen
  apply le_of_tendsto (((continuous_fst.tendsto _).comp hy).dist
    ((continuous_fst.tendsto _).comp hz))
  exact Eventually.of_forall fun n => (hgood (φ n)).2 y z hyz hlen

/-- A direct route to Theorem 5.5(ii) without selecting strips at
exceptional times. The velocity comparison is on ordinary slices only. -/
theorem shock_of_clusters {U : Flow} {W : ℝ → Waves} {B : ℝ}
    (hbv : ∀ t ≥ 0, PeriodBV (U t)) (hc : RightL1 U) (hv : VelocityCharge U W)
    (hpeak : ∀ᵐ r : ℝ, 0 ≤ r → clusterSize W B r ≤
      peak (clusterSize W B) (window (Ici 0) ⌊r⌋₊ (⌊r⌋₊ + 1)))
    (hs : Summable (fun i : ℕ => peak (clusterSize W B) (window (Ici 0) i (i+1)))) :
    ShockDecay U := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually_lt_const (pow_pos (half_pos hε) 3))
  let d := min 1 ((ε / 2) / (|B| + 1))
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop (N:ℝ)] with t ht
  have ht0 := (Nat.cast_nonneg N).trans ht
  intro x
  apply jump_le_of_ae_modulus hbv hc hd ht0 _ x
  filter_upwards [hv,hpeak] with r hvr hpr
  intro htr y z hyz hlen
  have hr := ht0.trans htr
  have hsize := (hpr hr).trans (hN ⌊r⌋₊ (Nat.le_floor (ht.trans htr))).le
  let j := closedArc y z (hlen.trans (min_le_left _ _))
  have hj : B * j.length ≤ ε/2 := by
    have hlen' : j.length = z - y := Real.volume_real_Icc_of_le hyz.le
    rw [hlen']
    have h1 := (le_div_iff₀ (show 0 < |B| + 1 by positivity)).mp
      (hlen.trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
      (sub_nonneg.mpr hyz.le)).trans (by rwa [mul_comm])
  have h1 := ((le_add_of_nonneg_right (concentration_bounds (W r).z B).1 :
    concentration (W r).w B ≤ clusterSize W B r)).trans hsize
  have h2 := ((le_add_of_nonneg_left (concentration_bounds (W r).w B).1 :
    concentration (W r).z B ≤ clusterSize W B r)).trans hsize
  exact (hvr hr y z hyz (hlen.trans (min_le_left _ _))).trans
    ((add_le_add (amount_small (half_pos hε).le h1 hj)
      (amount_small (half_pos hε).le h2 hj)).trans_eq (add_halves ε))

theorem cluster_shock_decay {U : Flow} {W : ℝ → Waves} {E : ℝ → ℝ}
    {B C k m H : ℝ} (h : ClusterControl (Ici 0) (clusterSize W B) E C k m H)
    (hbv : ∀ t ≥ 0, PeriodBV (U t)) (hc : RightL1 U) (hv : VelocityCharge U W) :
    ShockDecay U := by
  have hu (n : ℕ) := (peak_spec (I := window (Ici 0) n (n+1)) (g := clusterSize W B)
    h.cap (by filter_upwards [h.bounded] with r hr using fun hmem => hr hmem.1)).upper
  apply shock_of_clusters hbv hc hv _ h.sum_peaks.1
  filter_upwards [ae_all_iff.mpr hu] with r hr
  exact fun h0 => hr ⌊r⌋₊ ⟨h0,Nat.floor_le h0,(Nat.lt_floor_add_one r).le⟩

end PeriodicEuler
end
end
