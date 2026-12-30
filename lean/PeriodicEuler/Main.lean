-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Envelopes
public import PeriodicEuler.Step

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

/-- Uniform parameters before the initial profile is chosen. -/
structure Uniform extends Scales where
  d₀ : ℝ
  R : ℝ
  c₁ : ℝ
  chart : ℝ
  domain : Set State
  initial : 0 < d₀
  smallData : d₀ ≤ R
  solver : 1 ≤ c₁
  gain : OneStep.coefficient c₁ ≤ C
  localRadius : 5 * r ≤ R
  smallStep : 132 * c₁ * r ≤ 1
  near : chart^2 * (1+C) * (d₀ + r) ≤ R

/-- Outstanding inputs on a candidate trajectory. The segment and
approximation data include arguments specific to the periodic problem. -/
structure Trajectory (G : Gas) (base : State) (p : Uniform) (δ : ℝ) (u : Profile)
    (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) : Prop where
  data : U 0 = u
  init : WaveBounds (soundMass W) K (p.L * δ) (p.L * δ) 0
  contact : ∀ t ≥ 0, 0 ≤ K t
  validInitial : ∀ x, u x ∈ p.domain
  chart : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ p.domain
  continuity : (∀ t ≥ 0, PeriodBV (U t)) → RightL1 U
  localTheory : OneStep.LocalTheory G U (soundMass W) K base p.R p.c₁
  size : ∀ t ≥ 0, RegularTime G U t → soundMass W t + K t ≤ p.r →
    VarLe (U t) (p.C * (soundMass W t + K t))
  waves : ∀ b l T, Sound.WaveInputs G U (soundMass W) K p.M p.ρ b l T
  finite : ∀ b l T : ℝ, 0 < b → 0 ≤ l → b+l ≤ p.r → 0 < T →
    Controlled G U (soundMass W) K b l T →
    Nonempty (Segment G U W K p.toParameters δ b l T)
  later : EntropySolution G u U → LaterSegments G U W K p.toParameters p.r
  compare : EntropySolution G u U → WaveComparison U W K p.toScales
  velocityCharge : EntropySolution G u U → VelocityCharge U W

variable {G : Gas} {base : State} {p : Uniform} {δ : ℝ} {u : Profile}
  {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ}

theorem Trajectory.estimates (h : Trajectory G base p δ u U W K)
    (hc : ChartBounds G p.domain p.chart) (hb : base ∈ p.domain)
    (hd : δ ≤ p.d₀) (hu : Small base u δ) :
    Estimates G u U (soundMass W) K δ p.L p.C p.η₀ p.r := by
  have hC := p.hC
  have hsmall : Small base (U 0) δ := h.data.symm ▸ hu
  have hmem : ∀ x, U 0 x ∈ p.domain := h.data.symm ▸ h.validInitial
  have he := OneStep.localStep h.localTheory p.solver p.gain p.localRadius p.smallStep
    (fun x => (hsmall.2.1 x).trans (hd.trans p.smallData))
    (show 0 ≤ p.chart^2 * (1+p.C) by positivity) p.near
  have hstep : ∀ b l : ℝ, 0 < b → 0 ≤ l → b+l ≤ p.r →
      Restart G U (soundMass W) K b l p.C := by
    apply he
    intro t ht hv hsize x
    apply (state_near hc hb hsmall hmem ht hv (h.chart t ht hv)
      (h.size t ht hv hsize) x).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hd0 := hu.2.2.1
    linarith only [mul_nonneg hC.le (hd0.trans hd),hd,soundMass_nonneg W t,h.contact t ht]
  refine Estimates.of_wave_inputs p.hM p.hρ p.sound p.admissible p.half
    (soundMass_nonneg _ _) h.waves h.data h.init hstep ?_ ?_
      (fun bv => lowerVariation_of_L1 bv (h.continuity bv))
  · intro b l T hbp hl hbl hT run
    obtain ⟨d⟩ := h.finite b l T hbp hl hbl hT run
    have htot : p.total ≤ p.C :=
      (le_add_of_nonneg_right (zero_le_one.trans p.hD)).trans p.absorb
    filter_upwards [d.contacts hbp.le hT.le run] with t ht
    exact fun hm => (ht hm).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right htot (by positivity)) _)
  · intro b l t _ _ hbl ht hv hw
    have hp := add_le_add hw.1 hw.2
    exact (h.size t ht hv (hp.trans hbl)).weaken (mul_le_mul_of_nonneg_left hp hC.le)

theorem Trajectory.long {a k : ℝ} (h : Trajectory G base p δ u U W K)
    (hc : ChartBounds G p.domain p.chart) (sol : EntropySolution G u U)
    (ha : 0 < a) (hk : 0 ≤ k) (hr : a + k ≤ p.r)
    (run : ∀ T ≥ 0, Controlled G U (soundMass W) K a k T) :
    LongTime U (longConstant p.C p.C p.η₀) := by
  have hf : SegmentFamily G U W K p.toParameters δ a k :=
    fun T ht => h.finite _ _ _ ha hk hr ht (run T ht.le)
  refine long_of_estimates (κ₀ := 1/2) p.hC p.hC p.he sol (h.continuity (fun t ht => (sol.2 t ht).1)) hc
    (fun t ht => h.chart t ht (sol.2 t ht)) (hf.control ha.le run)
    p.hθ ?_ (h.velocityCharge sol) ?_
  · have hs : ∀ᵐ s : ℝ, 0 ≤ s → ∀ t ∈ Icc s (s+p.θ),
        VarLe (field U entropy t - field U entropy s) (p.H * clusterSize W p.B s) :=
      hf.short run
    filter_upwards [hs] with s hst
    intro hs0 t ht
    exact (hst hs0 _ ht).weaken (mul_le_mul_of_nonneg_right p.step ((W s).bound p.B).1)
  · intro S hS
    exact ⟨_,_,envelope_estimates sol hS (h.later sol) (h.compare sol) h.waves
      (Eventually.of_forall h.contact) hr run⟩

theorem LongTime.weaken {C D : ℝ} (h : LongTime U C) (hCD : C ≤ D) : LongTime U D := by
  obtain ⟨S,hs,hj,hr,hk⟩ := h
  refine ⟨S,hs,hj,?_,hk⟩
  intro t ht
  exact RatesAt.weaken (hr t ht) (mul_le_mul_of_nonneg_right hCD (by positivity))
    (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))

/-- Conditional form of Theorem 1.1 with both parts of Theorems 5.4 and
5.5 on the same trajectory. The construction premise includes the strip
arguments, and is not just the local Cauchy theorem. -/
theorem combined_from_trajectories (hG : G.Regular base)
    (hc : ChartBounds G p.domain p.chart) (hb : base ∈ p.domain)
    (build : ∀ δ : ℝ, 0 < δ → δ ≤ p.d₀ → ∀ u, Small base u δ →
      ∃ U W K, Trajectory G base p δ u U W K) :
    CombinedClaim G base := by
  obtain ⟨η, Γ, d, he, he', hΓ, hd, sizes⟩ := exists_bootstrap_size p.hL p.hC p.he p.hr
  let C := max (p.C * (Γ + 2*p.L)) (longConstant p.C p.C p.η₀)
  have hC : 0 < C := lt_of_lt_of_le (longConstant_pos p.hC p.hC p.he) (le_max_right _ _)
  refine ⟨min d p.d₀, C, lt_min hd p.initial, hC, ?_⟩
  intro δ hδ u hu
  rcases hu.2.2.1.eq_or_lt with h0 | h0
  · subst δ
    have hu' : u = fun _ => base := funext fun x => dist_le_zero.mp (hu.2.1 x)
    rw [hu', mul_zero]
    exact ⟨_,constant_solution hG.at_base,constant_long base hC.le⟩
  obtain ⟨hsmall,hdata⟩ := le_min_iff.mp hδ
  obtain ⟨U,W,K,h⟩ := build δ h0 hdata _ hu
  have scale := sizes _ h0 hsmall
  have est := h.estimates hc hb hdata hu
  have hg := est.global h0 p.hL hΓ he he' scale
  have ht := est.all_times h0 p.hL hΓ he he' scale
  have hl := h.long hc hg.1 (mul_pos hΓ h0)
    (mul_nonneg (mul_nonneg (by norm_num) p.hL.le) h0.le) scale.total ht
  exact ⟨U,⟨hg.1, fun t ht' => (hg.2 _ ht').weaken
    (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)⟩,hl.weaken (le_max_right _ _)⟩

end PeriodicEuler
end
end
