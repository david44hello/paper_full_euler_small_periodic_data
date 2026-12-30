-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.RestartTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

/-- Uniform constants used in the two continuation estimates. -/
structure Scales extends Parameters where
  L : ℝ
  C : ℝ
  η₀ : ℝ
  r : ℝ
  M : ℝ
  ρ : ℝ
  hL : 0 < L
  hC : 0 < C
  he : 0 < η₀
  hr : 0 < r
  hM : 0 < M
  hρ : 0 < ρ
  absorb : toParameters.total + D ≤ C
  step : H ≤ C
  sound : Sound.constant M ≤ C
  admissible : η₀ ≤ Sound.etaMax ρ
  half : r ≤ 1/2
  small : 4 * C * r ≤ 1
  radius : r ≤ tailRadius C (4*C) η₀ (1/2)

theorem soundMass_nonneg (W : ℝ → Waves) (t : ℝ) : 0 ≤ soundMass W t :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- Variation comparisons with the acoustic and contact wave measures. -/
def WaveComparison (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Scales) : Prop :=
  ∀ᵐ t : ℝ, 0 ≤ t →
    VarLe (field U velocity t) (p.C * soundMass W t) ∧
    VarLe (field U pressure t) (p.C * soundMass W t) ∧
    K t ≤ variation (field U entropy t) + p.D * soundMass W t ^ 3

variable {G : Gas} {u : Profile} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ}
  {p : Scales} {a k : ℝ} {S : ℝ → ℝ}

theorem envelope_comparisons (sol : EntropySolution G u U) (lim : EntropyLimit U S)
    (segments : LaterSegments G U W K p.toParameters p.r)
    (compare : WaveComparison U W K p)
    {s : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hk : 0 ≤ k) (hr : a+k ≤ p.r)
    (bounds : ∀ᵐ r : ℝ, s ≤ r → WaveBounds (soundMass W) K a k r) :
    ∀ᵐ r : ℝ, s ≤ r →
      K r ≤ variation S + p.C * (a+k)^2 ∧
      RatesAt U S (p.C * a) (p.C * (a+k)^2) r := by
  have hs1 := hr.trans (p.half.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have hD := zero_le_one.trans p.hD
  filter_upwards [bounds,segments s a k hs ha hk hr bounds,compare] with r hw hseg hcomp
  intro hsr
  have hr0 := hs.trans hsr
  have hb := hw hsr
  obtain ⟨hv,hp,hk'⟩ := hcomp hr0
  have htail : ∀ᵐ t : ℝ, r ≤ t → WaveBounds (soundMass W) K a k t :=
    bounds.mono fun _ ht ht' => ht (hsr.trans ht')
  have hdiff := limit_difference (fun t ht => (sol.2 t ht).1) lim hr0
    (variation_after_restart hr0 ha hk hs1 sol (hseg hsr hb) hb htail)
  have hle := mul_le_mul_of_nonneg_left hb.1 p.hC.le
  have hsum := mul_le_mul_of_nonneg_right p.absorb (sq_nonneg (a+k))
  have hv' := variation_difference (sol.2 r hr0).1.entropy_profile lim.1 hdiff
  change variation (field U entropy r) ≤ variation S + p.total * (a+k)^2 at hv'
  have hcube : soundMass W r ^ 3 ≤ (a+k)^2 := by
    have h := hb.1.trans (le_add_of_nonneg_right hk)
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) (h.trans hs1)).trans
      (pow_le_pow_left₀ (soundMass_nonneg _ _) h 2)
  refine ⟨?_,hv.weaken hle,hp.weaken hle,hdiff.weaken ?_⟩
  · linarith only [hv',hk',hsum,mul_le_mul_of_nonneg_left hcube hD]
  · linarith only [hsum,mul_nonneg hD (sq_nonneg (a+k))]

theorem envelope_estimates (sol : EntropySolution G u U) (lim : EntropyLimit U S)
    (seg : LaterSegments G U W K p.toParameters p.r)
    (obs : WaveComparison U W K p)
    (waves : ∀ b l T, Sound.WaveInputs G U (soundMass W) K p.M p.ρ b l T)
    (nonneg : ∀ᵐ t : ℝ, 0 ≤ t → 0 ≤ K t)
    (hr : a+k ≤ p.r)
    (run : ∀ T ≥ 0, Controlled G U (soundMass W) K a k T) :
    TailEstimates U S (tailPeak (soundMass W)) (tailPeak K) p.C p.C p.η₀ (1/2) := by
  have bounds : ∀ᵐ t : ℝ, 0 ≤ t → WaveBounds (soundMass W) K a k t := by
    apply ae_of_intervals
    intro T hT
    filter_upwards [(run _ hT.le).bounds] with t ht using fun hle h0 => ht ⟨h0,hle⟩
  have nn : ∀ᵐ t : ℝ, 0 ≤ t → 0 ≤ soundMass W t :=
    Eventually.of_forall fun t _ => soundMass_nonneg W t
  have hA : IsTailSup (soundMass W) (tailPeak (soundMass W)) :=
    isTailSup_essSup (M := a) (by
      filter_upwards [bounds] with t ht using fun h => ⟨soundMass_nonneg _ _,(ht h).1⟩)
  have hK : IsTailSup K (tailPeak K) :=
    isTailSup_essSup (M := k) (by
      filter_upwards [bounds,nonneg] with t ht hn using fun h => ⟨hn h,(ht h).2⟩)
  have hcap (s : ℝ) (hs : 0 ≤ s) : tailPeak (soundMass W) s + tailPeak K s ≤ p.r := by
    apply le_trans _ hr
    apply add_le_add
    · exact (hA s hs _).mpr (bounds.mono fun _ ht h => (ht (hs.trans h)).1)
    · exact (hK s hs _).mpr (bounds.mono fun _ ht h => (ht (hs.trans h)).2)
  have hp := hcap 0 le_rfl
  have hA0 := hA.nonneg nn 0 le_rfl
  have hK0 := hK.nonneg nonneg 0 le_rfl
  have step (s : ℝ) (hs : 0 ≤ s) :=
    envelope_comparisons sol lim seg obs hs (hA.nonneg nn s hs) (hK.nonneg nonneg s hs)
      (hcap s hs) (by
        filter_upwards [(hA s hs _).mp le_rfl,(hK s hs _).mp le_rfl] with t ht ht'
          using fun h => ⟨ht h,ht' h⟩)
  have hc : 0 ≤ 4 * p.C := mul_nonneg (by norm_num) p.hC.le
  refine ⟨hA.nonneg nn,hK.nonneg nonneg,hA.antitoneOn,hK.antitoneOn,
    (mul_le_mul_of_nonneg_left (by linarith : tailPeak K 0 ≤ p.r) hc).trans p.small,
    (mul_le_mul_of_nonneg_left (by linarith : tailPeak (soundMass W) 0 ≤ p.r) hc).trans p.small,
    (show tailPeak (soundMass W) 0 ≤ p.r by linarith).trans p.radius, ?_, ?_, ?_⟩
  · apply tailSoundBound_of_ae hA hK
    intro s T b l η hs hb hl hη he hpos hκ ht hbl
    have hT : 0 < T := lt_of_lt_of_le (by positivity) ht
    exact sound_ii p.hM p.hρ p.sound (waves b l T) hb.le hl hT hη
      (he.trans p.admissible) hpos hκ (fun x hx => sol.2 x hx.1) hs hbl
  · exact fun s hs => (hK s hs _).mpr ((step s hs).mono fun _ ht h => (ht h).1)
  · exact fun s hs => (step s hs).mono fun _ ht h => (ht h).2

end PeriodicEuler
end
end
