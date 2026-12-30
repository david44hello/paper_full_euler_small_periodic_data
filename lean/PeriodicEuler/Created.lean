-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
namespace PeriodicEuler
open Budget

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile} {U : Flow}
  {r C E δ : ℝ}

/-- Confinement bounds the set of mean entropy gains independently of time. -/
theorem AsymptoticsOn.entropyGain_bddAbove (h : AsymptoticsOn m u U r C E δ) :
    BddAbove ((fun t => periodEntropy U t - periodEntropy U 0) '' Ici 0) := by
  refine ⟨r + ‖PeriodicEuler.entropy base‖ - periodEntropy U 0, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have bound (x : ℝ) : ‖PeriodicEuler.entropy (U t x)‖ ≤ r + ‖PeriodicEuler.entropy base‖ := by
    have hx := h.confined t ht x
    simp only [mem_closedBall,Prod.dist_eq,max_le_iff] at hx
    rw [← dist_zero_right, ← dist_zero_right]
    exact (dist_triangle _ (PeriodicEuler.entropy base) _).trans (add_le_add hx.2.2 le_rfl)
  have mean : ‖periodEntropy U t‖ ≤ r + ‖PeriodicEuler.entropy base‖ := by
    simpa only [periodEntropy,sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x => PeriodicEuler.entropy (U t x)) (a := 0) (b := 1) (fun x _ => bound x)
  exact sub_le_sub_right ((le_abs_self _).trans mean) _

/-- Every time window containing zero has a nonnegative gain, at most the
gain on the half-line. -/
theorem AsymptoticsOn.entropyGainSup_bounds (h : AsymptoticsOn m u U r C E δ)
    {I : Set ℝ} (h₀ : 0 ∈ I) (hI : I ⊆ Ici 0) :
    0 ≤ entropyGainSup U I ∧ entropyGainSup U I ≤ entropyGainSup U (Ici 0) := by
  let f := fun t => periodEntropy U t - periodEntropy U 0
  have sub : f '' I ⊆ f '' Ici 0 := image_mono hI
  have mem : (0 : ℝ) ∈ f '' I := ⟨0,h₀,sub_self _⟩
  have bd := h.entropyGain_bddAbove
  exact ⟨le_csSup (bd.mono sub) mem, csSup_le_csSup bd ⟨0,mem⟩ sub⟩

/-- The first short step costs at most H times the cube of the sound cap.
Later steps use the essential peak on the unit window where they start. -/
private theorem created_of_clusters {W : ℝ → Waves} {D I : Set ℝ}
    {B c c' a k θ H K : ℝ}
    (est : ClusterEstimates U W B c c' a k δ D I)
    (domain : D = Ici 0 ∨ ∃ T : ℝ, D = Icc 0 T)
    (hθ : 0 < θ) (hH : 0 ≤ H) (hc : c ≤ K) (gain : 0 ≤ entropyGainSup U I)
    (hbv : ∀ s ≥ 0, PeriodBV (field U entropy s))
    (start : (W 0).total ≤ a)
    (step : ∀ s ≥ 0, ∀ v ∈ Icc s (s + θ),
      VarLe (field U entropy v - field U entropy s) (H * clusterSize W B s))
    (t : ℝ) (ht : t ∈ D) :
    VarLe (field U entropy t - field U entropy 0)
      ((H + (⌈1 / θ⌉₊ : ℝ) * H * K) * (entropyGainSup U I + a^3)) := by
  let f (v : ℝ) := variation (field U entropy v - field U entropy 0)
  have hs := hbv 0 le_rfl
  have hw : 0 ≤ (W 0).total := add_nonneg measureReal_nonneg measureReal_nonneg
  have ha := hw.trans start
  have cap : clusterSize W B 0 ≤ a^3 :=
    ((W 0).bound B).2.trans (pow_le_pow_left₀ hw start 3)
  have first : ∀ v ∈ Icc (0 : ℝ) θ, dist (f v) (f 0) ≤ H * a^3 := by
    intro v hv
    apply variation_step (hbv _ hv.1) hs hs
    exact (step 0 le_rfl v (by simpa using hv)).weaken (mul_le_mul_of_nonneg_left cap hH)
  have localStep : ∀ᵐ s : ℝ, 0 ≤ s → s ∈ D → ∀ v ∈ Icc s (s + θ),
      dist (f v) (f s) ≤ H * unitPeaks W B D ⌊s⌋₊ := by
    filter_upwards [ae_all_iff.mpr (fun n => (est.peaks n).upper)] with s peak
    intro hs₀ hD v hv
    apply variation_step (hbv _ (hs₀.trans hv.1)) (hbv _ hs₀) hs
    exact (step s hs₀ v hv).weaken (mul_le_mul_of_nonneg_left
      (peak _ ⟨hD,Nat.floor_le hs₀,(Nat.lt_floor_add_one s).le⟩) hH)
  have nn (i : ℕ) := (est.peaks i).nonneg
  have ht₀ : 0 ≤ t := by
    rcases domain with rfl | ⟨T,rfl⟩
    · exact ht
    · exact ht.1
  have sum : dist (f t) (f 0) ≤ H * a^3 +
      (⌈1 / θ⌉₊ : ℝ) * H * ∑' n, unitPeaks W B D n := by
    rcases domain with rfl | ⟨T,rfl⟩
    · exact unit_averaging hθ hH (pow_nonneg ha 3) nn est.summable
        (localStep.mono fun _ h hs₀ => h hs₀ hs₀) first t ht₀
    · have initial : ∀ v ∈ Ico ((0 : ℕ) : ℝ) (↑(0 : ℕ) + θ), v ≤ T →
          dist (f v) (f 0) ≤ H * a^3 := by
        simp only [Nat.cast_zero,zero_add]
        exact fun v hv _ => first v (Ico_subset_Icc_self hv)
      obtain ⟨n,hn⟩ := exists_nat_gt t
      have fin := unit_averaging_fin hθ hH nn
        (localStep.mono fun _ h hs₀ v hv hvT => h hs₀ ⟨hs₀,hv.1.trans hvT⟩ v hv)
        initial n t (by
          simp only [Nat.add_zero,Nat.cast_zero,mem_Ico]
          exact ⟨ht₀,hn.trans (lt_add_of_pos_right _ hθ)⟩) ht.2
      simp only [Nat.add_zero] at fin
      exact fin.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (est.summable.sum_le_tsum (Finset.range n) (fun i _ => nn i)) (by positivity)))
  apply variation_dist_zero (hbv t ht₀) hs
  rw [add_mul, mul_assoc _ K]
  exact sum.trans (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left gain) hH)
    (mul_le_mul_of_nonneg_left (est.sharp.trans
      (mul_le_mul_of_nonneg_right hc (add_nonneg gain (pow_nonneg ha 3)))) (by positivity)))

/-- Entropy variation created by shocks (Proposition 5.1) for a regular gas
given the Cauchy and planar BV theories. The same maximal
solution has the large-time estimates and both production bounds. On a finite
window the entropy supremum excludes the right endpoint, but the variation
estimate includes it. All constants precede the data and the time horizon. -/
theorem createdEntropy (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    ∃ (m : GasSolver G base) (L : LineInput G base) (r : ℝ), 0 < r ∧ r ≤ m.radius ∧
      FromCauchy L ∧ (∀ V, L.line V → ∀ t ∈ Icc (0:ℝ) 1, ∀ x, V t x ∈ closedBall base r) ∧
      ∃ d C E A C₁ C₂ : ℝ, 0 < d ∧ d ≤ r ∧ 0 < C ∧ 0 < E ∧ 0 < A ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
        ∃ U : Flow, MaximalFlow L u U (Ici 0) ∧ AsymptoticsOn m u U r C E δ ∧
          (∀ t ≥ 0, WaveBounds (soundMass (m.F.W U)) (m.F.K U) (A*δ) (A*δ) t) ∧
          0 ≤ entropyGainSup U (Ici 0) ∧
          C₁ * (entropyGainSup U (Ici 0) + A^3 * δ^3) ≤ C₂ * δ^2 ∧
          (∀ t ≥ 0, VarLe (field U entropy t - field U entropy 0)
            (C₁ * (entropyGainSup U (Ici 0) + A^3 * δ^3))) ∧
          ∀ T > 0, 0 ≤ entropyGainSup U (Ico 0 T) ∧
            entropyGainSup U (Ico 0 T) ≤ entropyGainSup U (Ici 0) ∧
            C₁ * (entropyGainSup U (Ico 0 T) + A^3 * δ^3) ≤ C₂ * δ^2 ∧
            ∀ t ∈ Icc 0 T, VarLe (field U entropy t - field U entropy 0)
              (C₁ * (entropyGainSup U (Ico 0 T) + A^3 * δ^3)) := by
  obtain ⟨m,L,r,hr,room,linked,confined,short,γ,_,hγr,B₀,hB₀,clusters,
    d,C,E,A,hd,hdγ,hC,hE,hA,dB,c,c',constants,flow⟩ := globalClusters gas line bv
  obtain ⟨ds,ε,c₀,H,hds,_,_,hε,hc₀,hH,step⟩ := short
  obtain ⟨hdB,_,hc,hc'⟩ := constants B₀ le_rfl
  obtain ⟨b,b',η,_,_,hη,windows⟩ := clusters B₀ le_rfl
  let D := min d (min (dB B₀) (min ds (min 1 (min ε η / (2*A)))))
  have hD : 0 < D := lt_min hd (lt_min hdB (lt_min hds
    (lt_min zero_lt_one (div_pos (lt_min hε hη) (by positivity)))))
  let θ := c₀ / B₀
  have hθ : 0 < θ := div_pos hc₀ (zero_lt_one.trans_le hB₀)
  -- The half-line and finite-window cluster estimates may use different constants.
  let K := max (c B₀) b
  let C₁ := H + (⌈1 / θ⌉₊ : ℝ) * H * K
  let C₂ := C₁ * (c' B₀ * (1 + A^3) / c B₀)
  have hK : 0 < K := hc.trans_le (le_max_left _ _)
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  refine ⟨m,L,r,hr,room,linked,confined,D,C,E,A,C₁,C₂,hD,
    (min_le_left _ _).trans (hdγ.trans hγr),hC,hE,hA,hC₁,hC₂,?_⟩
  intro δ hδ u hu
  simp only [D,le_min_iff] at hδ
  obtain ⟨hd',hdB',hs,h₁,hfit⟩ := hδ
  have cap : A*δ + A*δ ≤ min ε η := by
    rw [← two_mul, ← mul_assoc]
    exact (le_div_iff₀' (by positivity : 0 < 2*A)).mp hfit
  obtain ⟨U,mx,asym,waves,ctrl,half⟩ := flow δ hd' u hu
  have est := (half B₀ le_rfl hdB').1
  have run := (step u (hu.mono hs) U _ mx).2
  have localStep (s : ℝ) (hs₀ : 0 ≤ s) : ∀ v ∈ Icc s (s + θ),
      VarLe (field U entropy v - field U entropy s) (H * clusterSize (m.F.W U) B₀ s) := by
    obtain ⟨ha,hk⟩ := waves s hs₀
    exact (run s hs₀ ((add_le_add ha hk).trans (le_min_iff.mp cap).1) B₀ hB₀).2
  have hbv (s : ℝ) (hs₀ : 0 ≤ s) : PeriodBV (field U entropy s) :=
    (asym.global.1.2 s hs₀).1.entropy_profile
  have init := (waves 0 le_rfl).1
  have gain : 0 ≤ entropyGainSup U (Ici 0) :=
    (asym.entropyGainSup_bounds (I := Ici 0) le_rfl Subset.rfl).1
  have quad : C₁ * (entropyGainSup U (Ici 0) + A^3 * δ^3) ≤ C₂ * δ^2 := by
    have cube : δ^3 ≤ δ^2 := by
      rw [pow_succ δ 2]
      exact mul_le_of_le_one_right (sq_nonneg δ) h₁
    unfold C₂
    rw [mul_assoc C₁, div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    apply (le_div_iff₀' hc).mpr
    rw [← mul_pow]
    refine est.budget.trans ?_
    rw [mul_assoc (c' B₀), add_mul, one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left cube (pow_nonneg hA.le 3))) hc'.le
  refine ⟨U,mx,asym,waves,gain,quad,?_,?_⟩
  · intro t ht
    rw [← mul_pow]
    exact created_of_clusters est (.inl rfl) hθ hH.le (le_max_left _ _) gain hbv init localStep t ht
  intro T hT
  obtain ⟨nonneg,le⟩ := asym.entropyGainSup_bounds (I := Ico 0 T) ⟨le_rfl,hT⟩
    (fun _ h => h.1)
  refine ⟨nonneg,le,(mul_le_mul_of_nonneg_left (add_le_add le le_rfl) hC₁.le).trans quad,?_⟩
  have ha := mul_nonneg hA.le hu.2.2.1
  have finite := (windows _ _ δ ha ha (le_min_iff.mp cap).2 u
    (fun x => (hu.2.1 x).trans (hd'.trans hdγ)) hu.2.1 U _ mx).1 T hT (ctrl T hT.le)
  intro t ht
  rw [← mul_pow]
  exact created_of_clusters finite (.inr ⟨T,rfl⟩) hθ hH.le (le_max_right _ _) nonneg hbv
    init localStep t ht

end PeriodicEuler
end
end
