-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.EntropySlice
public import PeriodicEuler.WaveMeasure
public import PeriodicEuler.RiemannMeasures
public import PeriodicEuler.LocalProfile
public import PeriodicEuler.SoundInputs
public import PeriodicEuler.Limits

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
namespace PhysicalTimes
open EntropyProduction EntropySlice

/-! # Ordinary slices and the positive parts of the acoustic measures

With the graph form of the BV chain rule, `Slicing.ordinary` derives
the jump laws from weak Euler balance. With spacetime trace laws already
available, `JumpSlicing.ordinary` needs just the general trace theorem.
Both use left-to-right orientation and allow a null set of exceptional times.
`HugoniotCurves.localEstimates` supplies the local solver facts for either route. -/

section Tests

private def cylinder (t x : ℝ) : ℝ × ℂ :=
  (t, (Circle.exp (2 * Real.pi * x) : ℂ))

private def site (z : Site) := cylinder z.1 z.2

private theorem site_injective : Function.Injective site := by
  intro a b h
  refine Prod.ext (congrArg (@Prod.fst ℝ ℂ) h) (Subtype.ext ?_)
  have hp : 0 < 2 * Real.pi := by positivity
  have hi (x : Position) : 2 * Real.pi * (x : ℝ) ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hp.le x.property.1, by simpa using mul_lt_mul_of_pos_left x.property.2 hp⟩
  apply mul_left_cancel₀ hp.ne'
  apply Circle.exp_injOn_Ico (by simp) (hi a.2) (hi b.2)
  exact Subtype.ext (congrArg Prod.snd h)

private theorem cylinder_test {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ 1 g) :
    Test (fun t x => g (cylinder t x)) := by
  constructor
  · refine hg.comp (f := Function.uncurry cylinder) ?_
    change ContDiff ℝ 1 (fun z : ℝ × ℝ =>
      (z.1, Complex.exp (Complex.ofRealCLM (2 * Real.pi * z.2) * Complex.I)))
    fun_prop
  · intro t x
    simp only [cylinder, mul_add, mul_one, Circle.exp_add_two_pi]

/-- Powers of a single smooth cutoff recover the indicator of any compact
set on the half-open cylinder, including compact sets meeting the seam. -/
private theorem test_compact {μ : Measure Site} {f : Site → ℝ} (hi : Integrable f μ)
    (hp : ∀ φ, Test φ → (∀ t x, 0 ≤ φ t x) → 0 ≤ ∫ z, φ z.1 z.2 * f z ∂μ)
    {K : Set Site} (hK : IsCompact K) : 0 ≤ ∫ z in K, f z ∂μ := by
  have hc : Continuous site := by unfold site cylinder; fun_prop
  obtain ⟨g, hg, hrg, _, hg1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_univ (hK.image hc).isClosed (subset_univ _)
  have hr (x) : g x ∈ Icc (0 : ℝ) 1 := hrg (mem_range_self _)
  let F (n : ℕ) (z : Site) := g (site z) ^ n * f z
  have hm (n) : AEStronglyMeasurable (F n) μ :=
    ((hg.continuous.comp hc).pow n).aestronglyMeasurable.mul hi.1
  have hb (n) : ∀ᵐ z ∂μ, ‖F n z‖ ≤ ‖f z‖ := by
    filter_upwards with z
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hr _).1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hr _).1 (hr _).2)
  have hl : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (K.indicator f z)) := by
    filter_upwards with z
    by_cases hz : z ∈ K
    · simp [F, (hg1 _).mp (mem_image_of_mem site hz), indicator_of_mem hz]
    · have hlt : g (site z) < 1 := lt_of_le_of_ne (hr _).2 fun he => by
        obtain ⟨y, hy, heq⟩ := (hg1 _).mpr he
        exact hz (site_injective heq ▸ hy)
      simpa [F, indicator_of_notMem hz] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hr _).1 hlt).mul_const (f z)
  rw [← integral_indicator hK.measurableSet]
  apply ge_of_tendsto (tendsto_integral_of_dominated_convergence _ hm hi.norm hb hl)
  exact Eventually.of_forall fun n =>
    hp _ (cylinder_test (hg.pow n)) (fun _ _ => pow_nonneg (hr _).1 _)

/-- Positivity of the jump distribution on nonnegative periodic tests
implies pointwise nonnegativity almost everywhere for the graph measure.
The graph measure itself need not be finite. -/
theorem test_nonneg {μ : Measure Site} {f : Site → ℝ} (hi : Integrable f μ)
    (hp : ∀ φ, Test φ → (∀ t x, 0 ≤ φ t x) → 0 ≤ ∫ z, φ z.1 z.2 * f z ∂μ) :
    ∀ᵐ z ∂μ, 0 ≤ f z := by
  let g := hi.1.mk f
  have he : f =ᵐ[μ] g := hi.1.ae_eq_mk
  have hg : Measurable g := hi.1.measurable_mk
  have h : ∀ᵐ z ∂μ, 0 ≤ g z := by
    rw [ae_const_le_iff_forall_lt_measure_zero]
    intro b hb
    let A := {z | g z ≤ b}
    have ha : MeasurableSet A := measurableSet_le hg measurable_const
    have hf : μ A < ⊤ := (hi.congr he).measure_le_lt_top hb
    by_contra hn
    have hpos : 0 < μ.restrict A A := by
      rw [Measure.restrict_apply ha, inter_self]
      exact pos_iff_ne_zero.mpr hn
    let : LocallyCompactSpace Position :=
      (show IsLocallyClosed (Ico (0 : ℝ) 1) from
        isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed).locallyCompactSpace
    let : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hf⟩
    obtain ⟨K, hKA, hK, hpos'⟩ := ha.exists_lt_isCompact_of_ne_top
      (measure_ne_top _ _) hpos
    rw [Measure.restrict_apply hK.measurableSet, inter_eq_self_of_subset_left hKA] at hpos'
    have hfin := (measure_mono hKA).trans_lt hf
    have hle : (∫ z in K, f z ∂μ) ≤ ∫ _ in K, b ∂μ := by
      refine integral_mono_ae hi.integrableOn (integrableOn_const hfin.ne) ?_
      filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hK.measurableSet] with z hz hzk
      exact hz.le.trans (hKA hzk)
    rw [setIntegral_const, smul_eq_mul] at hle
    exact ((test_compact hi hp hK).trans hle).not_gt
      (mul_neg_of_pos_of_neg (ENNReal.toReal_pos hpos'.ne' hfin.ne) hb)
  filter_upwards [he, h] with z hz hz' using hz'.trans hz.ge

end Tests

variable {G : Gas} {U : Flow} {speed : ScalarField} {T t c C : ℝ}
  {Ω : Set State} {graphs : Curves} {D : Diffuse}

/-- Pull back a graph-a.e. conclusion to *all* spatial discontinuities
on almost every slice by counting measure on the graph indices. -/
theorem all_jumps {P : Site → Prop}
    (cover : ∀ᵐ t ∂volume.restrict (Icc 0 T), graphs.Covers U t)
    (h : ∀ᵐ z ∂graphs.measure 0 T, P z) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x : Position, ¬ ContinuousAt (U t) x → P (t,x) := by
  have hm : Measurable graphs.point := measurable_fst.prodMk graphs.measurable_pos
  have hp := ae_of_ae_map hm.aemeasurable h
  rw [ae_restrict_iff' graphs.measurable] at hp
  filter_upwards [cover, Measure.ae_ae_of_ae_prod hp] with r hr ha
  intro x hx
  obtain ⟨n, hn, he⟩ := hr.surjOn hx
  subst x
  exact Measure.ae_count_iff.mp ha n hn

/-- The general BV input on the cylinder. The chain rule is for all pairs
of smooth scalar observables, with no field equations or admissibility. -/
structure Slicing (W : MapBV) (U : Flow) (graphs : Curves) (speed : ScalarField)
    (D : Diffuse) (T : ℝ) : Prop where
  chain : BVChain W graphs speed D 0 T
  cover : ∀ᵐ t ∂volume.restrict (Icc 0 T), graphs.Covers U t

/-- The Euler jump law before using the gas inequalities. -/
def Admissible (G : Gas) (l r : State) (s : ℝ) : Prop :=
  RankineHugoniot G l r s ∧ 0 ≤ -s * (entropy r - entropy l)

private theorem field_left {x : ℝ} (hb : PeriodBV (U t)) {f : State → ℝ}
    (hc : ContinuousAt f (Function.leftLim (U t) x)) :
    Function.leftLim (field U f t) x = f (Function.leftLim (U t) x) :=
  leftLim_eq_of_tendsto (hc.tendsto.comp (Acoustic.tendsto_left hb x))

private theorem jump_of_normal {x : Position} (hb : PeriodBV (U t))
    (gas : G.Regular (Function.leftLim (U t) x))
    (hm : normal speed (field U G.volumeAt) (field U (fun z => -velocity z)) (t,x) = 0)
    (hu : normal speed (field U velocity) (field U pressure) (t,x) = 0)
    (he : normal speed (field U G.energyAt)
      (field U (fun z => pressure z * velocity z)) (t,x) = 0)
    (hs : 0 ≤ (Budget.Shocks.ofFlow U speed).density t x) :
    Admissible G (Function.leftLim (U t) x) (U t x) (speed t x) := by
  let l := Function.leftLim (U t) x
  have cv : ContinuousAt G.volumeAt l := gas.chart.comp_of_eq (continuousAt_snd (p := l)) rfl
  obtain ⟨V, ho, hl, hE, _⟩ := gas.localLaw
  have ce : ContinuousAt G.energyAt l :=
    ((hE.contDiffAt (ho.mem_nhds hl)).continuousAt.comp_of_eq
      (cv.prodMk continuousAt_snd.snd) rfl).add
        (show ContinuousAt (fun z : State => z.1 ^ 2 / 2) l by fun_prop)
  simp only [normal, jump, field_left hb cv, field_left hb ce,
    field_left hb (show ContinuousAt (fun z => -velocity z) l from continuousAt_fst.neg),
    field_left hb (show ContinuousAt velocity l from continuousAt_fst),
    field_left hb (show ContinuousAt pressure l from continuousAt_snd.fst),
    field_left hb (show ContinuousAt (fun z => pressure z * velocity z) l from
      continuousAt_snd.fst.mul continuousAt_fst)] at hm hu he
  change 0 ≤ -speed t x * (field U entropy t x - Function.leftLim (field U entropy t) x) at hs
  rw [field_left hb (show ContinuousAt entropy l from continuousAt_snd.snd)] at hs
  unfold field at hm hu he
  exact ⟨⟨by linarith only [hm], by linarith only [hu], by linarith only [he]⟩, hs⟩

/-- The three conserved observables and nonnegative entropy tests give
Rankine--Hugoniot and the sign at every jump of almost every spatial slice.
Continuous points have identical traces and require no graph speed. -/
theorem Slicing.admissible (h : Slicing (augment G U) U graphs speed D T)
    (gas : Thermo G D) (h0 : Balance G U 0) (hT : Balance G U T)
    (bv : ∀ t ∈ Icc 0 T, PeriodBV (U t))
    (reg : ∀ t ∈ Icc 0 T, ∀ x, G.Regular (Function.leftLim (U t) x)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ Ico (0 : ℝ) 1,
      Admissible G (Function.leftLim (U t) x) (U t x) (speed t x) := by
  have hm := (h.chain.conserved (f := V) (g := fun y => -u y)
    (by intro q _; unfold V; fun_prop) (by intro q _; unfold u; fun_prop) h0.1 hT.1).2
  have hu := (h.chain.conserved (f := u) (g := p)
    (by intro q _; unfold u; fun_prop) (by intro q _; unfold p; fun_prop) h0.2.1 hT.2.1).2
  have he := (h.chain.conserved (f := E G) (g := fun y => p y * u y)
    gas.smooth_energy (by intro q _; unfold p u; fun_prop) h0.2.2.1 hT.2.2.1).2
  obtain ⟨hi, ha⟩ := h.chain.entropy_measure gas h0 hT
  have hs := test_nonneg hi (by
    intro φ hφ hpos
    rw [← ha φ hφ]
    simpa [action, weakIntegral] using sub_nonneg.mpr (hT.2.2.2 φ hφ hpos))
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    all_jumps h.cover (hm.and (hu.and (he.and hs)))] with r hr hj
  intro x hx
  by_cases hc : ContinuousAt (U r) x
  · rw [leftLim_eq_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)]
    exact ⟨⟨by simp, by simp, by simp⟩, by simp⟩
  obtain ⟨hm', hu', he', hs'⟩ := hj ⟨x,hx⟩ hc
  exact jump_of_normal (x := ⟨x,hx⟩) (bv r hr) (reg r hr x) hm' hu' he' hs'

/-- Signed cubic production turns the entropy sign into compression. -/
theorem physicalSlice (law : ProductionLaw G Ω c C) (hc : IsClosed Ω)
    (hb : PeriodBV (U t)) (hi : ∀ x, U t x ∈ Ω)
    (hj : ∀ x ∈ Ico (0 : ℝ) 1,
      Admissible G (Function.leftLim (U t) x) (U t x) (speed t x)) :
    PhysicalSlice G Ω U speed t := by
  refine ⟨hb, hi, fun x hx => ?_⟩
  obtain ⟨rh, sign⟩ := hj x hx
  exact ⟨rh, (law.admissible_iff (SolverEstimates.traces hc hb hi x) (hi x) rh).mp sign⟩

theorem Slicing.physical (h : Slicing (augment G U) U graphs speed D T)
    (gas : Thermo G D) (ht : 0 ≤ T) (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (law : ProductionLaw G Ω c C) (hc : IsClosed Ω) (reg : ∀ x ∈ Ω, G.Regular x)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ Ω) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), PhysicalSlice G Ω U speed t := by
  have bv := fun t ht => (valid t ht).1
  have hj := h.admissible gas (valid 0 (left_mem_Icc.mpr ht)).2.2.2
    (valid T (right_mem_Icc.mpr ht)).2.2.2 bv
    (fun t h x => reg _ (SolverEstimates.traces hc (bv t h) (inside t h) x))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hj] with r hr hr'
  exact physicalSlice law hc (bv r hr) (inside r hr) hr'

section Waves

variable {R : RiemannSolver} {l r : State} {s : ℝ}

/-- Classification in the actual solver coordinates. The stationary
case allows a nonzero entropy jump, and the zero case allows any speed. -/
inductive Single (R : RiemannSolver) (l r : State) (s : ℝ) : Prop
  | zero (same : l = r) (z : R.α l r = 0) (contact : R.k l r = 0) (w : R.β l r = 0)
  | contact (stationary : s = 0) (vel : velocity r = velocity l)
      (press : pressure r = pressure l) (jump : entropy r ≠ entropy l)
      (z : R.α l r = 0) (k : R.k l r = entropy r - entropy l) (w : R.β l r = 0)
  | z (neg : s < 0) (drop : velocity r < velocity l)
      (strength : R.α l r = velocity r - velocity l) (k : R.k l r = 0) (w : R.β l r = 0)
  | w (pos : 0 < s) (drop : velocity r < velocity l)
      (z : R.α l r = 0) (k : R.k l r = 0) (strength : R.β l r = velocity r - velocity l)

theorem Single.nonpos (h : Single R l r s) :
    R.α l r ≤ 0 ∧ R.β l r ≤ 0 ∧ (R.α l r = 0 ∨ R.β l r = 0) := by
  cases h with
  | zero _ hz _ hw | contact _ _ _ _ hz _ hw => exact ⟨hz.le, hw.le, .inl hz⟩
  | z _ hd hz _ hw => exact ⟨hz.le.trans (sub_nonpos.mpr hd.le), hw.le, .inr hw⟩
  | w _ hd hz _ hw => exact ⟨hz.le, hw.le.trans (sub_nonpos.mpr hd.le), .inl hz⟩

/-- This is the good-time condition on the exact solution alone. -/
def Simple (G : Gas) (R : RiemannSolver) (u : Profile) : Prop :=
  ∀ x : ℝ, ∃ s, RankineHugoniot G (Function.leftLim u x) (u x) s ∧
    Single R (Function.leftLim u x) (u x) s

/-- The positive Jordan part, as a finite wave measure. -/
def rarefaction (μ : SignedMeasure Circle) : WaveMass :=
  ⟨μ.toJordanDecomposition.posPart, inferInstance⟩

theorem rarefaction_le (μ : SignedMeasure Circle) (j : Arc) :
    WaveMass.amount (rarefaction μ) j ≤ WaveMass.amount (Acoustic.mass μ) j := by
  change μ.toJordanDecomposition.posPart.real _ ≤ μ.totalVariation.real _
  rw [SignedMeasure.totalVariation, measureReal_add_apply]
  exact le_add_of_nonneg_right measureReal_nonneg

theorem positive_atom_zero {μ : SignedMeasure Circle} {q : Circle} (h : μ {q} ≤ 0) :
    μ.toJordanDecomposition.posPart {q} = 0 := by
  have hv : μ.totalVariation.real {q} = -μ {q} := by
    rw [measureReal_def, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.variation_apply_singleton, toReal_eNorm, Real.norm_eq_abs, abs_of_nonpos h]
  rw [SignedMeasure.totalVariation, measureReal_add_apply,
    μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton q)] at hv
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  linarith only [hv]

theorem rarefaction_noAtoms {μ : SignedMeasure Circle} (h : ∀ q : Circle, μ {q} ≤ 0) :
    NoAtoms μ.toJordanDecomposition.posPart := by
  have ha : NoAtoms μ.toJordanDecomposition.posPart.toSignedMeasure.totalVariation := by
    apply Acoustic.noAtoms_of_singleton
    intro q
    simp [measureReal_def, positive_atom_zero (h q)]
  rwa [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure] at ha

variable {u : Profile} {B d : ℝ}

/-- At most one acoustic atom, directed downwards, including at the seam. -/
theorem Simple.atoms (h : Simple G R u) (m : R.OnProfile u B d) (q : Circle) :
    m.acoustic.μz {q} ≤ 0 ∧ m.acoustic.μw {q} ≤ 0 ∧
      (m.acoustic.μz {q} = 0 ∨ m.acoustic.μw {q} = 0) := by
  obtain ⟨s, _, hs⟩ := h (periodLift q)
  rw [m.μz_singleton, m.μw_singleton]
  exact hs.nonpos

/-- The signs used in a forward mesh, in the coordinates of the slice. -/
theorem Simple.strengths (h : Simple G R u) (m : R.OnProfile u B d) :
    (∀ q, m.acoustic.β q ≤ 0) ∧ (∀ q, m.acoustic.α q ≤ 0) := by
  constructor
  · intro q
    rw [← m.acoustic.μw_singleton q]
    exact (h.atoms m q).2.1
  · intro q
    rw [← m.acoustic.μz_singleton q]
    exact (h.atoms m q).1

theorem Simple.positive_parts (h : Simple G R u) (m : R.OnProfile u B d) (q : Circle) :
    (m.acoustic.μz {q})⁺ = 0 ∧ (m.acoustic.μw {q})⁺ = 0 :=
  ⟨posPart_eq_zero.mpr (h.atoms m q).1, posPart_eq_zero.mpr (h.atoms m q).2.1⟩

theorem Simple.rarefaction_atoms (h : Simple G R u) (m : R.OnProfile u B d) (q : Circle) :
    m.acoustic.μz.toJordanDecomposition.posPart {q} = 0 ∧
    m.acoustic.μw.toJordanDecomposition.posPart {q} = 0 :=
  ⟨positive_atom_zero (h.atoms m q).1, positive_atom_zero (h.atoms m q).2.1⟩

theorem Simple.noAtoms (h : Simple G R u) (m : R.OnProfile u B d) :
    NoAtoms m.acoustic.μz.toJordanDecomposition.posPart ∧
    NoAtoms m.acoustic.μw.toJordanDecomposition.posPart :=
  ⟨rarefaction_noAtoms (fun q => (h.atoms m q).1),
    rarefaction_noAtoms (fun q => (h.atoms m q).2.1)⟩

end Waves

section ShockUniqueness

/-! ### Uniqueness for a prescribed velocity jump

For a fixed reference state of pressure p₀ the other end of the shock
has e + p₀ v fixed by the velocity jump. Along that level set pressure
decreases strictly with volume. The mass and momentum equations impose
the opposite order on two candidates of the same family. -/

private abbrev Point := ℝ × ℝ
private def P (G : Gas) (q : Point) := G.p q.1 q.2
private def Vd (f : Point → ℝ) (x : Point) := fderiv ℝ f x (1,0)
private def Sd (f : Point → ℝ) (x : Point) := fderiv ℝ f x (0,1)
private def vs (G : Gas) (l : State) : Point := (G.volumeAt l, entropy l)

private theorem dV_eq {f : Point → ℝ} {x : Point} (h : DifferentiableAt ℝ f x) :
    Vd f x = deriv (fun v => f (v,x.2)) x.1 := by
  have hv : HasDerivAt (fun v => (v, x.2)) (1,0) x.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq _ hv rfl).deriv.symm

private theorem pressure_diff {x : Point} (h : ContDiffAt ℝ ∞ G.energy x) :
    ContDiffAt ℝ 1 (P G) x := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ G.energy) x := h.fderiv_right (by simp)
  have he : ContDiffAt ℝ 1 G.energy x := h.of_le (by simp)
  apply (hf.clm_apply (contDiffAt_const (c := ((1,0) : Point)))).neg.congr_of_eventuallyEq
  filter_upwards [he.eventually (by simp)] with y hy
  exact congrArg Neg.neg (dV_eq (hy.differentiableAt (by simp))).symm

private theorem secant {f : Point → ℝ} {W : Set Point} {x y : Point}
    (hf : ∀ z ∈ W, DifferentiableAt ℝ f z) (hw : Convex ℝ W) (hx : x ∈ W) (hy : y ∈ W) :
    ∃ z ∈ W, f y - f x = Vd f z * (y.1 - x.1) + Sd f z * (y.2 - x.2) := by
  obtain ⟨z, hz, he⟩ := domain_mvt
    (fun z hz => (hf z hz).hasFDerivAt.hasFDerivWithinAt) hw hx hy
  refine ⟨z, hw.segment_subset hx hy hz, ?_⟩
  have hxy : y - x = (y.1 - x.1) • ((1,0) : Point) + (y.2 - x.2) • ((0,1) : Point) := by
    ext <;> simp
  rw [he, hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Vd, Sd]
  ring

variable {base : State}

/-- Two independent mean value points, one for each of e and p. -/
private theorem secant_sign (gas : G.Regular base) :
    ∃ W ∈ 𝓝 (vs G base), Convex ℝ W ∧
      (∀ y ∈ W, DifferentiableAt ℝ G.energy y ∧ DifferentiableAt ℝ (P G) y) ∧
      ∀ a ∈ W, ∀ y ∈ W, ∀ z ∈ W, 0 < Sd G.energy y ∧
        Vd (P G) z * Sd G.energy y - Sd (P G) z * (Vd G.energy y + P G a) < 0 := by
  let o := vs G base
  obtain ⟨V, ho, ha, he, _, hsign, _⟩ := gas.localLaw
  have e : ContDiffAt ℝ ∞ G.energy o := he.contDiffAt (ho.mem_nhds ha)
  have p := pressure_diff e
  have hs : 0 < Sd G.energy o := by
    have h : HasDerivAt (fun s => (o.1,s)) (0,1) o.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hd := ((e.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq o.2 h rfl).deriv
    unfold Sd
    rw [← hd]
    exact (hsign o ha).1
  have hv : Vd (P G) o < 0 := by
    rw [dV_eq (p.differentiableAt (by simp))]
    exact (hsign o ha).2.1
  have h0 : Vd G.energy o + P G o = 0 := by
    rw [dV_eq (e.differentiableAt (by simp))]
    exact add_neg_cancel _
  let b := (o,o,o)
  let F (q : Point × Point × Point) := Vd (P G) q.2.2 * Sd G.energy q.2.1 -
    Sd (P G) q.2.2 * (Vd G.energy q.2.1 + P G q.1)
  have hF : F b < 0 := by
    simpa [F, b, h0] using mul_neg_of_neg_of_pos hv hs
  have de := e.continuousAt_fderiv (by simp)
  have dp := p.continuousAt_fderiv (by simp)
  have hs' : ContinuousAt (Sd G.energy) o := de.clm_apply continuousAt_const
  have hF' : ContinuousAt F b := by
    have h₁ := de.comp_of_eq (continuousAt_snd (p := b)).fst rfl
    have h₂ := dp.comp_of_eq (continuousAt_snd (p := b)).snd rfl
    exact ((h₂.clm_apply continuousAt_const).mul (h₁.clm_apply continuousAt_const)).sub
      ((h₂.clm_apply continuousAt_const).mul ((h₁.clm_apply continuousAt_const).add
        (p.continuousAt.comp_of_eq (continuousAt_fst (p := b)) rfl)))
  have he' : ContDiffAt ℝ 1 G.energy o := e.of_le (by simp)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    (hF'.eventually (gt_mem_nhds hF))
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.mp
    ((he'.eventually (by simp)).and ((p.eventually (by simp)).and
      ((hs'.eventually (lt_mem_nhds hs)).and (ball_mem_nhds o hr))))
  refine ⟨ball o d, ball_mem_nhds o hd, convex_ball _ _, fun y hy =>
    ⟨(hd' hy).1.differentiableAt (by simp), (hd' hy).2.1.differentiableAt (by simp)⟩,
    fun a ha y hy z hz => ⟨(hd' hy).2.2.1, ?_⟩⟩
  apply hr' (show (a,y,z) ∈ ball b r from ?_)
  rw [mem_ball, Prod.dist_eq]
  refine max_lt (hd' ha).2.2.2 ?_
  rw [Prod.dist_eq]
  exact max_lt (hd' hy).2.2.2 (hd' hz).2.2.2

private theorem enthalpy {a x : State} {s : ℝ}
    (h : RankineHugoniot G a x s) (hs : s ≠ 0) :
    G.energy (vs G x) - G.energy (vs G a) + pressure a * (G.volumeAt x - G.volumeAt a) =
      (velocity x - velocity a)^2 / 2 := by
  unfold vs
  linear_combination h.hugoniot hs + (G.volumeAt x - G.volumeAt a) / 2 * h.momentum -
    (velocity x - velocity a) / 2 * h.mass

private theorem reverse_rh {x y : State} {s : ℝ} (h : RankineHugoniot G x y s) :
    RankineHugoniot G y x s :=
  ⟨by linear_combination -h.mass, by linear_combination -h.momentum,
    by linear_combination -h.energy⟩

private theorem secant_cancel {v S A B E F p k : ℝ}
    (hb : 0 < B) (hd : E * B - F * (A + p) < 0) (hk : 0 < k)
    (he : A * v + B * S + p * v = 0) (hp : E * v + F * S = k * v) :
    v = 0 ∧ S = 0 := by
  have h : (E * B - F * (A + p) - k * B) * v = 0 := by
    linear_combination B * hp - F * he
  have hv := (mul_eq_zero.mp h).resolve_left (sub_neg.mpr (hd.trans (mul_pos hk hb))).ne
  simp only [hv, mul_zero, zero_add, add_zero] at he
  exact ⟨hv, (mul_eq_zero.mp he).resolve_left hb.ne'⟩

/-- Local uniqueness uses just the gas law, the two RH systems and the
sign of the product of speeds. Both shocks are based at a common state,
which can also be their common right state by reversing both systems. -/
theorem shock_unique (gas : G.Regular base) :
    ∃ W ∈ 𝓝 base, ∀ a ∈ W, ∀ x ∈ W, ∀ y ∈ W, ∀ s t : ℝ, 0 < s * t →
      RankineHugoniot G a x s → RankineHugoniot G a y t → velocity x = velocity y → x = y := by
  obtain ⟨V, hv, cv, diff, hdet⟩ := secant_sign gas
  have hc : ContinuousAt (vs G) base :=
    (gas.chart.comp_of_eq (continuousAt_snd (p := base)) rfl).prodMk continuousAt_snd.snd
  let W := {x | vs G x ∈ V ∧ P G (vs G x) = pressure x}
  have hw : W ∈ 𝓝 base := by
    obtain ⟨_, _, _, _, _, _, inv⟩ := gas.localLaw
    filter_upwards [hc.preimage_mem_nhds hv, (continuousAt_snd (p := base)).tendsto.eventually inv]
      with x hx hx' using ⟨hx, hx'.2.2⟩
  refine ⟨W, hw, ?_⟩
  intro a ha x hx y hy s t hst h₁ h₂ hu
  obtain ⟨z, hz, he⟩ := secant (fun x hx => (diff x hx).1) cv hx.1 hy.1
  obtain ⟨w, hw, hp⟩ := secant (fun x hx => (diff x hx).2) cv hx.1 hy.1
  obtain ⟨hb, hd⟩ := hdet _ ha.1 z hz w hw
  have heq : G.energy (vs G y) - G.energy (vs G x) +
      pressure a * (G.volumeAt y - G.volumeAt x) = 0 := by
    have h := enthalpy h₁ (left_ne_zero_of_mul hst.ne')
    rw [hu] at h
    linear_combination enthalpy h₂ (right_ne_zero_of_mul hst.ne') - h
  have hpq : pressure y - pressure x = s * t * (G.volumeAt y - G.volumeAt x) := by
    have hm := h₁.momentum
    have hn := h₁.mass
    rw [hu] at hm hn
    linear_combination hm - h₂.momentum - s * h₂.mass + t * hn
  rw [he, ← ha.2] at heq
  rw [hy.2, hx.2] at hp
  obtain ⟨hv, hs⟩ := secant_cancel hb hd hst heq (hp.symm.trans hpq)
  change G.volumeAt y - G.volumeAt x = 0 at hv
  rw [hv, mul_zero] at hpq
  exact Prod.ext hu (Prod.ext (sub_eq_zero.mp hpq).symm (sub_eq_zero.mp hs).symm)

end ShockUniqueness

section Curves

variable {base : State} {a : LocalProfile.Curves G base} {R : RiemannSolver}

/-- Right end of the outgoing z curve through a prescribed left state. -/
def zEnd (a : LocalProfile.Curves G base) (q : ℝ × State) : State :=
  (velocity q.2 + q.1, pressure q.2 + a.z.dp q, entropy q.2 + a.z.ds q.1 q.2)

/-- Left end of the backward w curve through a prescribed right state. -/
def wStart (a : LocalProfile.Curves G base) (q : ℝ × State) : State :=
  (velocity q.2 - q.1, pressure q.2 - a.w.dp q, entropy q.2 - a.w.ds q.1 q.2)

/-- The physical content of the input curves. Only their own negative
branches have to solve RH. Exhaustion of admissible jumps is a theorem. -/
structure HugoniotCurves (a : LocalProfile.Curves G base) : Prop where
  z : ∀ᶠ q : ℝ × State in 𝓝 (0,base), q.1 < 0 →
    ∃ s < 0, RankineHugoniot G q.2 (zEnd a q) s
  w : ∀ᶠ q : ℝ × State in 𝓝 (0,base), q.1 < 0 →
    ∃ s > 0, RankineHugoniot G (wStart a q) q.2 s

private theorem ds_tendsto {m : ℝ} (b : LocalProfile.Curve base m) :
    Tendsto (fun q : ℝ × State => b.ds q.1 q.2) (𝓝 (0, base)) (𝓝 0) := by
  have hc : ContinuousAt (fun q : ℝ × State => Interaction.shock q.1) (0,base) := by
    unfold Interaction.shock
    fun_prop
  simpa [LocalProfile.Curve.ds, Interaction.shock] using
    (hc.tendsto.pow 3).mul b.cont.tendsto

private theorem ends_tendsto (a : LocalProfile.Curves G base) :
    Tendsto (zEnd a) (𝓝 (0,base)) (𝓝 base) ∧ Tendsto (wStart a) (𝓝 (0,base)) (𝓝 base) := by
  have hv := (continuousAt_snd (p := ((0 : ℝ),base))).fst.tendsto
  have hp := (continuousAt_snd (p := ((0 : ℝ),base))).snd.fst.tendsto
  have hs := (continuousAt_snd (p := ((0 : ℝ),base))).snd.snd.tendsto
  have hσ := (continuousAt_fst (p := ((0 : ℝ),base))).tendsto
  constructor
  · simpa [a.z.zero.self_of_nhds] using!
      (hv.add hσ).prodMk_nhds ((hp.add a.z.smooth.continuousAt.tendsto).prodMk_nhds
        (hs.add (ds_tendsto a.z)))
  · simpa [a.w.zero.self_of_nhds] using!
      (hv.sub hσ).prodMk_nhds ((hp.sub a.w.smooth.continuousAt.tendsto).prodMk_nhds
        (hs.sub (ds_tendsto a.w)))

private def du (q : State × State) := velocity q.2 - velocity q.1

private theorem du_tendsto (base : State) :
    Tendsto du (𝓝 (base,base)) (𝓝 0) := by
  have h : ContinuousAt du (base,base) := by unfold du velocity; fun_prop
  simpa [du] using h.tendsto

theorem HugoniotCurves.exhaust (ha : HugoniotCurves a) (gas : G.Regular base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), ∀ s : ℝ,
      RankineHugoniot G q.1 q.2 s → velocity q.2 < velocity q.1 →
        (s < 0 ∧ q.2 = zEnd a (velocity q.2 - velocity q.1,q.1)) ∨
        (0 < s ∧ q.1 = wStart a (velocity q.2 - velocity q.1,q.2)) := by
  obtain ⟨W, hw, uniq⟩ := shock_unique gas
  have hl := (continuousAt_fst (p := (base,base))).tendsto
  have hr := (continuousAt_snd (p := (base,base))).tendsto
  have hz := (du_tendsto base).prodMk_nhds hl
  have hω := (du_tendsto base).prodMk_nhds hr
  filter_upwards [hl.eventually hw, hr.eventually hw, hz.eventually ha.z, hω.eventually ha.w,
    hz.eventually ((ends_tendsto a).1.eventually hw),
    hω.eventually ((ends_tendsto a).2.eventually hw)] with q h₁ h₂ z w ez ew
  intro s rh drop
  rcases lt_trichotomy s 0 with hn | he | hp
  · obtain ⟨t, ht, hj⟩ := z (sub_neg.mpr drop)
    left
    exact ⟨hn, uniq _ h₁ _ h₂ _ ez s t (mul_pos_of_neg_of_neg hn ht) rh hj
      (by simp [zEnd, velocity])⟩
  · have hm := rh.mass
    rw [he, zero_mul] at hm
    exact False.elim (drop.ne (sub_eq_zero.mp hm.symm).symm)
  · obtain ⟨t, ht, hj⟩ := w (sub_neg.mpr drop)
    right
    exact ⟨hp, uniq _ h₂ _ h₁ _ ew s t (mul_pos hp ht) (reverse_rh rh) (reverse_rh hj)
      (by simp [wStart, velocity])⟩

/-- It suffices to test two candidate roots, zero and the full velocity
jump. These and the selected solver branch all approach zero. -/
private theorem roots (gas : G.Regular base) (sol : a.Solves R) :
    ∀ᶠ q : State × State in 𝓝 (base,base),
      (a.residual (q,0) = 0 → R.β q.1 q.2 = 0) ∧
      (a.residual (q,du q) = 0 → R.β q.1 q.2 = du q) := by
  obtain ⟨b, _, _, _, uniq⟩ := a.implicit_beta gas
  have hβ := tendsto_id.prodMk_nhds sol.small
  have h₀ : Tendsto (fun q => (q,(0 : ℝ))) (𝓝 (base,base)) (𝓝 ((base,base),0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hβ.eventually uniq, sol.pressure_jump, h₀.eventually uniq,
    (tendsto_id.prodMk_nhds (du_tendsto base)).eventually uniq] with q hq hp hz hw
  have he : b q = R.β q.1 q.2 := hq.mp (by
    simp only [LocalProfile.Curves.residual, id_eq, Function.uncurry, RiemannSolver.β, sub_sub_cancel]
    exact sub_eq_zero.mpr hp.symm)
  exact ⟨fun h => he.symm.trans (hz.mp h), fun h => he.symm.trans (hw.mp h)⟩

private theorem strengths (R : RiemannSolver) (l r : State) :
    R.α l r + R.β l r = velocity r - velocity l ∧
    R.sz l r + R.k l r + R.sw l r = entropy r - entropy l := by
  unfold RiemannSolver.α RiemannSolver.β RiemannSolver.k RiemannSolver.sz RiemannSolver.sw
  constructor <;> ring

/-- The physical curves select the whole three-wave solution at any
nearby compressive discontinuity. No condition on the flow occurs here. -/
theorem HugoniotCurves.single (ha : HugoniotCurves a) (gas : G.Regular base)
    (sol : a.Solves R) :
    ∀ᶠ q : State × State in 𝓝 (base,base), ∀ s : ℝ,
      RankineHugoniot G q.1 q.2 s → velocity q.2 ≤ velocity q.1 → Single R q.1 q.2 s := by
  obtain ⟨V, hV, _, _, law⟩ := gas.exists_shockProduction
  have hl := (continuousAt_fst (p := (base,base))).tendsto
  have hr := (continuousAt_snd (p := (base,base))).tendsto
  filter_upwards [ha.exhaust gas, roots gas sol, sol.contact gas, sol.z_jump, sol.w_jump,
    hl.eventually a.z.zero, hr.eventually a.w.zero, hl.eventually hV, hr.eventually hV]
    with q exhaust root contact hz hw ez ew h₁ h₂
  intro s rh hd
  obtain ⟨hs, hk⟩ := strengths R q.1 q.2
  rcases hd.eq_or_lt with he | drop
  · have hp : pressure q.2 = pressure q.1 :=
      sub_eq_zero.mp (rh.momentum.symm.trans (by rw [he, sub_self, mul_zero]))
    obtain ⟨hα, hβ, _, _, hcontact⟩ := contact he.symm hp.symm
    by_cases ht : entropy q.2 = entropy q.1
    · exact .zero (Prod.ext he.symm (Prod.ext hp.symm ht.symm)) hα
        (hcontact.trans (sub_eq_zero.mpr ht)) hβ
    obtain ⟨k, _, hf⟩ := law.factor h₁ h₂ rh
    rw [he, sub_self, zero_pow (by decide : 3 ≠ 0), mul_zero] at hf
    exact .contact (neg_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr ht)))
      he hp ht hα hcontact hβ
  rcases exhaust s rh drop with ⟨hn, hq⟩ | ⟨hp, hq⟩
  · have hd := congrArg pressure hq
    have he := congrArg entropy hq
    change pressure q.2 = pressure q.1 + a.z.dp (du q,q.1) at hd
    change entropy q.2 = entropy q.1 + a.z.ds (du q) q.1 at he
    have hβ := root.1 (by
      rw [LocalProfile.Curves.residual, sub_zero, ew, add_zero, hd, add_sub_cancel_left, du,
        sub_self])
    have hα : R.α q.1 q.2 = du q := (add_zero _).symm.trans ((congrArg (_ + ·) hβ.symm).trans hs)
    rw [hα] at hz
    have hsw := hw.trans (a.w.ds_rare hβ.ge _)
    exact .z hn drop hα (by linarith only [hk, he, hz, hsw]) hβ
  · have hd := congrArg pressure hq
    have he := congrArg entropy hq
    change pressure q.1 = pressure q.2 - a.w.dp (du q,q.2) at hd
    change entropy q.1 = entropy q.2 - a.w.ds (du q) q.2 at he
    have hβ := root.2 (by
      have hzero : velocity q.2 - du q - velocity q.1 = 0 := by unfold du; ring
      rw [LocalProfile.Curves.residual, hzero, ez, zero_add, hd, sub_sub_cancel, sub_self])
    have hα : R.α q.1 q.2 = 0 := by rw [hβ] at hs; exact add_eq_right.mp hs
    rw [hβ] at hw
    have hsz := hz.trans (a.z.ds_rare hα.ge _)
    exact .w hp drop hα (by linarith only [hk, he, hw, hsz]) hβ

/-- All local estimates and the jump classification on one closed ball. -/
structure Local (G : Gas) (R : RiemannSolver) (Ω : Set State) (c C B J M d : ℝ) : Prop where
  regular : ∀ x ∈ Ω, G.Regular x
  thermo : ∀ D : Diffuse, D.range ⊆ lift G '' Ω → (∀ᵐ z ∂D.μ, D.value z ∈ D.range) →
    Thermo G D
  law : ProductionLaw G Ω c C
  solver : SolverEstimates R Ω B J M d
  nonneg : 0 ≤ d
  classify : ∀ l ∈ Ω, ∀ r ∈ Ω, ∀ s, RankineHugoniot G l r s →
    velocity r ≤ velocity l → Single R l r s

theorem HugoniotCurves.localEstimates (ha : HugoniotCurves a) (gas : G.Regular base)
    (sol : a.Solves R) :
    ∃ r > 0, ∃ c C B J M d, Local G R (closedBall base r) c C B J M d ∧
      1 ≤ J ∧ 0 < M ∧ 1 ≤ d := by
  obtain ⟨r, hr, B, J, M, d, hj, hm, hd, hsol, hreg⟩ := SolverEstimates.of_curves gas sol
  obtain ⟨V, hv, c, C, law⟩ := gas.exists_shockProduction
  obtain ⟨r', hr', hthermo⟩ := exists_thermo gas
  obtain ⟨W, ho, hw, pair⟩ := exists_nhds_square (ha.single gas sol)
  obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds base hr) (inter_mem hv (inter_mem (ho.mem_nhds hw)
      (closedBall_mem_nhds base hr'))))
  have hsub : closedBall base δ ⊆ closedBall base r := fun _ hx => (sub hx).1
  refine ⟨δ,hδ,c,C,B,J,M,d,⟨fun x hx => (hreg x (hsub hx)).1, ?_, ?_,
    hsol.mono isClosed_closedBall hsub (zero_lt_one.trans_le hj) le_rfl le_rfl le_rfl le_rfl,
    zero_le_one.trans hd, ?_⟩,hj,hm,hd⟩
  · exact fun D hD => hthermo D (hD.trans (image_mono (fun _ hx => (sub hx).2.2.2)))
  · exact ⟨law.positive, law.upper_pos, fun hl hr =>
      law.factor (sub hl).2.1 (sub hr).2.1⟩
  · exact fun l hl r hr => pair (a := (l,r)) ⟨(sub hl).2.2.1, (sub hr).2.2.1⟩

end Curves

variable {R : RiemannSolver} {B J M d : ℝ}

/-- Shrink the state domain after the local constants have been chosen. -/
theorem Local.restrict (e : Local G R Ω c C B J M d) (hj : 0 < J)
    {V : Set State} (hc : IsClosed V) (hv : V ⊆ Ω) : Local G R V c C B J M d :=
  ⟨fun x hx => e.regular x (hv hx),
    fun D hd => e.thermo D (hd.trans (image_mono hv)),
    ⟨e.law.positive, e.law.upper_pos, fun hl hr => e.law.factor (hv hl) (hv hr)⟩,
    e.solver.mono hc hv hj le_rfl le_rfl le_rfl le_rfl, e.nonneg,
    fun l hl r hr => e.classify l (hv hl) r (hv hr)⟩

/-- A simultaneous statement about the physical speed and the solver,
before the choice of any observation measures or approximating runs. -/
structure Ordinary (G : Gas) (R : RiemannSolver) (Ω : Set State) (U : Flow)
    (speed : ScalarField) (t : ℝ) : Prop where
  physical : PhysicalSlice G Ω U speed t
  simple : Simple G R (U t)

/-- Transfer the classification to every real representative. In particular,
the speed at zero suffices for the acoustic atom recorded at one. -/
theorem Local.ordinary (e : Local G R Ω c C B J M d) (h : PhysicalSlice G Ω U speed t) :
    Ordinary G R Ω U speed t := by
  refine ⟨h, fun x => ?_⟩
  let k := ⌊x⌋
  have hx : x - (k : ℝ) ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hp (y : ℝ) : U t (y - k) = U t y := by
    simpa only [mul_one] using h.bv.1.sub_int_mul_eq (x := y) k
  have ht : Tendsto (fun y : ℝ => y - k) (𝓝[<] x) (𝓝[<] (x - k)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.sub continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact sub_lt_sub_right (show y < x from hy) _
  have hl : Function.leftLim (U t) x = Function.leftLim (U t) (x - k) :=
    leftLim_eq_of_tendsto (((Acoustic.tendsto_left h.bv _).comp ht).congr'
      (Eventually.of_forall hp))
  obtain ⟨rh, drop⟩ := h.jump _ hx
  rw [hl, ← hp x]
  exact ⟨_, rh, e.classify _ (SolverEstimates.traces e.solver.closed h.bv h.inside _)
    _ (h.inside _) _ rh drop⟩

/-- Measurements at this time can be constructed from the range and BV
alone. The atom conclusions also apply to any other bounds on this solver. -/
theorem Local.profile (e : Local G R Ω c C B J M d) (h : PhysicalSlice G Ω U speed t) :
    R.OnProfile (U t) B d :=
  e.solver.onProfile e.nonneg h.bv h.inside

/-- For the two directions the rarefaction measures are atomless and
dominated on every arc by the actual wave masses of the flow. -/
theorem Ordinary.directions (h : Ordinary G R Ω U speed t) (m : R.OnProfile (U t) B d) :
    NoAtoms (rarefaction m.acoustic.μz : Measure Circle) ∧
    NoAtoms (rarefaction m.acoustic.μw : Measure Circle) ∧
    (∀ j, WaveMass.amount (rarefaction m.acoustic.μz) j ≤ WaveMass.amount (R.W U t).z j) ∧
    (∀ j, WaveMass.amount (rarefaction m.acoustic.μw) j ≤ WaveMass.amount (R.W U t).w j) := by
  rw [m.W_eq]
  exact ⟨(h.simple.noAtoms m).1, (h.simple.noAtoms m).2,
    rarefaction_le _, rarefaction_le _⟩

/-- Exact good times on the cylinder. Only the BV chain rule, graph
coverage and the range of the precise representative enter from slicing. -/
theorem Slicing.ordinary (h : Slicing (augment G U) U graphs speed D T)
    (e : Local G R Ω c C B J M d) (hD : D.range ⊆ lift G '' Ω)
    (ht : 0 ≤ T) (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ Ω) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → Ordinary G R Ω U speed t ∧ graphs.Covers U t := by
  rw [← ae_restrict_iff' measurableSet_Icc]
  have hphys := h.physical (e.thermo D hD h.chain.inside) ht valid e.law
    e.solver.closed e.regular inside
  exact (hphys.mono fun _ hp => e.ordinary hp).and h.cover

/-- The slice field used by the production budget on any subwindow,
with time still measured in the original coordinates. -/
theorem Slicing.window (h : Slicing (augment G U) U graphs speed D T)
    (e : Local G R Ω c C B J M d) (hD : D.range ⊆ lift G '' Ω)
    (ht : 0 ≤ T) (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ Ω)
    {x w : ℝ} (hx : 0 ≤ x) (hw : x + w ≤ T) :
    ∀ᵐ t : ℝ, t ∈ Icc x (x+w) → PhysicalSlice G Ω U speed t ∧ graphs.Covers U t := by
  filter_upwards [h.ordinary e hD ht valid inside] with r hr
  intro hmem
  obtain ⟨ho, hg⟩ := hr ⟨hx.trans hmem.1, hmem.2.trans hw⟩
  exact ⟨ho.physical, hg⟩

/-- Atom conclusions for the selected solver at almost every time, uniform
in the certificates used to define its measures. -/
theorem Slicing.rarefactions (h : Slicing (augment G U) U graphs speed D T)
    (e : Local G R Ω c C B J M d) (hD : D.range ⊆ lift G '' Ω)
    (ht : 0 ≤ T) (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ Ω) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → R.OnProfile (U t) B d ∧
      ∀ b k, ∀ m : R.OnProfile (U t) b k,
        NoAtoms m.acoustic.μz.toJordanDecomposition.posPart ∧
        NoAtoms m.acoustic.μw.toJordanDecomposition.posPart ∧
        ∀ q : Circle, m.acoustic.μz.toJordanDecomposition.posPart {q} = 0 ∧
          m.acoustic.μw.toJordanDecomposition.posPart {q} = 0 := by
  filter_upwards [h.ordinary e hD ht valid inside] with t ho
  intro hT
  have ord := (ho hT).1
  exact ⟨e.profile ord.physical, fun _ _ m =>
    ⟨(ord.simple.noAtoms m).1, (ord.simple.noAtoms m).2, ord.simple.rarefaction_atoms m⟩⟩

/-- Constructor for the time choices of Remark 3.8. The interaction
and observation lists are supplied by the runs for each start. -/
def Slicing.times (h : Slicing (augment G U) U graphs speed D T)
    (e : Local G R Ω c C B J M d) (hD : D.range ⊆ lift G '' Ω)
    (ht : 0 ≤ T) (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ Ω)
    (events : ℝ → ℕ → ℝ) (obs : ℝ → ℕ → FiniteMeasure ℝ) : Sound.Times T where
  simple t := Ordinary G R Ω U speed t
  jumps := (h.ordinary e hD ht valid inside).mono fun _ h ho => (h ho).1
  interaction := events
  observation x n := obs x n
  finite _ _ := inferInstance
  pair _ _ := True
  available _ := Eventually.of_forall fun _ => trivial

/-- Simultaneous choice for the change measure and a countable family of
cut points. Almost every end time also avoids every finite run's events.
No enumeration of exceptional exact slices is needed. -/
theorem Slicing.weak_subsequence (h : Slicing (augment G U) U graphs speed D T)
    (e : Local G R Ω c C B J M d) (hD : D.range ⊆ lift G '' Ω)
    (ht : 0 ≤ T) (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (inside : ∀ t ∈ Icc 0 T, ∀ x, U t x ∈ Ω)
    {ι : Type*} [Countable ι] {τ : ℝ} {bound : NNReal}
    (Λ : ℕ → ι → FiniteMeasure (Icc τ (τ+1))) (events : ℕ → Finset ℝ)
    (cap : ∀ n i, (Λ n i).mass ≤ bound) :
    ∃ (σ : ℕ → ℕ) (L : ι → FiniteMeasure ℝ), StrictMono σ ∧
      (∀ i, Tendsto (fun n => (Λ (σ n) i).map Subtype.val) atTop (𝓝 (L i))) ∧
      ∀ᵐ t : ℝ, t ∈ Icc 0 T → Ordinary G R Ω U speed t ∧
        (∀ i, (L i : Measure ℝ) {t} = 0) ∧ ∀ n, t ∉ events n := by
  obtain ⟨σ, L, hσ, hL, hg⟩ := Limits.weak_subsequence Λ events cap
  refine ⟨σ, L, hσ, hL, ?_⟩
  filter_upwards [h.ordinary e hD ht valid inside, hg] with t ho hg'
  exact fun hT => ⟨(ho hT).1, hg'⟩

section Traces

/-! ### Direct use of the BV trace theorem

For a jump set with spatially oriented traces we can work directly with
length measure, without a graph enumeration or a diffuse chain rule. -/

/-- General jump slicing, with the two traces oriented in order of
increasing space. Only nontrivial spatial jumps need to be lifted. -/
structure JumpSlicing {X : Type*} [TopologicalSpace X] (u : ℝ → ℝ → X)
    (I : Set ℝ) (A : Set (ℝ × ℝ)) (left right : ℝ × ℝ → X) : Prop where
  measurable : MeasurableSet A
  traces : ∀ᵐ t : ℝ, t ∈ I → ∀ x ∈ Ico (0 : ℝ) 1,
    Function.leftLim (u t) x ≠ u t x →
      (t,x) ∈ A ∧ left (t,x) = Function.leftLim (u t) x ∧ right (t,x) = u t x

variable {I : Set ℝ} {A : Set (ℝ × ℝ)}

/-- Projection of a length-null set is Lebesgue null, regardless of
the cardinality or measurability of its projection. -/
theorem null_time_projection (h : Measure.hausdorffMeasure 1 A = 0) :
    volume (Prod.fst '' A) = 0 := by
  have hl : LipschitzWith 1 (@Prod.fst ℝ ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact le_max_left _ _
  simpa [h] using hl.hausdorffMeasure_image_le (d := 1) zero_le_one A

/-- Any length-a.e. law on the oriented spacetime traces holds
simultaneously at all jumps on almost every time slice. -/
theorem JumpSlicing.transfer {X : Type*} [TopologicalSpace X] {u : ℝ → ℝ → X}
    {left right : ℝ × ℝ → X} (h : JumpSlicing u I A left right)
    {P : ℝ × ℝ → X → X → Prop}
    (law : ∀ᵐ z ∂(Measure.hausdorffMeasure 1).restrict A, P z (left z) (right z)) :
    ∀ᵐ t : ℝ, t ∈ I → ∀ x ∈ Ico (0 : ℝ) 1, Function.leftLim (u t) x ≠ u t x →
      P (t,x) (Function.leftLim (u t) x) (u t x) := by
  rw [ae_restrict_iff' h.measurable, ae_iff] at law
  have he := null_time_projection law
  have ht : ∀ᵐ t : ℝ, t ∉ Prod.fst '' {z | ¬ (z ∈ A → P z (left z) (right z))} := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using he
  filter_upwards [h.traces, ht] with t htr hgood
  intro ti x hx hj
  obtain ⟨ha, hl, hr⟩ := htr ti x hx hj
  rw [← hl, ← hr]
  exact by_contra fun hn => hgood ⟨(t,x), fun h => hn (h ha), rfl⟩

variable {left right : ℝ × ℝ → State}

/-- Euler application with the Rankine--Hugoniot equations and entropy
sign given on the spacetime jump set. The speed is that of the normal
written as a positive multiple of (-speed, 1). -/
theorem JumpSlicing.physical (h : JumpSlicing U I A left right)
    (law : ProductionLaw G Ω c C) (hc : IsClosed Ω)
    (bv : ∀ t ∈ I, PeriodBV (U t)) (inside : ∀ t ∈ I, ∀ x, U t x ∈ Ω)
    (rh : ∀ᵐ z ∂(Measure.hausdorffMeasure 1).restrict A,
      Admissible G (left z) (right z) (speed z.1 z.2)) :
    ∀ᵐ t : ℝ, t ∈ I → PhysicalSlice G Ω U speed t := by
  filter_upwards [h.transfer (P := fun z l r => Admissible G l r (speed z.1 z.2)) rh]
    with t hj
  intro ht
  apply physicalSlice law hc (bv t ht) (inside t ht)
  intro x hx
  by_cases he : Function.leftLim (U t) x = U t x
  · rw [he]
    exact ⟨⟨by simp, by simp, by simp⟩, by simp⟩
  exact hj ht x hx he

theorem JumpSlicing.ordinary (h : JumpSlicing U I A left right)
    (e : Local G R Ω c C B J M d) (bv : ∀ t ∈ I, PeriodBV (U t))
    (inside : ∀ t ∈ I, ∀ x, U t x ∈ Ω)
    (rh : ∀ᵐ z ∂(Measure.hausdorffMeasure 1).restrict A,
      Admissible G (left z) (right z) (speed z.1 z.2)) :
    ∀ᵐ t : ℝ, t ∈ I → Ordinary G R Ω U speed t :=
  (h.physical e.law e.solver.closed bv inside rh).mono fun _ h ht => e.ordinary (h ht)

/-- Direct form of the good-time assertion. The radius and the profile
bounds are chosen before the flow, the jump set and the interval. -/
theorem HugoniotCurves.good_times {base : State} {a : LocalProfile.Curves G base}
    (ha : HugoniotCurves a) (gas : G.Regular base) (sol : a.Solves R) :
    ∃ δ > 0, ∃ B d, ∀ {U : Flow} {speed : ScalarField} {I : Set ℝ} {A : Set (ℝ × ℝ)}
      {left right : ℝ × ℝ → State}, JumpSlicing U I A left right →
      (∀ t ∈ I, PeriodBV (U t)) → (∀ t ∈ I, ∀ x, U t x ∈ closedBall base δ) →
      (∀ᵐ z ∂(Measure.hausdorffMeasure 1).restrict A,
        Admissible G (left z) (right z) (speed z.1 z.2)) →
      ∀ᵐ t : ℝ, t ∈ I → Ordinary G R (closedBall base δ) U speed t ∧
        ∃ m : R.OnProfile (U t) B d,
          NoAtoms m.acoustic.μz.toJordanDecomposition.posPart ∧
          NoAtoms m.acoustic.μw.toJordanDecomposition.posPart ∧
          ∀ q : Circle, m.acoustic.μz.toJordanDecomposition.posPart {q} = 0 ∧
            m.acoustic.μw.toJordanDecomposition.posPart {q} = 0 := by
  obtain ⟨δ, hδ, _, _, B, _, _, d, e, _⟩ := ha.localEstimates gas sol
  refine ⟨δ, hδ, B, d, ?_⟩
  intro U speed I A left right slicing bv inside rh
  filter_upwards [slicing.ordinary e bv inside rh] with t ht
  intro hI
  have ho := ht hI
  have m := e.profile ho.physical
  exact ⟨ho, m, (ho.simple.noAtoms m).1, (ho.simple.noAtoms m).2,
    ho.simple.rarefaction_atoms m⟩

end Traces

end PhysicalTimes
end PeriodicEuler
end
end
