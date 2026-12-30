-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PotentialLip

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Classical
namespace PeriodicEuler
namespace RunInput
open Localize

/-! # The pressure primitive on a lifted BV profile

Use the variation of the clamped pressure and the sign from its Jordan
decomposition. The coefficient multiplying this sign is the average
inverse speed along the pressure jump, with the diagonal included.
The scalar chain rule below uses one-sided limits and interval additivity.
-/

namespace BVPrimitive

variable {p : ℝ → ℝ}

/-- A measurable orientation of a real signed measure, also at its atoms. -/
def direction (μ : SignedMeasure ℝ) (x : ℝ) : ℝ :=
  if x ∈ μ.toJordanDecomposition.mutuallySingular.choose then -1 else 1

theorem direction_abs (μ : SignedMeasure ℝ) (x : ℝ) : |direction μ x| = 1 := by
  unfold direction
  split <;> norm_num

theorem direction_measurable (μ : SignedMeasure ℝ) : Measurable (direction μ) :=
  Measurable.ite μ.toJordanDecomposition.mutuallySingular.choose_spec.1
    measurable_const measurable_const

theorem direction_integrable (μ : SignedMeasure ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν] :
    Integrable (direction μ) ν := by
  apply Integrable.of_bound (direction_measurable μ).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, direction_abs]

theorem direction_integral (μ : SignedMeasure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in s, direction μ x ∂μ.totalVariation) = μ s := by
  let N := μ.toJordanDecomposition.mutuallySingular.choose
  obtain ⟨_, hp, hn⟩ := μ.toJordanDecomposition.mutuallySingular.choose_spec
  have pos : ∀ᵐ x ∂μ.toJordanDecomposition.posPart, direction μ x = 1 := by
    filter_upwards [show ∀ᵐ x ∂μ.toJordanDecomposition.posPart, x ∉ N by
      simpa [ae_iff] using hp] with x hx
    exact ite_eq_right hx
  have neg : ∀ᵐ x ∂μ.toJordanDecomposition.negPart, direction μ x = -1 := by
    filter_upwards [show ∀ᵐ x ∂μ.toJordanDecomposition.negPart, x ∈ N from
      ae_iff.mpr hn] with x hx
    exact ite_eq_left hx
  rw [SignedMeasure.totalVariation, Measure.restrict_add,
    integral_add_measure (direction_integrable μ) (direction_integrable μ),
    integral_congr_ae (ae_restrict_of_ae pos), integral_congr_ae (ae_restrict_of_ae neg),
    setIntegral_const, setIntegral_const, μ.apply_eq_posPart_real_sub_negPart_real hs]
  simp [sub_eq_add_neg]

private theorem interval_induction (P : ℝ → ℝ → Prop)
    (refl : ∀ x, P x x)
    (trans : ∀ x y z, x ≤ y → y ≤ z → P x y → P y z → P x z)
    (left : ∀ x, ∀ᶠ y in 𝓝[<] x, P y x)
    (right : ∀ x, ∀ᶠ y in 𝓝[>] x, P x y) {a b : ℝ} (hab : a ≤ b) : P a b := by
  let s := {x | P a x}
  refine mem_of_csSup_mem_of_forall_exists_gt (s := s) ?_ (refl a) hab ?_
  · let S := s ∩ Icc a b
    have hS : S.Nonempty := ⟨a, refl a, le_rfl, hab⟩
    obtain ⟨c, hc, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (left (sSup S))
    obtain ⟨y, hy, hcy⟩ := exists_lt_of_lt_csSup hS hc
    have hys := le_csSup (bddAbove_Icc.mono (show S ⊆ Icc a b from inter_subset_right)) hy
    rcases hys.eq_or_lt with he | hl
    · exact he ▸ (show y ∈ s from hy.1)
    · exact trans a y (sSup S) hy.2.1 hl.le hy.1 (h ⟨hcy, hl⟩)
  · rintro x ⟨hx, hax, hxb⟩
    obtain ⟨y, hy, hxy, hyb⟩ := ((right x).and
      ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hxb)))).exists
    exact ⟨y, trans a x y hax (le_of_lt hxy) hx hy, hxy, le_of_lt hyb⟩

private def ErrorBound (μ : SignedMeasure ℝ) (g φ : ℝ → ℝ) (ε : ℝ)
    (s : Set ℝ) (u v : ℝ) : Prop :=
  |(∫ t in s, g t ∂μ.totalVariation) - (φ v - φ u)| ≤ ε * μ.totalVariation.real s

private theorem ErrorBound.add {μ : SignedMeasure ℝ} {g φ : ℝ → ℝ} {ε u v w : ℝ}
    {s t : Set ℝ} (hs : ErrorBound μ g φ ε s u v) (ht : ErrorBound μ g φ ε t v w)
    (hi : Integrable g μ.totalVariation) (hd : Disjoint s t) (hm : MeasurableSet t) :
    ErrorBound μ g φ ε (s ∪ t) u w := by
  unfold ErrorBound at *
  rw [setIntegral_union hd hm hi.integrableOn hi.integrableOn, measureReal_union hd hm, mul_add,
    show φ w - φ u = (φ v - φ u) + (φ w - φ v) by ring, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hs ht)

private theorem error_of_close {μ : SignedMeasure ℝ} {g φ : ℝ → ℝ} {ε u v k : ℝ}
    {s : Set ℝ} (hi : Integrable g μ.totalVariation) (hs : MeasurableSet s)
    (hd : μ s = v - u) (hk : k * (v - u) = φ v - φ u)
    (h : ∀ x ∈ s, |g x - k * direction μ x| ≤ ε) :
    ErrorBound μ g φ ε s u v := by
  unfold ErrorBound
  rw [← hk, ← hd, ← direction_integral μ hs, ← integral_const_mul,
    ← integral_sub hi.integrableOn ((direction_integrable μ).const_mul k), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx => by
    rw [Real.norm_eq_abs]
    exact h x hx

/-- Scalar Stieltjes chain rule for a continuous divided difference.
At a jump it uses both traces. Off the jumps it uses the diagonal.

On a sufficiently short interval to either side of a point, the secants
are within ε of the secant between the endpoints. On the left we first
remove the final atom and use the left pressure as the endpoint. Adding
the atom back is exact. The error is bounded by ε times the variation,
so the same estimate holds on arbitrary intervals by additivity. -/
theorem chain (hp : BoundedVariationOn p univ)
    (hr : ∀ x, ContinuousWithinAt p (Ici x) x)
    (φ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry k))
    (hk : ∀ u v, k u v * (v-u) = φ v - φ u)
    (hi : Integrable (fun t => k (Function.leftLim p t) (p t) * direction hp.vectorMeasure t)
      (SignedMeasure.totalVariation hp.vectorMeasure)) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioc a b, k (Function.leftLim p t) (p t) * direction hp.vectorMeasure t
      ∂(SignedMeasure.totalVariation hp.vectorMeasure)) = φ (p b) - φ (p a) := by
  let μ : SignedMeasure ℝ := hp.vectorMeasure
  let l := Function.leftLim p
  let g := fun t => k (l t) (p t) * direction μ t
  change Integrable g μ.totalVariation at hi
  suffices h : ∀ ε > 0, ErrorBound μ g φ ε (Ioc a b) (p a) (p b) by
    have lim : Tendsto (fun ε => ε * μ.totalVariation.real (Ioc a b))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).mul_const
          (μ.totalVariation.real (Ioc a b))
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact ge_of_tendsto lim (Eventually.mono self_mem_nhdsWithin fun ε hε => h ε hε)
  intro ε hε
  have near {f : Filter ℝ} {u v : ℝ → ℝ} {q : ℝ} (hu : Tendsto u f (𝓝 q))
      (hv : Tendsto v f (𝓝 q)) : ∀ᶠ t in f, dist (k (u t) (v t)) (k q q) < ε / 2 :=
    Metric.tendsto_nhds.mp ((hc.tendsto _).comp (hu.prodMk_nhds hv)) _ (half_pos hε)
  have close {t q d : ℝ} (ht : dist (k (l t) (p t)) (k q q) < ε / 2)
      (hd : dist d (k q q) < ε / 2) : |g t - d * direction μ t| ≤ ε := by
    unfold g
    rw [← sub_mul, abs_mul, direction_abs, mul_one, ← Real.dist_eq]
    exact (dist_triangle_right _ _ (k q q)).trans (by linarith)
  apply interval_induction (fun x y => ErrorBound μ g φ ε (Ioc x y) (p x) (p y)) _ _ _ _ hab
  · intro x
    simp [ErrorBound]
  · intro x y z hxy hyz h₁ h₂
    rw [← Ioc_union_Ioc_eq_Ioc hxy hyz]
    exact h₁.add h₂ hi (by simp) measurableSet_Ioc
  · intro x
    have hl : Tendsto l (𝓝[<] x) (𝓝 (l x)) :=
      (hp.continuousWithinAt_leftLim.mono Iio_subset_Iic_self).tendsto
    obtain ⟨c, hc', h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (near hl (hp.tendsto_leftLim x))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds hc'), near (hp.tendsto_leftLim x) tendsto_const_nhds] with y hy hcy hy'
    have hyx : y < x := hy
    rw [← Ioo_union_Icc_eq_Ioc hyx le_rfl, Icc_self]
    have main : ErrorBound μ g φ ε (Ioo y x) (p y) (l x) := by
      refine error_of_close hi measurableSet_Ioo ?_ (hk _ _) ?_
      · rw [show μ = hp.vectorMeasure from rfl, hp.vectorMeasure_Ioo hyx, (hr y).rightLim_eq]
      · exact fun t ht => close (h ⟨lt_trans hcy ht.1, ht.2⟩) hy'
    have jump : ErrorBound μ g φ ε {x} (l x) (p x) := by
      refine error_of_close hi (measurableSet_singleton _) ?_ (hk _ _) ?_
      · rw [show μ = hp.vectorMeasure from rfl, hp.vectorMeasure_singleton, (hr x).rightLim_eq]
      · rintro t rfl
        simpa [g] using hε.le
    exact main.add jump hi (by simp) (measurableSet_singleton _)
  · intro x
    have hp' : Tendsto p (𝓝[>] x) (𝓝 (p x)) := ((hr x).mono Ioi_subset_Ici_self).tendsto
    have hl : Tendsto l (𝓝[>] x) (𝓝 (p x)) := by
      have ht := hp.leftLim.tendsto_rightLim x
      rwa [rightLim_leftLim (hp.tendsto_rightLim x), (hr x).rightLim_eq] at ht
    obtain ⟨c, hc', h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (near hl hp')
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hc'), near tendsto_const_nhds hp'] with y hy hyc hy'
    refine error_of_close hi measurableSet_Ioc ?_ (hk _ _) ?_
    · rw [show μ = hp.vectorMeasure from rfl, hp.vectorMeasure_Ioc (le_of_lt hy),
        (hr y).rightLim_eq, (hr x).rightLim_eq]
    · exact fun t ht => close (h ⟨ht.1, lt_of_le_of_lt ht.2 hyc⟩) hy'

variable {F : RiemannSolver} {base : State} {b C : ℝ}

/-- The two frozen coordinates are projected to the working box. -/
def point (base : State) (b r q : ℝ) : State :=
  (velocity base, clip (pressure base) b q, clip (entropy base) b r)

theorem point_mem (base : State) (hb : 0 ≤ b) (r q : ℝ) :
    point base b r q ∈ closedBall base b := by
  apply mem_closedBall.mpr
  change max (dist (velocity base) (velocity base))
    (max (dist (clip (pressure base) b q) (pressure base))
      (dist (clip (entropy base) b r) (entropy base))) ≤ b
  rw [dist_self]
  exact max_le hb (max_le (clip_dist _ _ hb) (clip_dist _ _ hb))

def coeff (F : RiemannSolver) (base : State) (b r q : ℝ) : ℝ :=
  (F.speed (point base b r q))⁻¹

/-- Average along a pressure segment. The same definition works for a
zero jump and for either orientation of a nonzero jump. -/
def secant (F : RiemannSolver) (base : State) (b u v r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, coeff F base b r ((v-u)*t + u)

theorem secant_self (F : RiemannSolver) (base : State) (b u r : ℝ) :
    secant F base b u u r = coeff F base b r u := by
  simp [secant]

/-- Integrate the clipped coefficient on the whole line to keep a continuous
secant at both boundaries. Only the values in the box enter the slice. -/
private def primitive (F : RiemannSolver) (base : State) (b r p : ℝ) : ℝ :=
  ∫ q in pressure base..p, coeff F base b r q

private theorem primitive_eq {p : ℝ} (F : RiemannSolver) (base : State)
    (hp : |p - pressure base| ≤ b) (r : ℝ) :
    primitive F base b r p = localPotential F base b p r := by
  unfold primitive localPotential potential
  rw [clip_eq hp]
  apply intervalIntegral.integral_congr
  intro q hq
  have h : |q - pressure base| ≤ b := by
    rw [abs_le] at hp ⊢
    rcases Set.mem_uIcc.mp hq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [coeff, point, clip_eq h]

variable (hb : 0 ≤ b) (hC : 0 ≤ C)
  (hl : ∀ x ∈ closedBall base b, ∀ y ∈ closedBall base b,
    |(F.speed x)⁻¹ - (F.speed y)⁻¹| ≤ C * dist x y)

include hC hl in
private theorem continuous_inv :
    ContinuousOn (fun x => (F.speed x)⁻¹) (closedBall base b) := by
  have h : LipschitzOnWith ⟨C,hC⟩ (fun x => (F.speed x)⁻¹) (closedBall base b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    exact hl x hx y hy
  exact h.continuousOn

include hb hC hl

private theorem continuous_coeff : Continuous (Function.uncurry (coeff F base b)) := by
  have hc : Continuous (fun x : ℝ × ℝ => point base b x.1 x.2) := by
    unfold point clip
    fun_prop
  exact (continuous_inv hC hl).comp_continuous hc fun x => point_mem base hb x.1 x.2

theorem continuous_secant :
    Continuous (fun x : ℝ × ℝ × ℝ => secant F base b x.1 x.2.1 x.2.2) := by
  let f := fun (x : ℝ × ℝ × ℝ) (t : ℝ) => coeff F base b x.2.2 ((x.2.1 - x.1)*t + x.1)
  have hf : Continuous (Function.uncurry f) :=
    (continuous_coeff hb hC hl).comp (show Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ =>
      (x.1.2.2, (x.1.2.1 - x.1.1)*x.2 + x.1.1)) by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

private theorem secant_mul (r u v : ℝ) :
    secant F base b u v r * (v-u) = primitive F base b r v - primitive F base b r u := by
  have hc : Continuous (coeff F base b r) :=
    (continuous_coeff hb hC hl).comp (continuous_const.prodMk continuous_id)
  unfold secant primitive
  rw [mul_comm, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add (coeff F base b r),
    mul_zero, zero_add, mul_one, sub_add_cancel, eq_sub_iff_add_eq, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))

theorem secant_mul_box {u v : ℝ} (hu : |u - pressure base| ≤ b)
    (hv : |v - pressure base| ≤ b) (r : ℝ) :
    secant F base b u v r * (v-u) =
      localPotential F base b v r - localPotential F base b u r := by
  rw [secant_mul hb hC hl, primitive_eq F base hv, primitive_eq F base hu]

theorem secant_lip (u v r s : ℝ) :
    |secant F base b u v r - secant F base b u v s| ≤ C * |r-s| := by
  have hi (w : ℝ) :
      IntervalIntegrable (fun t => coeff F base b w ((v-u)*t+u)) volume 0 1 :=
    ((continuous_coeff hb hC hl).comp (show Continuous (fun t : ℝ => (w, (v-u)*t+u))
      by fun_prop)).intervalIntegrable _ _
  have h (q : ℝ) : ‖coeff F base b r q - coeff F base b s q‖ ≤ C * |r-s| := by
    rw [Real.norm_eq_abs]
    refine (hl _ (point_mem base hb r q) _ (point_mem base hb s q)).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    have hc : LipschitzWith 1 (clip (entropy base) b) :=
      (LipschitzWith.id.min_const _).const_max _
    simp only [point, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hc.dist_le_mul r s
  rw [secant, secant, ← intervalIntegral.integral_sub (hi r) (hi s), ← Real.norm_eq_abs]
  simpa only [sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun t => coeff F base b r ((v-u)*t+u) -
        coeff F base b s ((v-u)*t+u)) fun t _ => h ((v-u)*t+u))

private theorem bounded_secant : ∃ M, ∀ u v r, ‖secant F base b u v r‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall base b).exists_bound_of_continuousOn
    (continuous_inv hC hl)
  refine ⟨M, fun u v r => ?_⟩
  unfold secant
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M) (fun t _ => hM _ (point_mem base hb r ((v-u)*t+u)))).trans ?_
  simp

omit hb hC hl

variable {u : Profile}

/-- The pressure on the lift used by `Density.slice`. -/
def onLift (u : Profile) (z : ℝ) : ℝ → ℝ :=
  (pressure ∘ u) ∘ clampAt z (z+1)

theorem bv (hu : PeriodBV u) (z : ℝ) : BoundedVariationOn (onLift u z) univ := by
  have h : BoundedVariationOn (u ∘ clampAt z (z+1)) univ := by
    unfold BoundedVariationOn
    rw [variation_clamp u (by linarith), variation_one hu.1]
    exact hu.2.2
  have lip : LipschitzWith 1 pressure := by
    simpa only [one_mul] using!
      (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ))
  exact lip.comp_boundedVariationOn h

theorem right (hu : PeriodBV u) (z x : ℝ) :
    ContinuousWithinAt (onLift u z) (Ici x) x := by
  have hc : Continuous (clampAt z (z+1)) := by unfold clampAt; fun_prop
  exact ((Acoustic.pressure_bv hu).2.1 _).comp hc.continuousWithinAt
    (fun _ hy => clamp_mono _ _ hy)

theorem measurable_leftEntropy (hu : PeriodBV u) (z : ℝ) :
    Measurable (leftEntropy u z) := by
  have hm : Measurable u := by
    have he : u = Acoustic.trace u ∘ (fun t : ℝ => (t : Circle)) :=
      funext fun x => (Acoustic.trace_coe hu x).symm
    rw [he]
    exact (Acoustic.measurable_trace hu).comp AddCircle.measurable_mk'
  have hlim : Measurable (Function.leftLim u) := by
    apply measurable_of_tendsto_metrizable' (f := fun t x : ℝ => u (x+t)) (𝓝[<] (0 : ℝ))
    · exact fun t => hm.comp (measurable_id.add measurable_const)
    · apply tendsto_pi_nhds.mpr
      intro x
      have ht : Tendsto (fun t : ℝ => x + t) (𝓝[<] (0 : ℝ)) (𝓝[<] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have ha : Continuous (fun t : ℝ => x + t) := by fun_prop
          simpa only [add_zero] using (ha.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with t ht using add_lt_of_neg_right x ht
      exact (Acoustic.tendsto_left hu x).comp ht
  have hc : Continuous (clampAt z (z+1)) := by unfold clampAt; fun_prop
  exact (measurable_snd.comp measurable_snd).comp (hlim.comp hc.measurable)

/-- Signed pressure increments on the line, retaining the atom at `z+1`. -/
def dp (hu : PeriodBV u) (z : ℝ) : SignedMeasure ℝ := (bv hu z).vectorMeasure

theorem dp_Ioc (hu : PeriodBV u) (z : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    dp hu z (Ioc x y) = onLift u z y - onLift u z x := by
  rw [dp, BoundedVariationOn.vectorMeasure_Ioc _ hxy, (right hu z y).rightLim_eq,
    (right hu z x).rightLim_eq]

theorem dp_singleton (hu : PeriodBV u) (z x : ℝ) :
    dp hu z {x} = onLift u z x - Function.leftLim (onLift u z) x := by
  rw [dp, BoundedVariationOn.vectorMeasure_singleton, (right hu z x).rightLim_eq]

/-- A single density for all frozen entropies. The sign is relative to
pressure variation. `Density.slice` evaluates it at `leftEntropy u z`. -/
def density (F : RiemannSolver) (base : State) (b : ℝ) (hu : PeriodBV u) (z : ℝ) :
    Density where
  W := ⟨(dp hu z).totalVariation, inferInstance⟩
  value x r := secant F base b (Function.leftLim (onLift u z) x) (onLift u z x) r *
    direction (dp hu z) x

theorem oscillation (F : RiemannSolver) (base : State) (b : ℝ) (hu : PeriodBV u) (z : ℝ)
    {x y : ℝ} (hxy : x ≤ y) :
    |((density F base b hu z).slice u z).p y - ((density F base b hu z).slice u z).p x| ≤
      ((density F base b hu z).slice u z).W.real (Ioc x y) := by
  change |onLift u z y - onLift u z x| ≤ (dp hu z).totalVariation.real (Ioc x y)
  rw [← dp_Ioc hu z hxy, ← direction_integral _ measurableSet_Ioc, ← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const (C := 1) (measure_lt_top _ _)
    (fun x _ => by rw [Real.norm_eq_abs, direction_abs])).trans (one_mul _).le

private theorem coordinates {v : State} (hv : v ∈ closedBall base b) :
    |pressure v - pressure base| ≤ b ∧ |entropy v - entropy base| ≤ b := by
  rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hv
  simpa only [pressure, entropy, Real.dist_eq] using hv.2

theorem left_onLift (hu : PeriodBV u) {z x : ℝ} (hx : x ∈ Ioc z (z+1)) :
    Function.leftLim (onLift u z) x = pressure (Function.leftLim u x) := by
  have hc : Continuous pressure := continuous_fst.comp continuous_snd
  apply leftLim_eq_of_tendsto
  refine ((hc.tendsto _).comp (Acoustic.tendsto_left hu x)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin]
    with t ht htx
  have he : t ∈ Icc z (z+1) := ⟨ht.le, (show t < x from htx).le.trans hx.2⟩
  simp only [onLift, Function.comp_apply, clamp_eq he]

/-- At a point without a pressure jump the coefficient is the inverse
speed at the right pressure and the left entropy. -/
theorem density_diagonal (F : RiemannSolver) (hu : PeriodBV u)
    (inside : ∀ x, u x ∈ closedBall base b) {z x : ℝ} (hx : x ∈ Ioc z (z+1))
    (he : pressure (Function.leftLim u x) = pressure (u x)) :
    (density F base b hu z).value x (leftEntropy u z x) =
      (F.speed (velocity base, pressure (u x), entropy (Function.leftLim u x)))⁻¹ *
        direction (dp hu z) x := by
  have hL := isClosed_closedBall.mem_of_tendsto (Acoustic.tendsto_left hu x)
    (Eventually.of_forall inside)
  have hr : onLift u z x = pressure (u x) :=
    congrArg (pressure ∘ u) (clamp_eq (Ioc_subset_Icc_self hx))
  simp only [density, left_onLift hu hx, hr, he, secant_self, coeff, point, leftEntropy,
    clamp_eq (Ioc_subset_Icc_self hx), clip_eq (coordinates (inside x)).1,
    clip_eq (coordinates hL).2]

include hb hC hl

/-- The singleton integral is exactly the potential jump at left entropy.
The formula includes a jump across the right endpoint of the lift. -/
theorem integral_singleton (hu : PeriodBV u) (inside : ∀ x, u x ∈ closedBall base b)
    {z x : ℝ} (hx : x ∈ Ioc z (z+1)) :
    let v := (density F base b hu z).slice u z
    v.integral v.S {x} =
      potential F base (pressure (u x)) (entropy (Function.leftLim u x)) -
      potential F base (pressure (Function.leftLim u x)) (entropy (Function.leftLim u x)) := by
  let r := entropy (Function.leftLim u x)
  let k := secant F base b (pressure (Function.leftLim u x)) (pressure (u x)) r
  have hr : onLift u z x = pressure (u x) :=
    congrArg (pressure ∘ u) (clamp_eq (Ioc_subset_Icc_self hx))
  have hL := isClosed_closedBall.mem_of_tendsto (Acoustic.tendsto_left hu x)
    (Eventually.of_forall inside)
  have hs : leftEntropy u z x = r :=
    congrArg (entropy ∘ Function.leftLim u) (clamp_eq (Ioc_subset_Icc_self hx))
  have h := secant_mul_box hb hC hl (coordinates hL).1 (coordinates (inside x)).1 r
  rw [localPotential_eq F base (coordinates (inside x)).1 (coordinates hL).2,
    localPotential_eq F base (coordinates hL).1 (coordinates hL).2] at h
  change (∫ t in ({x} : Set ℝ), (density F base b hu z).value t (leftEntropy u z t)
    ∂(dp hu z).totalVariation) = _
  calc
    _ = ∫ t in ({x} : Set ℝ), k * direction (dp hu z) t ∂(dp hu z).totalVariation := by
      apply setIntegral_congr_fun (measurableSet_singleton _)
      rintro t rfl
      simp only [density, left_onLift hu hx, hr, hs, k]
    _ = _ := by
      rw [integral_const_mul, direction_integral _ (measurableSet_singleton _),
        dp_singleton, left_onLift hu hx, hr]
      exact h

theorem integrable (hu : PeriodBV u) (z : ℝ) {S : ℝ → ℝ} (hs : Measurable S) :
    Integrable (fun x => (density F base b hu z).value x (S x)) (dp hu z).totalVariation := by
  obtain ⟨M,hM⟩ := bounded_secant hb hC hl
  have hm := (continuous_secant hb hC hl).measurable.comp
    ((bv hu z).leftLim.measurable.prodMk ((bv hu z).measurable.prodMk hs))
  apply Integrable.of_bound (hm.mul (direction_measurable (dp hu z))).aestronglyMeasurable M
  refine Eventually.of_forall fun x => ?_
  rw [Pi.mul_apply, Function.comp_apply, norm_mul, Real.norm_eq_abs (direction _ _),
    direction_abs, mul_one]
  exact hM _ _ _

theorem pressure_primitive (hu : PeriodBV u) (inside : ∀ x, u x ∈ closedBall base b) (z : ℝ) :
    Limits.Primitive ((density F base b hu z).slice u z) (localPotential F base b) C := by
  have hp (x : ℝ) : |onLift u z x - pressure base| ≤ b :=
    (coordinates (inside (clampAt z (z+1) x))).1
  refine ⟨integrable hb hC hl hu z (measurable_leftEntropy hu z),
    fun r => integrable hb hC hl hu z (measurable_const (a := r)), ?_, ?_⟩
  · intro r x y hxy _
    have hc : Continuous (Function.uncurry (fun a d => secant F base b a d r)) :=
      (continuous_secant hb hC hl).comp (show Continuous (fun x : ℝ × ℝ => (x.1, x.2, r))
        by fun_prop)
    have eq := chain (bv hu z) (right hu z) (primitive F base b r) _ hc
      (secant_mul hb hC hl r) (integrable hb hC hl hu z (measurable_const (a := r))) hxy.le
    rw [primitive_eq F base (hp y), primitive_eq F base (hp x)] at eq
    exact eq
  · intro x r
    simp only [Density.slice, density, ← sub_mul, abs_mul, direction_abs, mul_one]
    exact secant_lip hb hC hl _ _ _ _

/-- Existence form of the two pressure estimates, using the same density. -/
theorem exists_pressure_primitive (hu : PeriodBV u) (inside : ∀ x, u x ∈ closedBall base b)
    (z : ℝ) :
    ∃ D : Density, Limits.Primitive (D.slice u z) (localPotential F base b) C ∧
      ∀ x y : ℝ, x < y → y - x ≤ 1 →
        |(D.slice u z).p y - (D.slice u z).p x| ≤ (D.slice u z).W.real (Ioc x y) :=
  ⟨density F base b hu z, pressure_primitive hb hC hl hu inside z,
    fun _ _ hxy _ => oscillation F base b hu z hxy.le⟩

end BVPrimitive
end RunInput
end PeriodicEuler
end
end
