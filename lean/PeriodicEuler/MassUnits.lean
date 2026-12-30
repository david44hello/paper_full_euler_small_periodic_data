-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

/-!
# Change of mass and time units

In the mass coordinate a period of mass `P` amounts to using the same
factor for time and mass. The period is kept explicit in the test
functions, the two traces and the local integrability requirements.
-/

/-- Both endpoints are included to count the jump at the cut. -/
def PeriodBVAt {X : Type*} [MetricSpace X] (P : ℝ) (f : ℝ → X) : Prop :=
  Function.Periodic f P ∧ (∀ x, ContinuousWithinAt f (Ici x) x) ∧
    BoundedVariationOn f (Icc 0 P)

def VarLeAt {X : Type*} [MetricSpace X] (P : ℝ) (f : ℝ → X) (b : ℝ) : Prop :=
  0 ≤ b ∧ eVariationOn f (Icc 0 P) ≤ ENNReal.ofReal b

def SmallAt (P : ℝ) (base : State) (u : Profile) (δ : ℝ) : Prop :=
  PeriodBVAt P u ∧ (∀ x, dist (u x) base ≤ δ) ∧ VarLeAt P u δ

/-- Use the original mass and time units for a solution given in unit periods. -/
def massRescale {X : Type*} (P : ℝ) (U : ℝ → ℝ → X) : ℝ → ℝ → X :=
  fun t m => U (t / P) (m / P)

variable {P T b δ C : ℝ} {G : Gas} {base : State} {u : Profile} {U : Flow}

section Variation
variable {X : Type*} [MetricSpace X] {f : ℝ → X}

/-- Increasing reparametrization preserves the entire variation, including at the cut. -/
theorem eVariationOn_mass_div (hP : 0 < P) (f : ℝ → X) :
    eVariationOn (fun m => f (m / P)) (Icc 0 P) = eVariationOn f (Icc 0 1) := by
  let e := OrderIso.divRight₀ P hP
  change eVariationOn (f ∘ e) _ = _
  rw [eVariationOn.comp_eq_of_monotoneOn f e (e.monotone.monotoneOn _), e.image_Icc]
  change eVariationOn f (Icc (0 / P) (P / P)) = _
  rw [zero_div, div_self hP.ne']

theorem eVariationOn_mass_mul (hP : 0 < P) (f : ℝ → X) :
    eVariationOn (fun x => f (P * x)) (Icc 0 1) = eVariationOn f (Icc 0 P) := by
  let e := OrderIso.mulLeft₀ P hP
  change eVariationOn (f ∘ e) _ = _
  rw [eVariationOn.comp_eq_of_monotoneOn f e (e.monotone.monotoneOn _), e.image_Icc]
  change eVariationOn f (Icc (P * 0) (P * 1)) = _
  rw [mul_zero, mul_one]

theorem PeriodBV.rescaleMass (hf : PeriodBV f) (hP : 0 < P) :
    PeriodBVAt P (fun m => f (m / P)) := by
  refine ⟨fun m => ?_, fun m => ?_, ?_⟩
  · simpa only [add_div, div_self hP.ne'] using hf.1 (m / P)
  · exact (hf.2.1 (m / P)).comp (f := fun y => y / P) (continuousWithinAt_id.div_const P)
      (fun _ hx => div_le_div_of_nonneg_right hx hP.le)
  · rw [BoundedVariationOn, eVariationOn_mass_div hP]
    exact hf.2.2

theorem VarLe.rescaleMass (hf : VarLe f b) (hP : 0 < P) :
    VarLeAt P (fun m => f (m / P)) b := by
  rw [VarLeAt, eVariationOn_mass_div hP]
  exact hf

theorem PeriodBVAt.unit (hf : PeriodBVAt P f) (hP : 0 < P) :
    PeriodBV (fun x => f (P * x)) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · simpa only [mul_add, mul_one] using hf.1 (P * x)
  · exact (hf.2.1 (P * x)).comp (f := fun y => P * y)
      (continuousWithinAt_const.mul continuousWithinAt_id)
      (fun _ hx => mul_le_mul_of_nonneg_left hx hP.le)
  · rw [BoundedVariationOn, eVariationOn_mass_mul hP]
    exact hf.2.2

theorem VarLeAt.unit (hf : VarLeAt P f b) (hP : 0 < P) :
    VarLe (fun x => f (P * x)) b := by
  rw [VarLe, eVariationOn_mass_mul hP]
  exact hf

theorem SmallAt.unit (hu : SmallAt P base u δ) (hP : 0 < P) :
    Small base (fun x => u (P * x)) δ :=
  ⟨hu.1.unit hP, fun x => hu.2.1 (P * x), hu.2.2.unit hP⟩

end Variation

def TestAt (P : ℝ) (φ : ScalarField) : Prop :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ ∀ t, Function.Periodic (φ t) P

def pairingAt (P : ℝ) (f φ : ScalarField) (t : ℝ) : ℝ :=
  ∫ m in (0 : ℝ)..P, f t m * φ t m

def weakIntegralAt (P : ℝ) (f flux φ : ScalarField) (T : ℝ) : ℝ :=
  (∫ m in (0 : ℝ)..P, ∫ t in (0 : ℝ)..T, f t m * deriv (fun r => φ r m) t) +
  (∫ t in (0 : ℝ)..T, ∫ m in (0 : ℝ)..P, flux t m * deriv (φ t) m)

def ConservesAt (P : ℝ) (f flux : ScalarField) (T : ℝ) : Prop :=
  ∀ φ, TestAt P φ → pairingAt P f φ T - pairingAt P f φ 0 = weakIntegralAt P f flux φ T

def BalanceAt (P : ℝ) (G : Gas) (U : Flow) (T : ℝ) : Prop :=
  ConservesAt P (field U G.volumeAt) (field U (fun z => -velocity z)) T ∧
  ConservesAt P (field U velocity) (field U pressure) T ∧
  ConservesAt P (field U G.energyAt) (field U (fun z => pressure z * velocity z)) T ∧
  ∀ φ, TestAt P φ → (∀ t m, 0 ≤ φ t m) →
    weakIntegralAt P (field U entropy) (fun _ _ => 0) φ T ≤
      pairingAt P (field U entropy) φ T - pairingAt P (field U entropy) φ 0

def LocalFieldsAt (P : ℝ) (G : Gas) (U : Flow) (T : ℝ) : Prop :=
  ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)),
    IntegrableOn (Function.uncurry (field U f)) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) P) ∧
    ∀ t ∈ Icc 0 T, IntegrableOn (field U f t) (Icc 0 P)

def EntropySolutionAt (P : ℝ) (G : Gas) (u : Profile) (U : Flow) : Prop :=
  U 0 = u ∧ ∀ t : ℝ, 0 ≤ t → PeriodBVAt P (U t) ∧ (∀ m, InChart G (U t m)) ∧
    LocalFieldsAt P G U t ∧ BalanceAt P G U t

def GlobalBoundAt (P : ℝ) (G : Gas) (u : Profile) (U : Flow) (b : ℝ) : Prop :=
  EntropySolutionAt P G u U ∧ ∀ t : ℝ, 0 ≤ t → VarLeAt P (U t) b

/-- A test on the unit cylinder obtained from one on the original cylinder. -/
def unitMassTest (P : ℝ) (φ : ScalarField) : ScalarField :=
  fun s x => φ (P * s) (P * x)

variable {φ f flux : ScalarField}

theorem TestAt.unit (hφ : TestAt P φ) : Test (unitMassTest P φ) := by
  refine ⟨hφ.1.comp (f := fun z : ℝ × ℝ => (P * z.1, P * z.2)) (by fun_prop), ?_⟩
  intro s x
  simpa only [unitMassTest, mul_add, mul_one] using hφ.2 (P * s) (P * x)

private theorem mass_integral (hP : 0 < P) (g : ℝ → ℝ) (a : ℝ) :
    (∫ x in (0 : ℝ)..a, g x) = P * ∫ y in (0 : ℝ)..a / P, g (P * y) := by
  simpa only [smul_eq_mul, mul_zero, mul_div_cancel₀ _ hP.ne'] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := a / P) g P).symm

/-- The derivative of the pulled-back test accounts for one integration factor. -/
private theorem mass_integral_deriv (hP : 0 < P) (g ψ : ℝ → ℝ)
    (hψ : Differentiable ℝ ψ) (a : ℝ) :
    (∫ x in (0 : ℝ)..a, g (x / P) * deriv ψ x) =
      ∫ y in (0 : ℝ)..a / P, g y * deriv (fun z => ψ (P * z)) y := by
  rw [mass_integral hP, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  have hd : HasDerivAt (fun z => ψ (P * z)) (deriv ψ (P * y) * (P * 1)) y :=
    (hψ (P * y)).hasDerivAt.comp y ((hasDerivAt_id' y).const_mul P)
  dsimp only
  rw [hd.deriv, mul_div_cancel_left₀ _ hP.ne']
  ring

/-- The same factor occurs at either time trace. -/
theorem pairingAt_rescaleMass (hP : 0 < P) (f φ : ScalarField) (t : ℝ) :
    pairingAt P (massRescale P f) φ t = P * pairing f (unitMassTest P φ) (t / P) := by
  unfold pairingAt pairing massRescale unitMassTest
  rw [mass_integral hP, div_self hP.ne', mul_div_cancel₀ _ hP.ne']
  simp only [mul_div_cancel_left₀ _ hP.ne']

/-- The time and mass terms can be changed separately in their original
order of integration. The identity holds also on the degenerate interval. -/
theorem weakIntegralAt_rescaleMass (hP : 0 < P) (hφ : TestAt P φ)
    (f flux : ScalarField) (T : ℝ) :
    weakIntegralAt P (massRescale P f) (massRescale P flux) φ T =
      P * weakIntegral f flux (unitMassTest P φ) (T / P) := by
  unfold weakIntegralAt weakIntegral
  rw [mul_add]
  congr 1
  · rw [mass_integral hP, div_self hP.ne']
    apply congrArg (P * ·)
    apply intervalIntegral.integral_congr
    intro x _
    have hd : ContDiff ℝ 1 (fun t => φ t (P * x)) :=
      hφ.1.comp (contDiff_id.prodMk contDiff_const)
    simp only [massRescale, mul_div_cancel_left₀ _ hP.ne']
    exact mass_integral_deriv hP (fun t => f t x) _ (hd.differentiable one_ne_zero) T
  · rw [mass_integral hP]
    apply congrArg (P * ·)
    apply intervalIntegral.integral_congr
    intro s _
    have hd : ContDiff ℝ 1 (φ (P * s)) :=
      hφ.1.comp (contDiff_const.prodMk contDiff_id)
    simp only [massRescale, mul_div_cancel_left₀ _ hP.ne']
    unfold unitMassTest
    simpa only [div_self hP.ne'] using
      mass_integral_deriv hP (flux s) _ (hd.differentiable one_ne_zero) P

theorem Conserves.rescaleMass (h : Conserves f flux (T / P)) (hP : 0 < P) :
    ConservesAt P (massRescale P f) (massRescale P flux) T := by
  intro φ hφ
  rw [pairingAt_rescaleMass hP, pairingAt_rescaleMass hP, zero_div, ← mul_sub,
    h _ hφ.unit, weakIntegralAt_rescaleMass hP hφ]

theorem Balance.rescaleMass (h : Balance G U (T / P)) (hP : 0 < P) :
    BalanceAt P G (massRescale P U) T := by
  obtain ⟨hv, hu, he, hs⟩ := h
  refine ⟨hv.rescaleMass hP, hu.rescaleMass hP, he.rescaleMass hP, ?_⟩
  intro φ hφ hn
  change weakIntegralAt P (massRescale P (field U entropy))
      (massRescale P (fun _ _ => 0)) φ T ≤
    pairingAt P (massRescale P (field U entropy)) φ T -
      pairingAt P (massRescale P (field U entropy)) φ 0
  rw [weakIntegralAt_rescaleMass hP hφ, pairingAt_rescaleMass hP, pairingAt_rescaleMass hP,
    zero_div, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hs _ hφ.unit (fun _ _ => hn _ _)) hP.le

/-- Restrict first by an indicator, then use invariance of Haar integrability
under nonzero dilations. This works for both the rectangle and each slice. -/
private theorem mass_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {s d : Set E} {g : E → ℝ}
    (hP : 0 < P) (hg : IntegrableOn g d) (hs : MeasurableSet s) (hd : MeasurableSet d)
    (hm : MapsTo (fun z => P⁻¹ • z) s d) :
    IntegrableOn (fun z => g (P⁻¹ • z)) s := by
  apply ((hg.integrable_indicator hd).comp_smul (inv_ne_zero hP.ne')).integrableOn.congr_fun _ hs
  intro z hz
  exact indicator_of_mem (hm hz) g

private theorem mass_mem {x a : ℝ} (hP : 0 < P) (hx : x ∈ Icc 0 a) :
    x / P ∈ Icc 0 (a / P) :=
  ⟨div_nonneg hx.1 hP.le, div_le_div_of_nonneg_right hx.2 hP.le⟩

theorem LocalFields.rescaleMass (h : LocalFields G U (T / P)) (hP : 0 < P) :
    LocalFieldsAt P G (massRescale P U) T := by
  intro g hg
  obtain ⟨joint, slices⟩ := h g hg
  have hm (m : ℝ) (hm : m ∈ Icc 0 P) : m / P ∈ Icc 0 1 := by
    simpa only [div_self hP.ne'] using mass_mem hP hm
  constructor
  · change IntegrableOn (fun z : ℝ × ℝ => g (U (z.1 / P) (z.2 / P))) _
    simp only [div_eq_inv_mul]
    refine mass_integrableOn hP joint (measurableSet_Icc.prod measurableSet_Icc)
      (measurableSet_Icc.prod measurableSet_Icc) ?_
    intro z hz
    change P⁻¹ * z.1 ∈ Icc 0 (T / P) ∧ P⁻¹ * z.2 ∈ Icc 0 1
    simpa only [div_eq_inv_mul] using And.intro (mass_mem hP hz.1) (hm _ hz.2)
  · intro t ht
    have hi := slices _ (mass_mem hP ht)
    change IntegrableOn (fun m => field U g (t / P) (m / P)) (Icc 0 P)
    simp only [div_eq_inv_mul _ P] at hi ⊢
    refine mass_integrableOn hP hi measurableSet_Icc measurableSet_Icc ?_
    intro m h
    simpa only [smul_eq_mul, div_eq_inv_mul] using hm m h

/-- Every unit-period entropy solution gives one for any positive mass period.
The datum here is the unit-period datum written in the new mass variable. -/
theorem EntropySolution.rescaleMass (h : EntropySolution G u U) (hP : 0 < P) :
    EntropySolutionAt P G (fun m => u (m / P)) (massRescale P U) := by
  refine ⟨?_, fun t ht => ?_⟩
  · funext m
    rw [massRescale, zero_div, h.1]
  · obtain ⟨bv, chart, localF, bal⟩ := h.2 _ (div_nonneg ht hP.le)
    exact ⟨bv.rescaleMass hP, fun m => chart (m / P), localF.rescaleMass hP, bal.rescaleMass hP⟩

/-- In particular, starting with the normalized profile recovers the given
datum exactly everywhere at time zero. -/
theorem EntropySolution.of_unitMass (h : EntropySolution G (fun x => u (P * x)) U)
    (hP : 0 < P) : EntropySolutionAt P G u (massRescale P U) := by
  simpa only [mul_div_cancel₀ _ hP.ne'] using h.rescaleMass hP

theorem GlobalBound.rescaleMass (h : GlobalBound G u U b) (hP : 0 < P) :
    GlobalBoundAt P G (fun m => u (m / P)) (massRescale P U) b :=
  ⟨h.1.rescaleMass hP, fun _ ht => (h.2 _ (div_nonneg ht hP.le)).rescaleMass hP⟩

theorem GlobalBound.of_unitMass (h : GlobalBound G (fun x => u (P * x)) U b)
    (hP : 0 < P) : GlobalBoundAt P G u (massRescale P U) b := by
  simpa only [mul_div_cancel₀ _ hP.ne'] using h.rescaleMass hP

/-- The constant test compares the full period integrals at both endpoints. -/
theorem ConservesAt.integral_eq (h : ConservesAt P f flux T) :
    (∫ m in (0 : ℝ)..P, f T m) = ∫ m in (0 : ℝ)..P, f 0 m := by
  have ht : TestAt P (fun _ _ => 1) := ⟨contDiff_const, fun _ _ => rfl⟩
  apply sub_eq_zero.mp
  simpa [pairingAt, weakIntegralAt] using h _ ht

/-- The integral of specific volume per mass period is constant in time. -/
theorem EntropySolutionAt.volume_integral (h : EntropySolutionAt P G u U) (hT : 0 ≤ T) :
    (∫ m in (0 : ℝ)..P, G.volumeAt (U T m)) = ∫ m in (0 : ℝ)..P, G.volumeAt (u m) := by
  simpa only [field, h.1] using (h.2 T hT).2.2.2.1.integral_eq

/-- Variation on the closed mass period, in real units as in `variation`. -/
def variationAt (P : ℝ) (f : ℝ → ℝ) : ℝ := (eVariationOn f (Icc 0 P)).toReal

theorem VarLeAt.real {g : ℝ → ℝ} (h : VarLeAt P g b) : variationAt P g ≤ b :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans_eq (ENNReal.toReal_ofReal h.1)

theorem variationAt_rescaleMass (hP : 0 < P) (g : ℝ → ℝ) :
    variationAt P (fun m => g (m / P)) = variation g := by
  rw [variationAt, eVariationOn_mass_div hP, variation]

def EntropyLimitAt (P : ℝ) (U : Flow) (S : ℝ → ℝ) : Prop :=
  PeriodBVAt P S ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    VarLeAt P (field U entropy t - S) ε ∧
      (∫ m in (0 : ℝ)..P, |field U entropy t m - S m|) ≤ ε

/-- A single limiting entropy gives all three rates on the original time scale. -/
def LongTimeAt (P : ℝ) (U : Flow) (C : ℝ) : Prop :=
  ∃ S : ℝ → ℝ, EntropyLimitAt P U S ∧ ShockDecay U ∧
    let K := variationAt P S
    (∀ t : ℝ, 0 < t →
      VarLeAt P (field U velocity t) (C * (K + P/t)) ∧
      VarLeAt P (field U pressure t) (C * (K + P/t)) ∧
      VarLeAt P (field U entropy t - S) (C * (K + P/t)^2)) ∧
    (K = 0 → ConvergesToConstant U)

variable {S : ℝ → ℝ}

theorem EntropyLimit.rescaleMass (h : EntropyLimit U S) (hP : 0 < P) :
    EntropyLimitAt P (massRescale P U) (fun m => S (m / P)) := by
  refine ⟨h.1.rescaleMass hP, fun ε hε => ?_⟩
  have ht : Tendsto (fun t : ℝ => t / P) atTop atTop := tendsto_id.atTop_div_const hP
  filter_upwards [ht.eventually (h.2 ε hε), ht.eventually (h.2 _ (div_pos hε hP))]
    with t hv hi
  refine ⟨hv.1.rescaleMass hP, ?_⟩
  rw [mass_integral hP, div_self hP.ne']
  simp only [field, massRescale, mul_div_cancel_left₀ _ hP.ne']
  exact (mul_le_mul_of_nonneg_left hi.2 hP.le).trans_eq (mul_div_cancel₀ _ hP.ne')

/-- A positive dilation transports the filter from the left exactly, also
at multiples of the period. This applies to arbitrary representatives. -/
theorem leftLim_mass_div {X : Type*} [TopologicalSpace X] [T2Space X]
    (hP : 0 < P) (g : ℝ → X) (m : ℝ) :
    Function.leftLim (fun x => g (x / P)) m = Function.leftLim g (m / P) := by
  let e := OrderIso.divRight₀ P hP
  have hm : map e (𝓝[<] m) = 𝓝[<] (e m) := by
    have he : Topology.IsEmbedding e := e.toHomeomorph.isEmbedding
    rw [he.map_nhdsWithin_eq, e.image_Iio]
  have hl (y : X) : Tendsto (g ∘ e) (𝓝[<] m) (𝓝 y) ↔ Tendsto g (𝓝[<] (e m)) (𝓝 y) := by
    rw [Tendsto, ← Filter.map_map, hm, Tendsto]
  change Function.leftLim (g ∘ e) m = Function.leftLim g (e m)
  by_cases h : ∃ y, Tendsto g (𝓝[<] (e m)) (𝓝 y)
  · obtain ⟨y, hy⟩ := h
    rw [leftLim_eq_of_tendsto ((hl y).mpr hy), leftLim_eq_of_tendsto hy]
  · have hn : ¬∃ y, Tendsto (g ∘ e) (𝓝[<] m) (𝓝 y) :=
      fun ⟨y, hy⟩ => h ⟨y, (hl y).mp hy⟩
    rw [leftLim_eq_of_not_tendsto _ hn, leftLim_eq_of_not_tendsto _ h]
    rfl

theorem ShockDecay.rescaleMass (h : ShockDecay U) (hP : 0 < P) :
    ShockDecay (massRescale P U) := by
  intro ε hε
  have ht : Tendsto (fun t : ℝ => t / P) atTop atTop := tendsto_id.atTop_div_const hP
  filter_upwards [ht.eventually (h ε hε)] with t hs
  intro m
  change Function.leftLim (fun x => field U velocity (t / P) (x / P)) m -
    field U velocity (t / P) (m / P) ≤ ε
  rw [leftLim_mass_div hP (field U velocity (t / P))]
  exact hs (m / P)

theorem ConvergesToConstant.rescaleMass (h : ConvergesToConstant U) (hP : 0 < P) :
    ConvergesToConstant (massRescale P U) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, fun ε hε => ?_⟩
  have ht : Tendsto (fun t : ℝ => t / P) atTop atTop := tendsto_id.atTop_div_const hP
  filter_upwards [ht.eventually (hz ε hε)] with t hs
  exact fun m => hs (m / P)

theorem LongTime.rescaleMass (h : LongTime U C) (hP : 0 < P) :
    LongTimeAt P (massRescale P U) C := by
  obtain ⟨S, lim, shock, rates, constant⟩ := h
  refine ⟨fun m => S (m / P), lim.rescaleMass hP, shock.rescaleMass hP, ?_⟩
  dsimp only
  rw [variationAt_rescaleMass hP]
  refine ⟨fun t ht => ?_, fun hK => (constant hK).rescaleMass hP⟩
  have hr := rates _ (div_pos ht hP)
  rw [one_div_div] at hr
  exact ⟨hr.1.rescaleMass hP, hr.2.1.rescaleMass hP, hr.2.2.rescaleMass hP⟩

/-- Summing the two component bounds costs only a factor of two. -/
theorem LongTimeAt.sound (h : LongTimeAt P U C) :
    ∃ S, EntropyLimitAt P U S ∧ ∀ t > 0,
      variationAt P (field U velocity t) + variationAt P (field U pressure t) ≤
        2 * C * (variationAt P S + P / t) := by
  obtain ⟨S, lim, _, rates, _⟩ := h
  refine ⟨S, lim, fun t ht => ?_⟩
  obtain ⟨hv, hp, _⟩ := rates t ht
  rw [mul_assoc, two_mul]
  exact add_le_add hv.real hp.real

/-- In particular, the asymptotic estimates apply to the same rescaled
flow that satisfies the conservation laws and the all-time BV bound. -/
theorem AsymptoticsOn.rescaleMass {solver : GasSolver G base} {r E : ℝ}
    (h : AsymptoticsOn solver u U r C E δ) (hP : 0 < P) :
    GlobalBoundAt P G (fun m => u (m / P)) (massRescale P U) (C * δ) ∧
      LongTimeAt P (massRescale P U) C :=
  ⟨h.global.rescaleMass hP, h.long.rescaleMass hP⟩

/-- The data threshold and constant are uniform in the mass period. -/
def CombinedClaimAt (G : Gas) (base : State) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ P : ℝ, 0 < P → ∀ δ : ℝ, δ ≤ d →
    ∀ u : Profile, SmallAt P base u δ →
      ∃ U : Flow, GlobalBoundAt P G u U (C * δ) ∧ LongTimeAt P U C

theorem CombinedClaim.rescaleMass (h : CombinedClaim G base) : CombinedClaimAt G base := by
  obtain ⟨d, C, hd, hC, solve⟩ := h
  refine ⟨d, C, hd, hC, fun P hP δ hδ u hu => ?_⟩
  obtain ⟨U, bound, long⟩ := solve δ hδ _ (hu.unit hP)
  exact ⟨massRescale P U, bound.of_unitMass hP, long.rescaleMass hP⟩

/-- Global existence and decay for arbitrary positive mass periods, with
the hypotheses of the unit-period theorem. -/
theorem globalEulerAt (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory) :
    CombinedClaimAt G base :=
  (globalEuler gas line bv).rescaleMass

/-- The mass-period statement with one common constant for the all-time
bound and the sum of the variations of velocity and pressure. -/
theorem globalEulerMassPeriod (gas : G.Regular base) (line : CauchyTheory G base)
    (bv : RectBV.Theory) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ P > 0, ∀ δ ≤ d, ∀ u : Profile, SmallAt P base u δ →
      ∃ U S, GlobalBoundAt P G u U (C * δ) ∧ EntropyLimitAt P U S ∧ ShockDecay U ∧
        ∀ t > 0, variationAt P (field U velocity t) + variationAt P (field U pressure t) ≤
          C * (variationAt P S + P / t) := by
  obtain ⟨d, C, hd, hC, solve⟩ := globalEulerAt gas line bv
  refine ⟨d, 2 * C, hd, by positivity, fun P hP δ hδ u hu => ?_⟩
  obtain ⟨U, bound, long⟩ := solve P hP δ hδ u hu
  obtain ⟨S, lim, rates⟩ := long.sound
  obtain ⟨_, _, shock, _⟩ := long
  refine ⟨U, S, ⟨bound.1, fun t ht => ?_⟩, lim, shock, rates⟩
  have hb := bound.2 t ht
  have le : C * δ ≤ 2 * C * δ := by
    rw [mul_assoc, two_mul]
    exact le_add_of_nonneg_right hb.1
  exact ⟨hb.1.trans le, hb.2.trans (ENNReal.ofReal_le_ofReal le)⟩

end PeriodicEuler
end
end
