-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
set_option autoImplicit false

section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

/-- Velocity, pressure and entropy in the mass coordinate. -/
abbrev State := ℝ × ℝ × ℝ

abbrev Profile := ℝ → State

abbrev Flow := ℝ → Profile

abbrev ScalarField := ℝ → ℝ → ℝ

def velocity (U : State) := U.1

def pressure (U : State) := U.2.1

def entropy (U : State) := U.2.2

/-- The specific volume is given in local pressure and entropy coordinates. -/
structure Gas where
  energy : ℝ × ℝ → ℝ
  vol : ℝ × ℝ → ℝ

def Gas.p (G : Gas) (v S : ℝ) := -deriv (fun z => G.energy (z,S)) v

def Gas.volumeAt (G : Gas) (U : State) := G.vol (pressure U, entropy U)

def Gas.energyAt (G : Gas) (U : State) :=
  G.energy (G.volumeAt U, entropy U) + velocity U ^ 2 / 2

/-- Local gas conditions and an inverse chart for the state coordinates. -/
structure Gas.Regular (G : Gas) (base : State) : Prop where
  positive : 0 < G.volumeAt base
  localLaw : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (G.volumeAt base, entropy base) ∈ V ∧
    ContDiffOn ℝ ∞ G.energy V ∧ StrictConvexOn ℝ V G.energy ∧
    (∀ z ∈ V, 0 < deriv (fun S => G.energy (z.1,S)) z.2 ∧
      deriv (fun v => G.p v z.2) z.1 < 0 ∧
      0 < deriv (deriv (fun v => G.p v z.2)) z.1) ∧
    ∀ᶠ z in 𝓝 (pressure base, entropy base),
      (G.vol z,z.2) ∈ V ∧ 0 < G.vol z ∧ G.p (G.vol z) z.2 = z.1
  chart : ContinuousAt G.vol (pressure base, entropy base)

/-- Use the right-continuous representative. The jump across the seam is counted. -/
def PeriodBV {X : Type*} [MetricSpace X] (f : ℝ → X) : Prop :=
  Function.Periodic f 1 ∧ (∀ x, ContinuousWithinAt f (Ici x) x) ∧
    BoundedVariationOn f (Icc 0 1)

def VarLe {X : Type*} [MetricSpace X] (f : ℝ → X) (b : ℝ) : Prop :=
  0 ≤ b ∧ eVariationOn f (Icc 0 1) ≤ ENNReal.ofReal b

def Small (base : State) (u : Profile) (δ : ℝ) : Prop :=
  PeriodBV u ∧ (∀ x, dist (u x) base ≤ δ) ∧ VarLe u δ

def Test (φ : ScalarField) : Prop :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ ∀ t, Function.Periodic (φ t) 1

def pairing (f φ : ScalarField) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f t x * φ t x

def weakIntegral (f flux φ : ScalarField) (T : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T, f t x * deriv (fun r => φ r x) t) +
  (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, flux t x * deriv (φ t) x)

def Conserves (f flux : ScalarField) (T : ℝ) : Prop :=
  ∀ φ, Test φ → pairing f φ T - pairing f φ 0 = weakIntegral f flux φ T

def field (U : Flow) (f : State → ℝ) : ScalarField := fun t x => f (U t x)

/-- The three conservation laws and nonnegative entropy production tested
on the cylinder up to time T, including both boundary traces. -/
def Balance (G : Gas) (U : Flow) (T : ℝ) : Prop :=
  Conserves (field U G.volumeAt) (field U (fun z => -velocity z)) T ∧
  Conserves (field U velocity) (field U pressure) T ∧
  Conserves (field U G.energyAt) (field U (fun z => pressure z * velocity z)) T ∧
  ∀ φ, Test φ → (∀ t x, 0 ≤ φ t x) →
    weakIntegral (field U entropy) (fun _ _ => 0) φ T ≤
      pairing (field U entropy) φ T - pairing (field U entropy) φ 0

def InChart (G : Gas) (z : State) : Prop :=
  0 < G.volumeAt z ∧ G.p (G.volumeAt z) (entropy z) = pressure z

/-- Space-time integrability prevents undefined integral values from
entering the conservation laws. -/
def LocalFields (G : Gas) (U : Flow) (T : ℝ) : Prop :=
  ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)),
    IntegrableOn (Function.uncurry (field U f)) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Icc 0 T, IntegrableOn (field U f t) (Icc 0 1)

def EntropySolution (G : Gas) (u : Profile) (U : Flow) : Prop :=
  U 0 = u ∧ ∀ t : ℝ, 0 ≤ t → PeriodBV (U t) ∧ (∀ x, InChart G (U t x)) ∧
    LocalFields G U t ∧ Balance G U t

def GlobalBound (G : Gas) (u : Profile) (U : Flow) (b : ℝ) : Prop :=
  EntropySolution G u U ∧ ∀ t : ℝ, 0 ≤ t → VarLe (U t) b

/-- A uniform bound on the downward jumps of velocity, including the case
when there are no shocks. -/
def ShockDecay (U : Flow) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x : ℝ,
    Function.leftLim (field U velocity t) x - field U velocity t x ≤ ε

def EntropyLimit (U : Flow) (S : ℝ → ℝ) : Prop :=
  PeriodBV S ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    VarLe (field U entropy t - S) ε ∧
      (∫ x in (0 : ℝ)..1, |field U entropy t x - S x|) ≤ ε

def ConvergesToConstant (U : Flow) : Prop :=
  ∃ z : State, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x : ℝ, dist (U t x) z ≤ ε

def LongTime (U : Flow) (C : ℝ) : Prop :=
  ∃ S : ℝ → ℝ, EntropyLimit U S ∧ ShockDecay U ∧
    let K := (eVariationOn S (Icc 0 1)).toReal
    (∀ t : ℝ, 0 < t →
      VarLe (field U velocity t) (C * (K + 1/t)) ∧
      VarLe (field U pressure t) (C * (K + 1/t)) ∧
      VarLe (field U entropy t - S) (C * (K + 1/t)^2)) ∧
    (K = 0 → ConvergesToConstant U)

def CombinedClaim (G : Gas) (base : State) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ δ : ℝ, δ ≤ d →
    ∀ u : Profile, Small base u δ →
      ∃ U : Flow, GlobalBound G u U (C * δ) ∧ LongTime U C
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Budget
section Slices
variable {q p : Profile} {S : State → ℝ} {qbar : State} {C d : ℝ}
  {L : State →L[ℝ] ℝ}
end Slices

def conserved (G : Gas) (z : State) : State :=
  (G.volumeAt z, velocity z, G.energyAt z)

def periodEntropy (U : Flow) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, entropy (U t x)
end Budget
end PeriodicEuler
end

section
open MeasureTheory Filter Set
namespace PeriodicEuler

/-- The fields of a candidate trajectory are constrained only up to the times
reached by local existence and restart. -/
def RegularTime (G : Gas) (U : Flow) (t : ℝ) : Prop :=
  PeriodBV (U t) ∧ (∀ x, InChart G (U t x)) ∧ LocalFields G U t ∧ Balance G U t

def WaveBounds (A K : ℝ → ℝ) (a k t : ℝ) : Prop := A t ≤ a ∧ K t ≤ k

structure Controlled (G : Gas) (U : Flow) (A K : ℝ → ℝ) (a k T : ℝ) : Prop where
  valid : ∀ t ∈ Icc 0 T, RegularTime G U t
  start : WaveBounds A K a k 0
  bounds : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds A K a k t
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
variable {u : Profile} {v p : ℝ}

theorem PeriodBV.entropy_profile (hu : PeriodBV u) : PeriodBV (entropy ∘ u) :=
  ⟨hu.1.comp entropy, fun x => (hu.2.1 x).snd.snd,
    LipschitzWith.prod_snd.comp_boundedVariationOn
      (LipschitzWith.prod_snd.comp_boundedVariationOn hu.2.2)⟩
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open Finset (range sum_range_succ range_zero sum_empty mul_sum)
namespace PeriodicEuler

/-- Least nonnegative essential upper bound. It is zero on a null set.
No measurability of the function is required. -/
structure IsPeak (g : ℝ → ℝ) (I : Set ℝ) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  upper : ∀ᵐ t : ℝ, t ∈ I → g t ≤ p
  least : ∀ b : ℝ, 0 ≤ b → (∀ᵐ t : ℝ, t ∈ I → g t ≤ b) → p ≤ b

def peak (g : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sInf {p : ℝ | 0 ≤ p ∧ ∀ᵐ t : ℝ, t ∈ I → g t ≤ p}

def window (D : Set ℝ) (x y : ℝ) := D ∩ Icc x y
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

def variation (f : ℝ → ℝ) : ℝ := (eVariationOn f (Icc 0 1)).toReal
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

def RightL1 (U : Flow) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Tendsto
    (fun s => eLpNorm (U s - U t) 1 (volume.restrict (Icc (0 : ℝ) 1))) (𝓝[>] t) (𝓝 0)

def RatesAt (U : Flow) (S : ℝ → ℝ) (a b t : ℝ) : Prop :=
  VarLe (field U velocity t) a ∧ VarLe (field U pressure t) a ∧
    VarLe (field U entropy t - S) b
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
variable {ι α : Type*} {x y d : ι → ℝ} {B M N e : ℝ}

/-- Cubic concentration at threshold B. The index type labels all candidate
intervals, I gives their underlying sets, and d gives their lengths. -/
def cubeConcentration (I : ι → Set α) (d x : ι → ℝ) (B : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ s : Finset ι, (s : Set ι).PairwiseDisjoint I ∧
    (∀ i ∈ s, B * d i ≤ x i) ∧ ∑ i ∈ s, x i ^ 3 = q}
end PeriodicEuler
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler

abbrev Circle := AddCircle (1 : ℝ)

/-- Intervals of the unit circle, allowing either convention at the two
endpoints and allowing a lift that crosses the seam. -/
structure Arc where
  lift : Set ℝ
  connected : OrdConnected lift
  short : ∀ x ∈ lift, ∀ y ∈ lift, x - y ≤ 1
  measurable : MeasurableSet ((fun x : ℝ => (x : Circle)) '' lift)

def Arc.carrier (j : Arc) : Set Circle := (fun x : ℝ => (x : Circle)) '' j.lift

def Arc.length (j : Arc) : ℝ := volume.real j.lift

/-- A nonnegative wave measure on one period. -/
abbrev WaveMass := FiniteMeasure Circle

def WaveMass.size (μ : WaveMass) := (μ : Measure Circle).real univ

def WaveMass.amount (μ : WaveMass) (j : Arc) := (μ : Measure Circle).real j.carrier

def concentration (μ : WaveMass) (B : ℝ) :=
  cubeConcentration Arc.carrier Arc.length (WaveMass.amount μ) B

structure Waves where
  w : WaveMass
  z : WaveMass

def Waves.total (W : Waves) := WaveMass.size W.w + WaveMass.size W.z

def Waves.clusters (W : Waves) (B : ℝ) := concentration W.w B + concentration W.z B

def clusterSize (W : ℝ → Waves) (B t : ℝ) := (W t).clusters B
end PeriodicEuler
end

section
open MeasureTheory Filter Set
namespace PeriodicEuler

def soundMass (W : ℝ → Waves) (t : ℝ) := (W t).total
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler

/-- The representative in (0,1], including 1 for the seam. -/
def periodLift (x : Circle) : ℝ := AddCircle.equivIoc (1 : ℝ) 0 x

def periodClamp (x : ℝ) : ℝ := min (max x 0) 1

theorem periodClamp_mono : Monotone periodClamp :=
  fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
variable {f : ℝ → ℝ}

theorem PeriodBV.clampBV (hf : PeriodBV f) : BoundedVariationOn (f ∘ periodClamp) univ :=
  ne_top_of_le_ne_top hf.2.2 (eVariationOn.comp_le_of_monotoneOn f periodClamp
    (periodClamp_mono.monotoneOn univ) (fun _ _ =>
      ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩))

/-- Signed Stieltjes measure on the circle. Constant extension is used only
to construct the measure on the line before restricting to one period. -/
def PeriodBV.circleDerivative (hf : PeriodBV f) : SignedMeasure Circle :=
  (hf.clampBV.vectorMeasure.restrict (Ioc 0 1)).map (fun x : ℝ => (x : Circle))
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Acoustic

theorem project_measurable : Measurable (fun r : ℝ => (r : Circle)) :=
  (AddCircle.continuous_mk' (1 : ℝ)).measurable

theorem project_injective {x y : ℝ} (h : y - x ≤ 1) :
    InjOn (fun r : ℝ => (r : Circle)) (Ioc x y) := by
  have hi : Ioc x y ⊆ Ioc x (x + 1) := Ioc_subset_Ioc_right (by linarith)
  intro a ha b hb hab
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hi ha) (hi hb)).mp hab

/-- Total variation of a signed wave, in the type used for cluster estimates. -/
def mass (μ : SignedMeasure Circle) : WaveMass := ⟨μ.totalVariation, inferInstance⟩

theorem abs_le_variation (μ : SignedMeasure Circle) {s : Set Circle} (hs : MeasurableSet s) :
    |μ s| ≤ μ.totalVariation.real s := by
  rw [μ.apply_eq_posPart_real_sub_negPart_real hs, SignedMeasure.totalVariation,
    measureReal_add_apply, abs_le]
  constructor <;> linarith only
    [show 0 ≤ μ.toJordanDecomposition.posPart.real s from measureReal_nonneg,
     show 0 ≤ μ.toJordanDecomposition.negPart.real s from measureReal_nonneg]

theorem project_periodic : Function.Periodic (fun r : ℝ => (r : Circle)) 1 :=
  AddCircle.coe_add_period 1

def clip (x : ℝ) := min (max x 0) 1

theorem clip_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clip x = x := by
  rw [clip, max_eq_left hx.1, min_eq_left hx.2]

theorem clipped_bv {X : Type*} [MetricSpace X] {f : ℝ → X} (hf : PeriodBV f) :
    BoundedVariationOn (f ∘ clip) univ := by
  have hm : Monotone clip := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
  have hi : MapsTo clip univ (Icc 0 1) := fun x _ =>
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  exact ne_top_of_le_ne_top hf.2.2 (eVariationOn.comp_le_of_monotoneOn f clip (hm.monotoneOn _) hi)

theorem clipped_right {f : ℝ → ℝ} (hf : PeriodBV f) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Function.rightLim (f ∘ clip) x = f x := by
  have hc : Continuous clip := (continuous_id.max continuous_const).min continuous_const
  have hm : Monotone clip := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
  apply rightLim_eq_of_tendsto
  apply (hf.2.1 x).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [clip_eq hx] using
    ((hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Ioi x))), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (clip_eq hx).symm.le.trans (hm (show x < r from hr).le)

/-- Extend by constants outside the period, take the real Stieltjes
derivative, and push only (0,1] to the circle. The atom at 1 is retained. -/
def derivative {f : ℝ → ℝ} (hf : PeriodBV f) : SignedMeasure Circle :=
  ((clipped_bv hf).vectorMeasure.restrict (Ioc 0 1)).map (fun r : ℝ => (r : Circle))

theorem derivative_image {f : ℝ → ℝ} (hf : PeriodBV f) {s : Set ℝ}
    (hs : MeasurableSet s) (hi : s ⊆ Ioc 0 1) :
    derivative hf ((fun r : ℝ => (r : Circle)) '' s) = (clipped_bv hf).vectorMeasure s := by
  have hj := project_injective (x := 0) (y := 1) (by norm_num)
  have hm := hs.image_of_measurable_injOn project_measurable (hj.mono hi)
  rw [derivative, VectorMeasure.map_apply _ project_measurable hm,
    VectorMeasure.restrict_apply _ measurableSet_Ioc (project_measurable hm),
    hj.preimage_image_inter hi]

theorem period_left {X : Type*} [MetricSpace X] [CompleteSpace X] {f : ℝ → X}
    (hf : PeriodBV f) (x : ℝ) (k : ℤ) (hx : x - k ∈ Ioc (0 : ℝ) 1) :
    Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim (f ∘ clip) (x - k))) := by
  have ht : Tendsto (fun r : ℝ => r - k) (𝓝[<] x) (𝓝 (x - k)) :=
    (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun r : ℝ => r - k) (𝓝[<] x) (𝓝[<] (x - k)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_lt_sub_right (show r < x from hr) _
  refine (((clipped_bv hf).tendsto_leftLim _).comp hl).congr' ?_
  filter_upwards [ht.eventually (lt_mem_nhds hx.1), self_mem_nhdsWithin] with r hr hrx
  have hi : r - k ∈ Icc (0 : ℝ) 1 :=
    ⟨hr.le, (sub_le_sub_right (show r < x from hrx).le _).trans hx.2⟩
  simp only [Function.comp_apply, clip_eq hi]
  simpa only [mul_one] using hf.1.sub_int_mul_eq (x := r) k

theorem pick_lift (x : ℝ) : ∃ k : ℤ, x - k ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨⌈x⌉ - 1, ?_⟩
  simp only [mem_Ioc, Int.cast_sub, Int.cast_one]
  constructor <;> linarith [Int.ceil_lt_add_one x, Int.le_ceil x]

theorem tendsto_left {X : Type*} [MetricSpace X] [CompleteSpace X] {f : ℝ → X}
    (hf : PeriodBV f) (x : ℝ) : Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
  obtain ⟨k, hk⟩ := pick_lift x
  have ht := period_left hf x k hk
  rw [leftLim_eq_of_tendsto ht]
  exact ht

/-- The atom is the full velocity or pressure jump, at any representative
of the point, including the cut. -/
theorem derivative_singleton {f : ℝ → ℝ} (hf : PeriodBV f) (x : ℝ) :
    derivative hf {(x : Circle)} = f x - Function.leftLim f x := by
  obtain ⟨k, hk⟩ := pick_lift x
  have hi : {x - (k : ℝ)} ⊆ Ioc (0 : ℝ) 1 := singleton_subset_iff.mpr hk
  have eq := derivative_image hf (measurableSet_singleton _) hi
  have e₁ : ((x - (k : ℝ) : ℝ) : Circle) = (x : Circle) := by
    simpa only [mul_one] using project_periodic.sub_int_mul_eq (x := x) k
  have e₂ : f (x - k) = f x := by
    simpa only [mul_one] using hf.1.sub_int_mul_eq (x := x) k
  rw [image_singleton, e₁, BoundedVariationOn.vectorMeasure_singleton,
    clipped_right hf (Ioc_subset_Icc_self hk), e₂] at eq
  rw [eq, leftLim_eq_of_tendsto (period_left hf x k hk)]

/-- The sum of point masses of the indicated strengths. -/
def atoms (a : Circle → ℝ) : SignedMeasure Circle := Measure.count.withDensityᵥ a

theorem summable_atoms (μ : SignedMeasure Circle) : Summable (fun q => μ {q}) := by
  apply Summable.of_norm
  apply summable_of_sum_le (c := μ.totalVariation.real univ) (fun _ => norm_nonneg _)
  intro s
  calc
    _ ≤ ∑ q ∈ s, μ.totalVariation.real {q} := by
      apply Finset.sum_le_sum
      intro q _
      rw [Real.norm_eq_abs]
      exact abs_le_variation μ (measurableSet_singleton q)
    _ ≤ _ := sum_measureReal_le_measureReal_univ (fun q _ => measurableSet_singleton q)
      (by intro i _ j _ hij; exact disjoint_singleton.mpr hij)

/-- Remove every point mass, leaving the continuous part (including any
singular continuous component). -/
def diffuse (μ : SignedMeasure Circle) : SignedMeasure Circle :=
  μ - atoms (fun q => μ {q})
variable {u : Profile}

theorem component_bv (hu : PeriodBV u) {g : State → ℝ} (hg : LipschitzWith 1 g) :
    PeriodBV (g ∘ u) :=
  ⟨hu.1.comp g, fun x => (hg.continuous.tendsto _).comp (hu.2.1 x),
    hg.comp_boundedVariationOn hu.2.2⟩

theorem velocity_bv (hu : PeriodBV u) : PeriodBV (velocity ∘ u) :=
  component_bv hu LipschitzWith.prod_fst

theorem pressure_bv (hu : PeriodBV u) : PeriodBV (pressure ∘ u) :=
  component_bv hu (by simpa only [one_mul] using!
    (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ)))

theorem entropy_bv (hu : PeriodBV u) : PeriodBV (entropy ∘ u) :=
  component_bv hu (by simpa only [one_mul] using!
    (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ)))

theorem component_jump (hu : PeriodBV u) {g : State → ℝ} (hg : Continuous g)
    (hb : PeriodBV (g ∘ u)) (x : ℝ) :
    derivative hb {(x : Circle)} = g (u x) - g (Function.leftLim u x) := by
  rw [derivative_singleton, leftLim_eq_of_tendsto ((hg.tendsto _).comp (tendsto_left hu x))]
  rfl

def du (hu : PeriodBV u) : SignedMeasure Circle := derivative (velocity_bv hu)

def dp (hu : PeriodBV u) : SignedMeasure Circle := derivative (pressure_bv hu)

/-- An ordinary time slice. Only one family needs an explicit summability
hypothesis. Balance is checked on a single system of representatives. -/
structure Slice (u : Profile) where
  bv : PeriodBV u
  invSpeed : Circle → ℝ
  integrable : (diffuse (dp bv)).Integrable invSpeed
  β : Circle → ℝ
  α : Circle → ℝ
  summable_w : Summable β
  balance : ∀ x ∈ Ioc (0 : ℝ) 1,
    β x + α x = velocity (u x) - velocity (Function.leftLim u x)
namespace Slice
variable (S : Slice u)

/-- The diffuse pressure derivative multiplied by the reciprocal sound speed. -/
def pressureTerm : SignedMeasure Circle :=
  (diffuse (dp S.bv)).withDensity S.invSpeed (ContinuousLinearMap.mul ℝ ℝ)

/-- The w-family has the positive pressure sign and the outgoing β atom. -/
def μw : SignedMeasure Circle :=
  (1 / 2 : ℝ) • (diffuse (du S.bv) + S.pressureTerm) + atoms S.β

/-- The z-family has the negative pressure sign and the outgoing α atom. -/
def μz : SignedMeasure Circle :=
  (1 / 2 : ℝ) • (diffuse (du S.bv) - S.pressureTerm) + atoms S.α

def waves : Waves := ⟨mass S.μw, mass S.μz⟩
end Slice

/-- A pointwise linear bound on a family of strengths implies absolute
summability. The estimate uses only the three scalar Stieltjes derivatives. -/
theorem summable_of_jump_bound (hu : PeriodBV u) {a : Circle → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (ha : ∀ x ∈ Ioc (0 : ℝ) 1, |a x| ≤ K * dist (u x) (Function.leftLim u x)) :
    Summable a := by
  let dS := derivative (entropy_bv hu)
  have h₁ := (summable_atoms (du hu)).abs
  have h₂ := (summable_atoms (dp hu)).abs
  have h₃ := (summable_atoms dS).abs
  refine Summable.of_norm_bounded ((h₁.add (h₂.add h₃)).mul_left K) ?_
  intro q
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ioc q
  rw [Real.norm_eq_abs]
  refine (ha x hx).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hvel : Continuous velocity := continuous_fst
  have hp : Continuous pressure := continuous_fst.comp continuous_snd
  have hs : Continuous entropy := continuous_snd.comp continuous_snd
  simp only [du, dp, dS, component_jump hu hvel, component_jump hu hp,
    component_jump hu hs, Prod.dist_eq, Real.dist_eq, velocity, pressure, entropy]
  exact (max_le_add_of_nonneg (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))).trans
    (add_le_add le_rfl (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- The right-continuous state as a function on the circle. -/
def trace (u : Profile) : Circle → State := AddCircle.liftIoc 1 0 u

theorem trace_coe (hu : PeriodBV u) (x : ℝ) : trace u x = u x :=
  AddCircle.liftIoc_coe_apply_of_periodic hu.1 0 x

theorem measurable_trace (hu : PeriodBV u) : Measurable (trace u) := by
  have eq : trace u = (u ∘ clip) ∘ Subtype.val ∘ (AddCircle.measurableEquivIoc 1 0) := by
    funext q
    have hq := (AddCircle.equivIoc (1 : ℝ) 0 q).property
    have hi : (AddCircle.equivIoc (1 : ℝ) 0 q : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨hq.1.le, hq.2.trans_eq (zero_add 1)⟩
    change u (AddCircle.equivIoc (1 : ℝ) 0 q) = u (clip (AddCircle.equivIoc (1 : ℝ) 0 q))
    rw [clip_eq hi]
  rw [eq]
  exact (clipped_bv hu).measurable.comp
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable)

/-- A continuous sound speed on the states visited by the profile,
bounded below there by a positive constant, supplies the density. -/
theorem integrable_invSpeed (hu : PeriodBV u) {c : State → ℝ} {c₀ : ℝ}
    (hc : ContinuousOn c (range u)) (hc₀ : 0 < c₀) (hl : ∀ x, c₀ ≤ c (u x)) :
    (diffuse (dp hu)).Integrable (fun q => (c (trace u q))⁻¹) := by
  have hi (q : Circle) : trace u q ∈ range u := by
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ioc q
    exact ⟨x, (trace_coe hu x).symm⟩
  have hm : Measurable (fun q => c (trace u q)) :=
    hc.domRestrict.measurable.comp ((measurable_trace hu).subtype_mk (h := hi))
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  apply Integrable.of_bound hm.inv.aestronglyMeasurable c₀⁻¹
  apply Eventually.of_forall
  intro q
  obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ioc q
  have hx := hc₀.trans_le (hl x)
  change ‖(c (trace u x))⁻¹‖ ≤ c₀⁻¹
  rw [trace_coe hu, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
  exact (inv_le_inv₀ hx hc₀).mpr (hl x)

/-- Build the two families directly from a Riemann solver. The common
velocity vStar after z and before w records that the contact does not
change velocity. The bound is needed only for w on actual trace pairs.
No derivative or measure estimate is required of the solver. -/
def Slice.ofRiemann (hu : PeriodBV u) (c : State → ℝ) (vStar : State → State → ℝ)
    {c₀ K : ℝ} (hc : ContinuousOn c (range u)) (hc₀ : 0 < c₀) (hl : ∀ x, c₀ ≤ c (u x))
    (hK : 0 ≤ K)
    (hw : ∀ x ∈ Ioc (0 : ℝ) 1, |velocity (u x) - vStar (Function.leftLim u x) (u x)| ≤
      K * dist (u x) (Function.leftLim u x)) : Slice u where
  bv := hu
  invSpeed q := (c (trace u q))⁻¹
  integrable := integrable_invSpeed hu hc hc₀ hl
  β := AddCircle.liftIoc 1 0 (fun x => velocity (u x) - vStar (Function.leftLim u x) (u x))
  α := AddCircle.liftIoc 1 0 (fun x =>
    vStar (Function.leftLim u x) (u x) - velocity (Function.leftLim u x))
  summable_w := by
    apply summable_of_jump_bound hu hK
    intro x hx
    rw [AddCircle.liftIoc_zero_coe_apply hx]
    exact hw x hx
  balance := by
    intro x hx
    rw [AddCircle.liftIoc_zero_coe_apply hx, AddCircle.liftIoc_zero_coe_apply hx]
    exact sub_add_sub_cancel _ _ _
end Acoustic
end PeriodicEuler
end

section
open MeasureTheory Set Real
namespace PeriodicEuler
namespace WeakPeriod

def LocalTest (φ : ScalarField) :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ ∀ t, φ t 0 = 0 ∧ φ t 2 = 0

def localPair (f ψ : ScalarField) (t : ℝ) :=
  ∫ x in (0:ℝ)..2, f t x * ψ t x

def timeTerm (f ψ : ScalarField) (T x : ℝ) :=
  ∫ t in (0:ℝ)..T, f t x * deriv (fun r => ψ r x) t

def localIntegral (f flux ψ : ScalarField) (T : ℝ) :=
  (∫ x in (0:ℝ)..2, timeTerm f ψ T x) +
  (∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..2, flux t x * deriv (ψ t) x)

/-- These are integrability and periodicity requirements on the cylinder,
independent of the weak equation. -/
structure Integrals (f flux : ScalarField) (T : ℝ) : Prop where
  boundary : ∀ ψ, LocalTest ψ → ∀ t ∈ ({0,T} : Set ℝ),
    IntervalIntegrable (fun x => f t x * ψ t x) volume 0 2
  time : ∀ ψ, LocalTest ψ → IntervalIntegrable (timeTerm f ψ T) volume 0 2
  space : ∀ ψ, LocalTest ψ → ∀ t ∈ uIcc 0 T,
    IntervalIntegrable (fun x => flux t x * deriv (ψ t) x) volume 0 2
end WeakPeriod
end PeriodicEuler
end

section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PeriodicEuler
namespace Localize
variable {u v : Profile} {base : State} {δ a b : ℝ}

/-- The small-data class used only on the covering line. -/
structure LineData (base : State) (ρ : ℝ) (f : Profile) : Prop where
  right : ∀ x, ContinuousWithinAt f (Ici x) x
  near : ∀ x, dist (f x) base ≤ ρ
  variation : eVariationOn f univ ≤ ENNReal.ofReal ρ
  tails : ∃ l r : ℝ, l ≤ r ∧ ∀ x, x ∉ Icc l r → f x = base

/-- E2/E3 inputs on the line. The predicate `line` selects trajectories of
the standard line semigroup. Existence is needed only for constant tails.
Finite speed and the initial condition are stated up to spatial null sets.
The trace, BV and chart conditions refer to the chosen representatives. -/
structure LineSolver (G : Gas) (base : State) where
  radius : ℝ
  radius_pos : 0 < radius
  speed : ℝ
  speed_nonneg : 0 ≤ speed
  line : Flow → Prop
  solve : ∀ f, LineData base radius f → ∃ V, line V ∧ V 0 =ᵐ[volume] f
  right : ∀ {V}, line V → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ContinuousWithinAt (V t) (Ici x) x
  bv : ∀ {V}, line V → ∀ t ∈ Icc (0 : ℝ) 1, BoundedVariationOn (V t) univ
  chart : ∀ {V}, line V → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, InChart G (V t x)
  translate : ∀ {V}, line V → ∀ d : ℝ, line (fun t x => V t (x + d))
  finiteSpeed : ∀ {V W}, line V → line W → ∀ a b : ℝ, a < b →
    EqOn (V 0) (W 0) (Ioo a b) → ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ᵐ x : ℝ, x ∈ Ioo (a + speed*t) (b - speed*t) → V t x = W t x
namespace LineSolver
variable {G : Gas} (L : LineSolver G base) {U V W : Flow} {t x : ℝ}

/-- Two periods starting at y use the data on [y-c-1,y+2+c+1].
The spare unit on each side keeps the endpoints strictly inside the cone. -/
def periods : ℕ := ⌈2 * L.speed + 4⌉₊

def smallRadius : ℝ := L.radius / ((L.periods : ℝ) + 2)

/-- A spatial section of the open cone from (a,b). -/
def cone (a b t : ℝ) : Set ℝ := Ioo (a + L.speed*t) (b - L.speed*t)

/-- A candidate can use a different extension, cutoff and cone at every
space-time point. It need only be represented there by a line trajectory whose
initial interval of agreement contains the backward cone in its interior. -/
def Patched (u : Profile) (U : Flow) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∃ V, L.line V ∧ ∃ a b,
    EqOn (V 0) u (Ioo a b) ∧ x ∈ L.cone a b t ∧ U t x = V t x
variable {L}

/-- The optional time-translation input is used only to compare a restart
with an existing patch. Only the remaining part of a line run must be realized. -/
def Resumable (L : LineSolver G base) : Prop :=
  ∀ {W}, L.line W → ∀ s ∈ Icc (0 : ℝ) 1, ∃ R, L.line R ∧
    EqOn R (fun t => W (s+t)) (Icc 0 (1-s))
end LineSolver
end Localize
end PeriodicEuler
end

section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory
open scoped Topology ENNReal
namespace RectBV

abbrev Point := ℝ × ℝ

def box (H : ℝ) := Ioo (0:ℝ) H ×ˢ Ioo (0:ℝ) 2

def support (ψ : ScalarField) (a b : ℝ) : Prop :=
  ∃ A B : Set ℝ, IsCompact A ∧ IsCompact B ∧ A ⊆ Ioo a b ∧ B ⊆ Ioo 0 2 ∧
    ∀ t x, t ∉ A ∨ x ∉ B → ψ t x = 0

/-- Upper bound in the dual definition of the variation of the
distributional time derivative of one scalar component. -/
def timeTest (u : ScalarField) (a b M : ℝ) : Prop :=
  ∀ ψ : ScalarField, ContDiff ℝ 1 (Function.uncurry ψ) → support ψ a b →
    (∀ t x, |ψ t x| ≤ 1) →
    |∫ t in a..b, ∫ x in (0:ℝ)..2, u t x * deriv (fun r => ψ r x) t| ≤ M

def coord : Fin 3 → State → ℝ := ![velocity, pressure, entropy]

/-- Input data for the directional BV criterion. Pointwise variation
of the spatial sections bounds their essential variation. -/
structure Domain (U : Flow) (V : Set State) (H : ℝ) : Prop where
  positive : 0 < H
  compact : IsCompact V
  inside : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc (0:ℝ) 2, U t x ∈ V
  measurable : Measurable (fun z : ↥(Icc (0:ℝ) H) × ℝ => U z.1 z.2)
  space : ∃ K : ℝ, ∀ t ∈ Icc 0 H, eVariationOn (U t) (Icc 0 2) ≤ ENNReal.ofReal K
  time : ∃ M : ℝ, ∀ i, timeTest (field U (coord i)) 0 H M

/-- Common jump data and diffuse derivative for the state. Length
denotes Euclidean arclength on the jump set. The normal is oriented
to have nonnegative spatial component. -/
structure Data where
  μ : Measure Point
  value : Point → State
  dt : Point → State
  dx : Point → State
  J : Set Point
  length : Measure Point
  plus : Point → State
  minus : Point → State
  nt : Point → ℝ
  nx : Point → ℝ
namespace Data
variable (D : Data)

def diffuse (f g : State → ℝ) (z : Point) :=
  fderiv ℝ f (D.value z) (D.dt z) + fderiv ℝ g (D.value z) (D.dx z)

def density (f g : State → ℝ) (z : Point) :=
  D.nt z * (f (D.plus z) - f (D.minus z)) + D.nx z * (g (D.plus z) - g (D.minus z))

def weight (i : Fin 3) (z : Point) :=
  ENNReal.ofReal |D.nt z * (coord i (D.plus z) - coord i (D.minus z))|

def spatial := D.length.withDensity (fun z => ENNReal.ofReal (D.nx z))

/-- Spatial sections and side traces of the precise representative
as in the slicing theorem. The representative need agree with the
given function only almost everywhere in space. -/
def Section (u : Profile) (t : ℝ) : Prop :=
  ∃ v : Profile, v =ᵐ[volume.restrict (Ioo (0:ℝ) 2)] u ∧
    ∀ x ∈ Ioo (0:ℝ) 2, ((t,x) ∈ D.J ↔ ¬ ContinuousAt v x) ∧
      ((t,x) ∈ D.J → 0 < D.nx (t,x) ∧ D.plus (t,x) ≠ D.minus (t,x) ∧
        Tendsto v (𝓝[>] x) (𝓝 (D.plus (t,x))) ∧
        Tendsto v (𝓝[<] x) (𝓝 (D.minus (t,x))))

/-- Distributional derivative of a pair of Lipschitz C¹ observables.
Only tests supported in the open rectangle occur. -/
def Formula (U : Flow) (H : ℝ) : Prop :=
  ∀ f g : State → ℝ, ContDiff ℝ 1 f → (∃ L, LipschitzWith L f) →
    ContDiff ℝ 1 g → (∃ L, LipschitzWith L g) →
    Integrable (D.diffuse f g) D.μ ∧ Integrable (D.density f g) D.length ∧
      ∀ ψ : ScalarField, ContDiff ℝ 1 (Function.uncurry ψ) → support ψ 0 H →
        -WeakPeriod.localIntegral (field U f) (field U g) ψ H =
          (∫ z, ψ z.1 z.2 * D.diffuse f g z ∂D.μ) +
          (∫ z, ψ z.1 z.2 * D.density f g z ∂D.length)

/-- Slicing, Volpert chain rule and the coarea formula for projection
onto the time axis. The bound for one jump column follows from the
variation of the corresponding scalar derivative on the open strip. -/
structure Split (U : Flow) (V : Set State) (H : ℝ) : Prop where
  disjoint : D.μ ⟂ₘ D.length
  precise : ∀ᵐ z ∂D.μ, z ∈ box H ∧ D.value z ∈ V
  jumps : ∀ᵐ z ∂D.length, z ∈ box H ∧ z ∈ D.J ∧ D.plus z ≠ D.minus z ∧
    0 ≤ D.nx z ∧ D.nt z ^ 2 + D.nx z ^ 2 = 1
  measurable : Measurable D.nx
  weight_measurable : ∀ i, Measurable (D.weight i)
  time : ∀ (i : Fin 3) (a b M : ℝ), 0 ≤ a → a ≤ b → b ≤ H →
    timeTest (field U (coord i)) a b M →
    D.length.withDensity (D.weight i) (Prod.fst ⁻¹' Ioo a b) ≤ ENNReal.ofReal M
  sections : ∀ᵐ t ∂volume.restrict (Ioo 0 H), D.Section (U t) t
  coarea : ∀ A : Set Point, MeasurableSet A →
    D.spatial A = ∫⁻ t in Icc 0 H, ∑' x : ℝ,
      if (t,x) ∈ A ∧ (t,x) ∈ D.J then (1 : ℝ≥0∞) else 0
  formula : D.Formula U H
end Data

/-- The only BV input on the plane. See the guide for correspondence
with Ambrosio, Fusco and Pallara, Chapters 2 and 3. -/
def Theory : Prop :=
  ∀ (U : Flow) (V : Set State) (H : ℝ), Domain U V H → ∃ D : Data, D.Split U V H
end RectBV
end PeriodicEuler
end

end
end
