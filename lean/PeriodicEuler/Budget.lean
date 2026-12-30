-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Budget

/-! Lemma 2.8. Spatial means use the unit period, as in `pairing`. -/

/-- A slice in conserved coordinates, with entropy expressed in those coordinates. -/
structure Slice (q : Profile) (S : State → ℝ) (qbar : State) : Prop where
  integrable : IntervalIntegrable q volume 0 1
  mean : (∫ x in (0 : ℝ)..1, q x) = qbar
  entropy : IntervalIntegrable (fun x => S (q x)) volume 0 1

def tangent (S : State → ℝ) (qbar : State) (L : State →L[ℝ] ℝ) (z : State) : ℝ :=
  S qbar + L (z - qbar)

section Slices

variable {q p : Profile} {S : State → ℝ} {qbar : State} {C d : ℝ}
  {L : State →L[ℝ] ℝ}

theorem Slice.affine_mean (h : Slice q S qbar) (L : State →L[ℝ] ℝ) :
    IntervalIntegrable (fun x => tangent S qbar L (q x)) volume 0 1 ∧
    (∫ x in (0 : ℝ)..1, tangent S qbar L (q x)) = S qbar := by
  have hi := h.integrable.sub (intervalIntegrable_const (c := qbar))
  have hl : IntervalIntegrable (fun x => L (q x - qbar)) volume 0 1 :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  refine ⟨intervalIntegrable_const.add hl, ?_⟩
  unfold tangent
  rw [intervalIntegral.integral_add intervalIntegrable_const hl,
    L.intervalIntegral_comp_comm hi,
    intervalIntegral.integral_sub h.integrable intervalIntegrable_const, h.mean]
  simp

theorem Slice.jensen (h : Slice q S qbar)
    (upper : ∀ x ∈ Icc (0 : ℝ) 1, S (q x) ≤ tangent S qbar L (q x)) :
    (∫ x in (0 : ℝ)..1, S (q x)) ≤ S qbar := by
  obtain ⟨hi, he⟩ := h.affine_mean L
  exact (intervalIntegral.integral_mono_on zero_le_one h.entropy hi upper).trans_eq he

theorem Slice.taylor (h : Slice q S qbar)
    (lower : ∀ x ∈ Icc (0 : ℝ) 1,
      tangent S qbar L (q x) - C * dist (q x) qbar ^ 2 ≤ S (q x))
    (hi : IntervalIntegrable (fun x => dist (q x) qbar ^ 2) volume 0 1) :
    S qbar - C * (∫ x in (0 : ℝ)..1, dist (q x) qbar ^ 2) ≤
      ∫ x in (0 : ℝ)..1, S (q x) := by
  obtain ⟨ht, he⟩ := h.affine_mean L
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (ht.sub (hi.const_mul C)) h.entropy lower
  rwa [intervalIntegral.integral_sub ht (hi.const_mul C), he,
    intervalIntegral.integral_const_mul] at hle

/-- The loss depends only on the earlier slice's mean-square fluctuation. -/
theorem Slice.increment_meanSquare (hs : Slice q S qbar) (ht : Slice p S qbar)
    (upper : ∀ x ∈ Icc (0 : ℝ) 1, S (p x) ≤ tangent S qbar L (p x))
    (lower : ∀ x ∈ Icc (0 : ℝ) 1,
      tangent S qbar L (q x) - C * dist (q x) qbar ^ 2 ≤ S (q x))
    (hi : IntervalIntegrable (fun x => dist (q x) qbar ^ 2) volume 0 1) :
    (∫ x in (0 : ℝ)..1, S (p x)) - (∫ x in (0 : ℝ)..1, S (q x)) ≤
      C * (∫ x in (0 : ℝ)..1, dist (q x) qbar ^ 2) := by
  rw [sub_le_comm]
  exact (sub_le_sub_right (ht.jensen upper) _).trans (hs.taylor lower hi)

theorem Slice.meanSquare_le (h : Slice q S qbar)
    (osc : ∀ x ∈ Icc (0 : ℝ) 1, dist (q x) qbar ≤ d) :
    IntervalIntegrable (fun x => dist (q x) qbar ^ 2) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, dist (q x) qbar ^ 2) ≤ d ^ 2 := by
  have hsq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      dist (q x) qbar ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ dist_nonneg (osc x hx) 2
  have hi : IntervalIntegrable (fun x => dist (q x) qbar ^ 2) volume 0 1 := by
    apply (intervalIntegrable_const (c := d ^ 2)).mono_fun'
    · exact ((continuous_id.dist continuous_const).pow 2).comp_aestronglyMeasurable
        h.integrable.aestronglyMeasurable_restrict_uIoc
    · rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (dist (q x) qbar))] using
        hsq x (Ioc_subset_Icc_self hx)
  refine ⟨hi, ?_⟩
  simpa using intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const hsq

theorem Slice.increment (hs : Slice q S qbar) (ht : Slice p S qbar) (hC : 0 ≤ C)
    (upper : ∀ x ∈ Icc (0 : ℝ) 1, S (p x) ≤ tangent S qbar L (p x))
    (lower : ∀ x ∈ Icc (0 : ℝ) 1,
      tangent S qbar L (q x) - C * dist (q x) qbar ^ 2 ≤ S (q x))
    (osc : ∀ x ∈ Icc (0 : ℝ) 1, dist (q x) qbar ≤ d) :
    (∫ x in (0 : ℝ)..1, S (p x)) - (∫ x in (0 : ℝ)..1, S (q x)) ≤ C * d ^ 2 := by
  obtain ⟨hi, hsq⟩ := hs.meanSquare_le osc
  exact (hs.increment_meanSquare ht upper lower hi).trans (mul_le_mul_of_nonneg_left hsq hC)

/-- Average the pairwise oscillation bound over the other point. -/
theorem Slice.dist_mean_le (h : Slice q S qbar) {x : ℝ}
    (osc : ∀ y ∈ Icc (0 : ℝ) 1, dist (q x) (q y) ≤ d) : dist (q x) qbar ≤ d := by
  have hle : ‖∫ y in (0 : ℝ)..1, q x - q y‖ ≤ d * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le zero_le_one]
    exact fun y hy => (dist_eq_norm _ _).symm.le.trans (osc y (Ioc_subset_Icc_self hy))
  rw [intervalIntegral.integral_sub intervalIntegrable_const h.integrable, h.mean] at hle
  simpa [dist_eq_norm] using hle

end Slices

def conservedMean (G : Gas) (u : Profile) : State :=
  ∫ x in (0 : ℝ)..1, conserved G (u x)

section Euler

variable {G : Gas} {U : Flow} {u : Profile} {s t C d : ℝ}

/-- Test a scalar conservation law with the constant one. -/
theorem scalar_mean {f flux : ScalarField} (h : Conserves f flux t) :
    (∫ x in (0 : ℝ)..1, f t x) = ∫ x in (0 : ℝ)..1, f 0 x := by
  have htest : Test (fun _ _ => 1) := ⟨contDiff_const, fun _ _ => rfl⟩
  simpa [pairing, weakIntegral, sub_eq_zero] using h _ htest

theorem components (hf : LocalFields G U t) (hs : s ∈ Icc 0 t) :
    IntervalIntegrable (conserved G ∘ U s) volume 0 1 ∧
    conservedMean G (U s) =
      ((∫ x in (0 : ℝ)..1, field U G.volumeAt s x),
       (∫ x in (0 : ℝ)..1, field U velocity s x),
       (∫ x in (0 : ℝ)..1, field U G.energyAt s x)) := by
  have hv := ((hf G.volumeAt (by simp)).2 s hs).mono_set Ioc_subset_Icc_self
  have hu := ((hf velocity (by simp)).2 s hs).mono_set Ioc_subset_Icc_self
  have he := ((hf G.energyAt (by simp)).2 s hs).mono_set Ioc_subset_Icc_self
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hv.integrable.prodMk (hu.integrable.prodMk he.integrable)), ?_⟩
  simp only [conservedMean, intervalIntegral.integral_of_le zero_le_one]
  exact (integral_pair hv.integrable (hu.integrable.prodMk he.integrable)).trans
    (congrArg (Prod.mk _) (integral_pair hu.integrable he.integrable))

/-- The three weak laws give the vector mean even on a finite time interval. -/
theorem conserved_mean (ht : 0 ≤ t) (hf : LocalFields G U t) (hb : Balance G U t) :
    conservedMean G (U t) = conservedMean G (U 0) := by
  rw [(components hf (right_mem_Icc.mpr ht)).2, (components hf (left_mem_Icc.mpr ht)).2,
    scalar_mean hb.1, scalar_mean hb.2.1, scalar_mean hb.2.2.1]

/-- Local thermodynamic input at the conserved mean. The domain is in
primitive coordinates, so only the states visited by the solution need lie in it. -/
structure EntropyLaw (G : Gas) (qbar : State) (C : ℝ) where
  domain : Set State
  S : State → ℝ
  L : State →L[ℝ] ℝ
  nonneg : 0 ≤ C
  represents : ∀ z ∈ domain, S (conserved G z) = entropy z
  upper : ∀ z ∈ domain, S (conserved G z) ≤ tangent S qbar L (conserved G z)
  lower : ∀ z ∈ domain,
    tangent S qbar L (conserved G z) - C * dist (conserved G z) qbar ^ 2 ≤ S (conserved G z)

variable (law : EntropyLaw G (conservedMean G u) C)

/-- Only the balances up to the later time are needed during continuation. -/
def BalancesThrough (G : Gas) (u : Profile) (U : Flow) (T : ℝ) : Prop :=
  U 0 = u ∧ ∀ r ∈ Icc 0 T, LocalFields G U r ∧ Balance G U r

theorem BalancesThrough.of_solution (h : EntropySolution G u U) (T : ℝ) :
    BalancesThrough G u U T :=
  ⟨h.1, fun r hr => (h.2 r hr.1).2.2⟩

theorem EntropyLaw.slice {T : ℝ} (hU : BalancesThrough G u U T) (ht : t ∈ Icc 0 T)
    (htD : MapsTo (U t) (Icc 0 1) law.domain) :
    Slice (conserved G ∘ U t) law.S (conservedMean G u) := by
  obtain ⟨hf, hb⟩ := hU.2 t ht
  refine ⟨(components hf (right_mem_Icc.mpr ht.1)).1, ?_, ?_⟩
  · exact (conserved_mean ht.1 hf hb).trans (congrArg (conservedMean G) hU.1)
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    exact ((hf entropy (by simp)).2 t (right_mem_Icc.mpr ht.1)).congr_fun
      (fun x hx => (law.represents (U t x) (htD hx)).symm) measurableSet_Icc

theorem EntropyLaw.period_eq (htD : MapsTo (U t) (Icc 0 1) law.domain) :
    periodEntropy U t = ∫ x in (0 : ℝ)..1, law.S (conserved G (U t x)) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun x hx => (law.represents _ (htD hx)).symm

theorem EntropyLaw.increment (hU : BalancesThrough G u U t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hsD : MapsTo (U s) (Icc 0 1) law.domain) (htD : MapsTo (U t) (Icc 0 1) law.domain)
    (osc : ∀ x ∈ Icc (0 : ℝ) 1, dist (conserved G (U s x)) (conservedMean G u) ≤ d) :
    periodEntropy U t - periodEntropy U s ≤ C * d ^ 2 := by
  rw [law.period_eq htD, law.period_eq hsD]
  have hslice := law.slice hU (right_mem_Icc.mpr (hs.trans hst)) htD
  exact (law.slice hU ⟨hs, hst⟩ hsD).increment hslice law.nonneg
    (fun _ hx => law.upper _ (htD hx)) (fun _ hx => law.lower _ (hsD hx)) osc

/-- The wave estimate need only bound the variation of the conserved profile
at the starting time. -/
theorem EntropyLaw.of_variation (hU : BalancesThrough G u U t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hsD : MapsTo (U s) (Icc 0 1) law.domain) (htD : MapsTo (U t) (Icc 0 1) law.domain)
    {M A K : ℝ} (hv : VarLe (conserved G ∘ U s) (M * (A + K))) :
    periodEntropy U t - periodEntropy U s ≤ C * M ^ 2 * (A + K) ^ 2 := by
  rw [mul_assoc, ← mul_pow]
  apply law.increment hU hs hst hsD htD
  intro x hx
  apply (law.slice hU ⟨hs, hst⟩ hsD).dist_mean_le (x := x)
  intro y hy
  rw [← ENNReal.ofReal_le_ofReal_iff hv.1, ← edist_dist]
  exact (eVariationOn.edist_le _ hx hy).trans hv.2

/-- Initial closeness is measured in the primitive variables. Only a local
Lipschitz estimate relative to the reference state is used. -/
theorem EntropyLaw.initial (hU : BalancesThrough G u U t) (ht : 0 ≤ t)
    (huD : MapsTo u (Icc 0 1) law.domain) (htD : MapsTo (U t) (Icc 0 1) law.domain)
    {base : State} {M δ : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ z ∈ law.domain, dist (conserved G z) (conserved G base) ≤ M * dist z base)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1, dist (u x) base ≤ δ) :
    periodEntropy U t - periodEntropy U 0 ≤ C * (2 * M) ^ 2 * δ ^ 2 := by
  have h0 : MapsTo (U 0) (Icc 0 1) law.domain := hU.1.symm ▸ huD
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      dist (conserved G (U 0 x)) (conserved G base) ≤ M * δ := by
    rw [hU.1]
    exact (hlip _ (huD hx)).trans (mul_le_mul_of_nonneg_left (hδ x hx) hM)
  rw [mul_assoc, ← mul_pow]
  apply law.increment hU le_rfl ht h0 htD
  intro x hx
  apply (law.slice hU (left_mem_Icc.mpr ht) h0).dist_mean_le (x := x)
  intro y hy
  rw [mul_assoc, two_mul]
  exact (dist_triangle_right _ _ (conserved G base)).trans (add_le_add (hb x hx) (hb y hy))

end Euler

/-- Shocks in one period, indexed for example by their positions. Use zero
strength and jump for inactive indices. Jumps are right trace minus left trace. -/
structure Shocks (ι : Type*) where
  strength : ℝ → ι → ℝ
  speed : ℝ → ι → ℝ
  jump : ℝ → ι → ℝ

namespace Shocks

/-- Use the half-open period to count the seam once. The speed and the
identification of downward velocity jumps with physical shocks are PDE data. -/
def ofFlow (U : Flow) (speed : ScalarField) : Shocks (Ico (0 : ℝ) 1) where
  strength r x := max (Function.leftLim (field U velocity r) x - field U velocity r x) 0
  speed r x := speed r x
  jump r x := field U entropy r x - Function.leftLim (field U entropy r) x

variable {ι : Type*} (F : Shocks ι)

def density (r : ℝ) (i : ι) := -F.speed r i * F.jump r i
def rate (r : ℝ) := ∑' i, F.density r i
def cubes (r : ℝ) := ∑' i, |F.strength r i| ^ 3

theorem ofFlow_cubes (U : Flow) (speed : ScalarField) (r : ℝ) :
    (ofFlow U speed).cubes r = ∑' x : Ico (0 : ℝ) 1,
      max (Function.leftLim (field U velocity r) x - field U velocity r x) 0 ^ 3 := by
  exact tsum_congr fun _ => congrArg (fun a : ℝ => a ^ 3)
    (abs_of_nonneg (le_max_right _ (0 : ℝ)))

/-- Local shock inequality and regularity of the time slices of the production
measure. Integrability of the cubic sum will follow by comparison. -/
structure OnInterval (c s t : ℝ) : Prop where
  positive : 0 < c
  measurable : AEStronglyMeasurable F.cubes (volume.restrict (Icc s t))
  integrable : IntegrableOn F.rate (Icc s t)
  pointwise : ∀ᵐ r ∂volume.restrict (Icc s t),
    Summable (F.density r) ∧ ∀ i, c * |F.strength r i| ^ 3 ≤ F.density r i

variable {F} {s t c : ℝ} {U : Flow}

theorem cubes_nonneg (F : Shocks ι) (r : ℝ) : 0 ≤ F.cubes r :=
  tsum_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem OnInterval.sum_le (h : F.OnInterval c s t) :
    ∀ᵐ r ∂volume.restrict (Icc s t),
      Summable (fun i => |F.strength r i| ^ 3) ∧ F.cubes r ≤ c⁻¹ * F.rate r := by
  filter_upwards [h.pointwise] with r hr
  have hi := hr.1.mul_left c⁻¹
  have hle (i : ι) : |F.strength r i| ^ 3 ≤ c⁻¹ * F.density r i :=
    (le_inv_mul_iff₀ h.positive).mpr (hr.2 i)
  have hsum := Summable.of_nonneg_of_le (fun i => pow_nonneg (abs_nonneg _) _) hle hi
  exact ⟨hsum, (hsum.tsum_le_tsum hle hi).trans_eq (hr.1.tsum_mul_left _)⟩

theorem OnInterval.integral_le (h : F.OnInterval c s t) :
    IntegrableOn F.cubes (Icc s t) ∧
    (∫ r in Icc s t, F.cubes r) ≤ c⁻¹ * ∫ r in Icc s t, F.rate r := by
  have hi := h.integrable.integrable.const_mul c⁻¹
  have hf : IntegrableOn F.cubes (Icc s t) := by
    apply hi.mono' h.measurable
    filter_upwards [h.sum_le] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (F.cubes_nonneg r)]
    exact hr.2
  refine ⟨hf, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hf hi (h.sum_le.mono fun _ hr => hr.2)

/-- Integrated BV chain rule with both time traces. Identification of the
shock set, the absence of diffuse production and the jump formula are PDE inputs. -/
def ChainRule (F : Shocks ι) (U : Flow) (s t : ℝ) : Prop :=
  periodEntropy U t - periodEntropy U s = ∫ r in Icc s t, F.rate r

theorem OnInterval.budget (h : F.OnInterval c s t) (chain : F.ChainRule U s t) :
    periodEntropy U s ≤ periodEntropy U t ∧
    IntegrableOn F.cubes (Icc s t) ∧ (0 ≤ᵐ[volume.restrict (Icc s t)] F.cubes) ∧
    (∫ r in Icc s t, F.cubes r) ≤ c⁻¹ * (periodEntropy U t - periodEntropy U s) := by
  have hp : 0 ≤ᵐ[volume.restrict (Icc s t)] F.rate := by
    filter_upwards [h.pointwise] with r hr
    exact tsum_nonneg fun i =>
      (mul_nonneg h.positive.le (pow_nonneg (abs_nonneg _) _)).trans (hr.2 i)
  rw [← sub_nonneg, show periodEntropy U t - periodEntropy U s = _ from chain]
  exact ⟨integral_nonneg_of_ae hp, h.integral_le.1,
    Eventually.of_forall F.cubes_nonneg, h.integral_le.2⟩

theorem monotone (H : ∀ s t : ℝ, 0 ≤ s → s ≤ t → F.OnInterval c s t ∧ F.ChainRule U s t) :
    MonotoneOn (periodEntropy U) (Ici 0) := by
  intro s hs t _ hst
  obtain ⟨h, chain⟩ := H s t hs hst
  exact (h.budget chain).1

/-- For approximate solutions the other fronts contribute a signed residual.
The duration is kept explicit, including on a run of length at most one. -/
theorem OnInterval.approximate (h : F.OnInterval c s t) (hst : s ≤ t)
    {err : ℝ → ℝ} {b : ℝ} (hi : IntegrableOn err (Icc s t))
    (hb : ∀ᵐ r ∂volume.restrict (Icc s t), |err r| ≤ b)
    (chain : periodEntropy U t - periodEntropy U s =
      ∫ r in Icc s t, F.rate r + err r) :
    (∫ r in Icc s t, F.cubes r) ≤
      c⁻¹ * (periodEntropy U t - periodEntropy U s + b * (t - s)) := by
  rw [chain, integral_add h.integrable hi]
  have hnorm : |∫ r in Icc s t, err r| ≤ b * (t - s) := by
    rw [← Real.norm_eq_abs, ← Real.volume_real_Icc_of_le hst]
    apply norm_setIntegral_le_of_norm_le_const_ae measure_Icc_lt_top
    simpa only [Real.norm_eq_abs] using hb
  refine h.integral_le.2.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h.positive.le))
  rw [add_assoc]
  exact le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans hnorm))

end Shocks

/-- Endpoint convergence provided by the local front tracking theory. -/
structure TraceLimit (V : ℝ → Flow) (U : Flow) (t : ℝ) : Prop where
  limitBV : PeriodBV (U t)
  approxBV : ∀ᶠ ε in 𝓝[>] (0 : ℝ), PeriodBV (V ε t)
  l1 : Tendsto (fun ε => ∫ x in (0 : ℝ)..1, dist (V ε t x) (U t x)) (𝓝[>] 0) (𝓝 0)

section Approximation

variable {V : ℝ → Flow} {U : Flow} {s t : ℝ}

/-- Entropy is the last coordinate in the primitive variables. -/
theorem TraceLimit.entropy_tendsto (h : TraceLimit V U t) :
    Tendsto (fun ε => periodEntropy (V ε) t) (𝓝[>] 0) (𝓝 (periodEntropy U t)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h.l1
  filter_upwards [h.approxBV] with ε hε
  have hi : IntervalIntegrable (U t) volume 0 1 :=
    h.limitBV.2.2.intervalIntegrable (by rw [uIcc_of_le zero_le_one])
  have hj : IntervalIntegrable (V ε t) volume 0 1 :=
    hε.2.2.intervalIntegrable (by rw [uIcc_of_le zero_le_one])
  have hu : IntervalIntegrable (fun x => entropy (U t x)) volume 0 1 :=
    ⟨hi.1.snd.snd, hi.2.snd.snd⟩
  have hv : IntervalIntegrable (fun x => entropy (V ε t x)) volume 0 1 :=
    ⟨hj.1.snd.snd, hj.2.snd.snd⟩
  simp only [dist_eq_norm, periodEntropy, ← intervalIntegral.integral_sub hv hu]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  apply intervalIntegral.integral_mono_on zero_le_one (hv.sub hu).norm (hj.sub hi).norm
  intro x _
  exact (norm_snd_le (V ε t x - U t x).2).trans (norm_snd_le _)

/-- The front tracking limsup in Lemma 2.8. The local theory supplies L¹
convergence at both endpoints. The nonphysical fronts contribute the error. -/
theorem Shocks.approx_limsup {ι : Type*} {F : ℝ → Shocks ι} {c M : ℝ}
    (hst : s ≤ t) (hs : TraceLimit V U s) (ht : TraceLimit V U t)
    (fronts : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (F ε).OnInterval c s t ∧
      ∃ err : ℝ → ℝ, IntegrableOn err (Icc s t) ∧
        (∀ᵐ r ∂volume.restrict (Icc s t), |err r| ≤ M * ε) ∧
        periodEntropy (V ε) t - periodEntropy (V ε) s =
          ∫ r in Icc s t, (F ε).rate r + err r) :
    limsup (fun ε => ∫ r in Icc s t, (F ε).cubes r) (𝓝[>] 0) ≤
      c⁻¹ * (periodEntropy U t - periodEntropy U s) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb : Tendsto (fun ε => c⁻¹ * (periodEntropy (V ε) t - periodEntropy (V ε) s +
      M * ε * (t - s))) (𝓝[>] 0) (𝓝 (c⁻¹ * (periodEntropy U t - periodEntropy U s))) := by
    simpa using (((ht.entropy_tendsto.sub hs.entropy_tendsto).add
      ((he.const_mul M).mul_const (t - s))).const_mul c⁻¹)
  refine le_trans (limsup_le_limsup ?_ ?_ hb.isBoundedUnder_le) hb.limsup_eq.le
  · filter_upwards [fronts] with ε hε
    obtain ⟨h, err, hi, hle, chain⟩ := hε
    exact h.approximate hst hi hle chain
  · exact isCoboundedUnder_le_of_le _ (x := 0)
      fun ε => integral_nonneg ((F ε).cubes_nonneg)

end Approximation

end Budget
end PeriodicEuler
end
end
