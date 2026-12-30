-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MeasuredRun

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler
open OneStep Localize FrontConvergence

namespace RunInput.Row

set_option autoImplicit false
open scoped Classical

variable {p : Row} {r : Run} {t start B δ C H ε z : ℝ}

/-- Representative of a front in the half-open lift, with the seam on the right. -/
def site (p : Row) (z : ℝ) (i : Fin p.m) := liftAt z ((p.front i).x : Circle)

theorem site_mem (p : Row) (z : ℝ) (i : Fin p.m) :
    p.site z i ∈ Ioc z (z+1) := (AddCircle.equivIoc (1 : ℝ) z _).property

theorem site_injective
    (hd : Function.Injective (fun i => ((p.front i).x : Circle))) (z : ℝ) :
    Function.Injective (p.site z) :=
  fun _ _ he => hd ((AddCircle.equivIoc (1 : ℝ) z).injective (Subtype.ext he))

def frontsIn (p : Row) (z : ℝ) (J : Set ℝ) :=
  Finset.univ.filter (fun i => p.site z i ∈ J)

private theorem signed_eval {α ι : Type} [MeasurableSpace α] (s : Finset ι)
    (a : ι → α) (v : ι → ℝ) {J : Set α} (hJ : MeasurableSet J) :
    (∑ i ∈ s, VectorMeasure.dirac (a i) (v i) : SignedMeasure α) J =
      ∑ i ∈ s, if a i ∈ J then v i else 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]
    by_cases ha : a i ∈ J
    · rw [ite_eq_left ha, VectorMeasure.dirac_apply_of_mem hJ ha]
    · rw [ite_eq_right ha, VectorMeasure.dirac_apply_of_notMem ha]

/-- The full scalar increment identity, transported from the fundamental period
by the signed measure on the circle. No separation of fronts is needed here. -/
theorem Represents.atomic_increment (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1) (g : State → ℝ)
    (z x y : ℝ) (hxy : x ≤ y) :
    ∑ i ∈ p.frontsIn z (Ioc x y), (g (p.front i).right - g (p.front i).left) =
      g (r.profile t (clampAt z (z+1) y)) - g (r.profile t (clampAt z (z+1) x)) := by
  let a (i : Fin p.m) := ((p.front i).x : Circle)
  let v (i : Fin p.m) := g (p.front i).right - g (p.front i).left
  let μ : SignedMeasure Circle := ∑ i, VectorMeasure.dirac (a i) (v i)
  have hb (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ 1) :
      μ (Acoustic.arc u w) = g (r.profile t w) - g (r.profile t u) := by
    have hm (q : Circle) : q ∈ Acoustic.arc u w ↔ periodLift q ∈ Ioc u w := by
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hs' : s ∈ Ioc (0 : ℝ) (0+1) := by
          rw [zero_add]
          exact Ioc_subset_Ioc hu hw hs
        rwa [show periodLift (s : Circle) = s from AddCircle.equivIoc_coe_of_mem hs']
      · exact fun hs => ⟨_, hs, AddCircle.coe_equivIoc (a := 0)⟩
    unfold μ
    rw [signed_eval _ _ _ (Acoustic.measurable_arc (by linarith : w - u ≤ 1)),
      h.trace g w ⟨hu.trans huw, hw⟩, h.trace g u ⟨hu, huw.trans hw⟩,
      add_sub_add_left_eq_sub]
    simp only [EntropyStep.Jump.trace, jumps, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [hm, mem_Ioc, a, v]
    split_ifs <;> (first | ring1 | grind)
  have lo : z ≤ clampAt z (z+1) x := le_max_left _ _
  have hi : clampAt z (z+1) y ≤ z+1 := max_le (by linarith) (min_le_right _ _)
  have len : clampAt z (z+1) y - clampAt z (z+1) x ≤ 1 := by linarith
  have hp : Function.Periodic (fun u => g (r.profile t u)) 1 :=
    fun u => congrArg g (per u)
  have eq := Acoustic.arc_of_base hp hb (clamp_mono z (z+1) hxy) len
  refine Eq.trans ?_ eq
  unfold μ
  rw [signed_eval _ _ _ (Acoustic.measurable_arc len), frontsIn, Finset.sum_filter]
  unfold Acoustic.arc
  rw [← preimage_liftAt_Ioc]
  rfl

/-- At a distinct nontrivial front the scalar trace law itself identifies
both states. Test it with the indicators of the two indicated states. -/
theorem Represents.front_traces (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (i : Fin p.m) (hne : (p.front i).left ≠ (p.front i).right) :
    Function.leftLim (r.profile t) (p.site z i) = (p.front i).left ∧
      r.profile t (p.site z i) = (p.front i).right := by
  let x := p.site z i
  have hx : x ∈ Ioc z (z+1) := p.site_mem z i
  have near : ∀ᶠ u in 𝓝[<] x, ∀ j, p.site z j < x → p.site z j < u := by
    apply eventually_all.mpr
    intro j
    by_cases hj : p.site z j < x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hj)] with u hu
      exact fun _ => hu
    · exact Eventually.of_forall fun _ hlt => (hj hlt).elim
  have states : ∀ᶠ u in 𝓝[<] x,
      r.profile t u = (p.front i).left ∧ r.profile t x = (p.front i).right := by
    filter_upwards [near, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds hx.1)] with u hu hux hzu
    have lt : u < x := hux
    have one : p.frontsIn z (Ioc u x) = {i} := by
      ext j
      simp only [frontsIn, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioc,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hj'⟩
        exact site_injective hd z (hj'.eq_or_lt.resolve_right
          (fun e => (hu j e).not_ge hj.le))
      · rintro rfl
        exact ⟨lt, le_rfl⟩
    have test (s : State) := h.atomic_increment per (fun w => if w = s then 1 else 0) z u x lt.le
    have ub : u ∈ Icc z (z+1) := ⟨le_of_lt hzu, lt.le.trans hx.2⟩
    simp only [one, Finset.sum_singleton, clamp_eq (Ioc_subset_Icc_self hx), clamp_eq ub] at test
    have hl := test (p.front i).left
    have hr := test (p.front i).right
    simp only [ite_eq_right hne, ite_eq_right (Ne.symm hne), ite_true] at hl hr
    constructor <;> by_contra bad
    · rw [ite_eq_right bad] at hl
      split at hl <;> norm_num at hl
    · rw [ite_eq_right bad] at hr
      split at hr <;> norm_num at hr
  exact ⟨leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (states.mono fun _ hu => hu.1.symm)),
    states.exists.choose_spec.2⟩


theorem lift_eval (p : Row) (z : ℝ) (f : Bool) {J : Set ℝ} (hJ : MeasurableSet J) :
    p.lift z f J = ∑ i ∈ p.frontsIn z J, p.weight f i := by
  rw [frontsIn, Finset.sum_filter]
  exact signed_eval _ (p.site z) _ hJ

/-- Distinct positions prevent cancellation in each family. -/
theorem sound_le_V (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (J : Set ℝ) :
    ∑ i ∈ p.frontsIn z J, (p.front i).sound ≤ Limits.V (p.lift z) J := by
  have single (i : Fin p.m) : p.frontsIn z {p.site z i} = {i} := by
    ext j
    simp [frontsIn, (site_injective hd z).eq_iff]
  have dis : PairwiseDisjoint (↑(p.frontsIn z J) : Set (Fin p.m))
      (fun i => {p.site z i} : Fin p.m → Set ℝ) :=
    fun _ _ _ _ hne => disjoint_singleton.mpr fun e => hne (site_injective hd z e)
  have family (f : Bool) :
      ∑ i ∈ p.frontsIn z J, |p.weight f i| ≤ Limits.tv (p.lift z f) J := by
    calc
      _ ≤ ∑ i ∈ p.frontsIn z J, Limits.tv (p.lift z f) {p.site z i} := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hh := Limits.abs_le_tv (p.lift z f) (measurableSet_singleton (p.site z i))
        rwa [lift_eval _ _ _ (measurableSet_singleton _), single, Finset.sum_singleton] at hh
      _ = (p.lift z f).totalVariation.real (⋃ i ∈ p.frontsIn z J, {p.site z i}) :=
        (measureReal_biUnion_finset dis (fun _ _ => measurableSet_singleton _)).symm
      _ ≤ _ := measureReal_mono (iUnion₂_subset fun i hi =>
        singleton_subset_iff.mpr (Finset.mem_filter.mp hi).2)
  refine le_trans ?_ (add_le_add (family true) (family false))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases he : p.family i <;> simp [weight, he, sound_eq]

/-- The positive reference measure uses exactly the absolute pressure
increments. In particular a contact carries zero mass. -/
def pressureMass (p : Row) (z : ℝ) : FiniteMeasure ℝ :=
  let w (i : Fin p.m) := ENNReal.ofReal |pressure (p.front i).right - pressure (p.front i).left|
  haveI : ∀ i, IsFiniteMeasure (w i • Measure.dirac (p.site z i)) :=
    fun _ => Measure.smul_finite _ ENNReal.ofReal_ne_top
  ⟨∑ i, w i • Measure.dirac (p.site z i), inferInstance⟩

theorem pressureMass_integrable (p : Row) (z : ℝ) (f : ℝ → ℝ) :
    Integrable f (p.pressureMass z) := by
  change Integrable f (∑ i, ENNReal.ofReal
    |pressure (p.front i).right - pressure (p.front i).left| • Measure.dirac (p.site z i))
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem pressureMass_integral (p : Row) (z : ℝ) (f : ℝ → ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    (∫ x in J, f x ∂(p.pressureMass z : Measure ℝ)) =
      ∑ i ∈ p.frontsIn z J,
        |pressure (p.front i).right - pressure (p.front i).left| * f (p.site z i) := by
  rw [← integral_indicator hJ, frontsIn, Finset.sum_filter]
  change (∫ x, J.indicator f x ∂(∑ i, ENNReal.ofReal
    |pressure (p.front i).right - pressure (p.front i).left| • Measure.dirac (p.site z i))) = _
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, indicator_apply]
  split <;> simp

theorem pressureMass_real (p : Row) (z : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (p.pressureMass z : Measure ℝ).real J =
      ∑ i ∈ p.frontsIn z J, |pressure (p.front i).right - pressure (p.front i).left| := by
  simpa using p.pressureMass_integral z (fun _ => 1) hJ

/-- The numerator keeps the sign of the potential jump, and its entropy
argument can be frozen arbitrarily. Division by zero gives zero. -/
def pressureDensity (p : Row) (u : Profile) (z : ℝ) (φ : ℝ → ℝ → ℝ) : Density where
  W := p.pressureMass z
  value x s := (φ (pressure (u x)) s - φ (pressure (Function.leftLim u x)) s) /
    |pressure (u x) - pressure (Function.leftLim u x)|

variable {φ : ℝ → ℝ → ℝ}

/-- Atomic integral at an arbitrary entropy field, including the left trace. -/
theorem Represents.pressure_integral (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (φ : ℝ → ℝ → ℝ) (S : ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J, (p.pressureDensity (r.profile t) z φ).value x (S x)
      ∂(p.pressureMass z : Measure ℝ)) =
      ∑ i ∈ p.frontsIn z J, (φ (pressure (p.front i).right) (S (p.site z i)) -
        φ (pressure (p.front i).left) (S (p.site z i))) := by
  rw [pressureMass_integral _ _ _ hJ]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : pressure (p.front i).right = pressure (p.front i).left
  · simp [he]
  obtain ⟨hl, hr⟩ := h.front_traces per hd z i (fun e => he (congrArg pressure e.symm))
  simp only [pressureDensity, hr, hl]
  exact mul_div_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr he))


/-- Constant entropy gives the endpoint difference for every interval.
The normalized density is Lipschitz also away from the atoms. -/
theorem Represents.pressure_primitive (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (hC : 0 ≤ C)
    (lip : ∀ a b s w, |(φ a s - φ b s) - (φ a w - φ b w)| ≤ C * |s-w| * |a-b|) :
    Limits.Primitive ((p.pressureDensity (r.profile t) z φ).slice (r.profile t) z) φ C := by
  refine ⟨p.pressureMass_integrable z _, fun _ => p.pressureMass_integrable z _, ?_, ?_⟩
  · intro s x y hxy _
    exact (h.pressure_integral per hd z φ (fun _ => s) measurableSet_Ioc).trans
      (h.atomic_increment per (fun u => φ (pressure u) s) z x y hxy.le)
  · intro x w
    let a := pressure (r.profile t x)
    let b := pressure (Function.leftLim (r.profile t) x)
    let s := leftEntropy (r.profile t) z x
    change |(φ a s - φ b s) / |a-b| - ((φ a w - φ b w) / |a-b|)| ≤ C * |s-w|
    rw [← sub_div, abs_div, abs_abs]
    rcases (abs_nonneg (a-b)).eq_or_lt with he | hp
    · rw [← he, div_zero]
      exact mul_nonneg hC (abs_nonneg _)
    exact (div_le_iff₀ hp).mpr (lip a b s w)

/-- The entropy at an atom is the left entropy, including at the cut. -/
def potentialJump (φ : ℝ → ℝ → ℝ) (f : Front) :=
  φ (pressure f.right) (entropy f.left) - φ (pressure f.left) (entropy f.left)

theorem Represents.actual_integral (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (φ : ℝ → ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    let v := (p.pressureDensity (r.profile t) z φ).slice (r.profile t) z
    v.integral v.S J = ∑ i ∈ p.frontsIn z J, potentialJump φ (p.front i) := by
  refine (h.pressure_integral per hd z φ (leftEntropy (r.profile t) z) hJ).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : (p.front i).left = (p.front i).right
  · simp [potentialJump, he]
  rw [leftEntropy, clamp_eq (Ioc_subset_Icc_self (p.site_mem z i)),
    (h.front_traces per hd z i he).1]
  rfl

private theorem abs_pressure_le (f : Front) :
    |pressure f.right - pressure f.left| ≤ dist f.left f.right := by
  rw [dist_comm, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

private theorem pressure_bound (f : Front) (valid : f.Valid B δ) (law : JumpLaw f B) :
    |pressure f.right - pressure f.left| ≤ B * f.sound + f.extra := by
  have hp := abs_pressure_le f
  cases hf : f.kind <;>
    simp only [Front.Valid, JumpLaw, Front.sound, Front.extra, hf, add_zero, mul_zero,
      zero_add] at valid law ⊢
  · exact hp.trans valid.2.1
  · exact hp.trans valid.2.1
  · simp [law.2]
  · exact hp

private theorem extra_nonneg (f : Front) : 0 ≤ f.extra := by
  unfold Front.extra
  split <;> first | exact le_rfl | exact dist_nonneg

private theorem sound_nonneg (f : Front) : 0 ≤ f.sound := by
  rw [sound_eq]
  exact abs_nonneg _

private theorem sum_bound (h : p.Represents r t start B δ)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    {k A : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) (z : ℝ) (J : Set ℝ)
    (a : Fin p.m → ℝ)
    (ha : ∀ i, a i ≤ k * (p.front i).sound + A * (p.front i).extra) :
    ∑ i ∈ p.frontsIn z J, a i ≤ k * Limits.V (p.lift z) J + A * δ := by
  refine (Finset.sum_le_sum fun i _ => ha i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (sound_le_V hd z J) hk)
    (mul_le_mul_of_nonneg_left (le_trans ?_ h.extra) hA)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => extra_nonneg _)

/-- One local bound per front suffices for all four fields of Pressure.
The row tolerance pays for the pressure mass, and A times that tolerance
pays for nonphysical errors in the signed difference. -/
theorem Represents.pressure_of_increments (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (hC : 0 ≤ C) (hB : B ≤ C)
    (lip : ∀ a b s w, |(φ a s - φ b s) - (φ a w - φ b w)| ≤ C * |s-w| * |a-b|)
    {A : ℝ} (hA : 0 ≤ A) (err : δ ≤ ε) (errA : A * δ ≤ ε)
    (inc : ∀ i, |p.weight true i - p.weight false i - potentialJump φ (p.front i)| ≤
      C * H^2 * (p.front i).sound + A * (p.front i).extra) :
    Pressure ((p.pressureDensity (r.profile t) z φ).slice (r.profile t) z)
      (p.lift z) φ C H ε := by
  refine ⟨h.pressure_primitive per hd z hC lip, ?_, ?_, ?_⟩
  · intro x y hxy _
    change |pressure (r.profile t (clampAt z (z+1) y)) -
      pressure (r.profile t (clampAt z (z+1) x))| ≤ (p.pressureMass z : Measure ℝ).real _
    rw [← h.atomic_increment per pressure z x y hxy.le, pressureMass_real _ _ measurableSet_Ioc]
    exact Finset.abs_sum_le_sum_abs _ _
  · intro x y _ _
    change (p.pressureMass z : Measure ℝ).real (Ioc x y) ≤ _
    rw [pressureMass_real _ _ measurableSet_Ioc]
    refine (sum_bound h hd hC zero_le_one z (Ioc x y) _ ?_).trans
      (add_le_add le_rfl (by simpa using err : 1 * δ ≤ ε))
    intro i
    rw [one_mul]
    exact (pressure_bound _ (h.valid i).2 (h.law i)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hB (sound_nonneg _)) le_rfl)
  · intro x y _ _
    rw [lift_eval _ _ _ measurableSet_Ioc, lift_eval _ _ _ measurableSet_Ioc,
      h.actual_integral per hd z φ measurableSet_Ioc, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((sum_bound h hd (mul_nonneg hC (sq_nonneg H)) hA z _ _ inc).trans
        (add_le_add le_rfl errA))


variable {F : RiemannSolver} {base : State} {radius K D M A : ℝ}

/-- A cubic defect constant D and a strength cap M H require D M² ≤ C.
The reciprocal speed has Lipschitz constant K on just the chosen chart. -/
theorem Represents.pressure_of_cubic (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (hb : 0 ≤ radius) (hK : 0 ≤ K)
    (lip : ∀ x ∈ closedBall base radius, ∀ y ∈ closedBall base radius,
      |(F.speed x)⁻¹ - (F.speed y)⁻¹| ≤ K * dist x y)
    (cap : ∀ i, (p.front i).sound ≤ M * H)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : B ≤ C) (hKC : K ≤ C) (hDC : D * M^2 ≤ C)
    (err : δ ≤ ε) (errA : A * δ ≤ ε)
    (inc : ∀ i, |p.weight true i - p.weight false i -
        potentialJump (localPotential F base radius) (p.front i)| ≤
      D * (p.front i).sound^3 + A * (p.front i).extra) :
    Pressure ((p.pressureDensity (r.profile t) z (localPotential F base radius)).slice
      (r.profile t) z) (p.lift z) (localPotential F base radius) C H ε := by
  have hc := hK.trans hKC
  refine h.pressure_of_increments per hd z hc hB (localPotential_lip hb hc ?_) hA err errA ?_
  · exact fun x hx y hy => (lip x hx y hy).trans
      (mul_le_mul_of_nonneg_right hKC dist_nonneg)
  intro i
  refine (inc i).trans (add_le_add ?_ le_rfl)
  have hn := sound_nonneg (p.front i)
  calc
    D * (p.front i).sound^3 = D * (p.front i).sound^2 * (p.front i).sound := by ring
    _ ≤ D * (M * H)^2 * (p.front i).sound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (cap i) 2) hD) hn
    _ = D * M^2 * H^2 * (p.front i).sound := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (sq_nonneg _)) hn

/-- The oriented pressure integral with the entropy of the left state. -/
def frozenJump (F : RiemannSolver) (base : State) (f : Front) : ℝ :=
  ∫ q in pressure f.left..pressure f.right, (F.speed (velocity base, q, entropy f.left))⁻¹

/-- The clipping disappears on the chart. The second conclusion also pays
for the full potential increment of a nonphysical jump. -/
theorem potentialJump_on_chart (hb : 0 ≤ radius) (hK : 0 ≤ K)
    (lip : ∀ x ∈ closedBall base radius, ∀ y ∈ closedBall base radius,
      |(F.speed x)⁻¹ - (F.speed y)⁻¹| ≤ K * dist x y)
    (hA : 0 ≤ A) (bound : ∀ x ∈ closedBall base radius, |(F.speed x)⁻¹| ≤ A)
    (f : Front) (hl : f.left ∈ closedBall base radius) (hr : f.right ∈ closedBall base radius) :
    potentialJump (localPotential F base radius) f = frozenJump F base f ∧
      |frozenJump F base f| ≤ A * dist f.left f.right := by
  let S := entropy f.left
  let state (q : ℝ) : State := (velocity base, q, S)
  let g (q : ℝ) := (F.speed (state q))⁻¹
  let I := closedBall (pressure base) radius
  have hp (x : State) (hx : x ∈ closedBall base radius) :
      pressure x ∈ I ∧ dist (entropy x) (entropy base) ≤ radius := by
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hx
    exact hx.2
  have hL := (hp _ hl).1
  have hR := (hp _ hr).1
  have hs := (hp _ hl).2
  have inside (q : ℝ) (hq : q ∈ I) : state q ∈ closedBall base radius := by
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le ((dist_self _).le.trans hb) (max_le hq hs)
  have hg : LipschitzOnWith ⟨K,hK⟩ g I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq (g x) (g y)]
    refine (lip _ (inside x hx) _ (inside y hy)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    change max (dist (velocity base) (velocity base)) (max (dist x y) (dist S S)) ≤ dist x y
    simp [dist_nonneg]
  have segment {a b : ℝ} (ha : a ∈ I) (hb' : b ∈ I) : uIcc a b ⊆ I := by
    unfold I at *
    rw [Real.closedBall_eq_Icc] at ha hb' ⊢
    exact uIcc_subset_Icc ha hb'
  have hi {a b : ℝ} (ha : a ∈ I) (hb' : b ∈ I) : IntervalIntegrable g volume a b :=
    (hg.continuousOn.mono (segment ha hb')).intervalIntegrable
  have unclipped {q : ℝ} (hq : q ∈ I) :
      localPotential F base radius q S = ∫ x in pressure base..q, g x := by
    apply localPotential_eq
    · rw [← Real.dist_eq]
      exact hq
    · rw [← Real.dist_eq]
      exact hs
  constructor
  · rw [potentialJump, unclipped hR, unclipped hL, sub_eq_iff_eq_add, add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi (mem_closedBall_self hb) hL) (hi hL hR)).symm
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_pressure_le f) hA)
    change |∫ q in pressure f.left..pressure f.right, g q| ≤ _
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro q hq
    rw [Real.norm_eq_abs]
    exact bound _ (inside q (segment hL hR (uIoc_subset_uIcc hq)))


/-- Physical input at one front. The w family is tagged true and the z
family false. Contacts and nonphysical fronts require no extra input. -/
def PhysicalIncrement (F : RiemannSolver) (base : State) (D : ℝ) (w : Bool)
    (f : Front) : Prop :=
  match f.kind with
  | .shock σ _ => |(if w then σ else -σ) - frozenJump F base f| ≤ D * |σ|^3
  | .rare σ _ _ => frozenJump F base f = (if w then σ else -σ)
  | _ => True

private theorem physical_bound {f : Front} {w : Bool}
    (hD : 0 ≤ D) (law : JumpLaw f B) (phys : PhysicalIncrement F base D w f)
    (cost : |frozenJump F base f| ≤ A * dist f.left f.right) :
    |(if w then strength f else -strength f) - frozenJump F base f| ≤
      D * f.sound^3 + A * f.extra := by
  cases hk : f.kind with
  | shock σ v =>
    simpa only [PhysicalIncrement, strength, Front.sound, Front.extra, hk, mul_zero, add_zero]
      using phys
  | rare σ lo hi =>
    simp only [PhysicalIncrement, hk] at phys
    simp only [strength, Front.sound, Front.extra, hk, phys, sub_self, abs_zero, mul_zero, add_zero]
    exact mul_nonneg hD (pow_nonneg (abs_nonneg _) _)
  | contact =>
    simp only [JumpLaw, hk] at law
    simp [strength, Front.sound, Front.extra, hk, frozenJump, law.2]
  | nonphysical lo hi =>
    simpa [strength, Front.sound, Front.extra, hk] using cost

/-- An ordinary row with values in the chart. Only physical front identities
remain to be supplied. B and δ are the representation constants, K and A
control the reciprocal speed, and D is the single-shock cubic constant. -/
theorem Represents.exists_pressure (h : p.Represents r t start B δ)
    (per : Function.Periodic (r.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (hb : 0 ≤ radius) (box : ∀ x, r.profile t x ∈ closedBall base radius)
    (hK : 0 ≤ K) (lip : ∀ x ∈ closedBall base radius, ∀ y ∈ closedBall base radius,
      |(F.speed x)⁻¹ - (F.speed y)⁻¹| ≤ K * dist x y)
    (hA : 0 ≤ A) (bound : ∀ x ∈ closedBall base radius, |(F.speed x)⁻¹| ≤ A)
    (hD : 0 ≤ D) (phys : ∀ i, PhysicalIncrement F base D (p.family i) (p.front i))
    (cap : ∀ i, (p.front i).sound ≤ M * H)
    (hB : B ≤ C) (hKC : K ≤ C) (hDC : D * M^2 ≤ C)
    (err : δ ≤ ε) (errA : A * δ ≤ ε) :
    ∃ d : Density, Pressure (d.slice (r.profile t) z) (p.lift z)
      (localPotential F base radius) C H ε := by
  refine ⟨_, h.pressure_of_cubic per hd z hb hK lip cap hD hA hB hKC hDC err errA ?_⟩
  intro i
  have onChart : potentialJump (localPotential F base radius) (p.front i) =
        frozenJump F base (p.front i) ∧
      |frozenJump F base (p.front i)| ≤ A * dist (p.front i).left (p.front i).right := by
    by_cases he : (p.front i).left = (p.front i).right
    · simp [potentialJump, frozenJump, he]
    obtain ⟨hl, hr⟩ := h.front_traces per hd z i he
    apply potentialJump_on_chart hb hK lip hA bound
    · rw [← hl]
      exact isClosed_closedBall.mem_of_mapClusterPt (mapClusterPt_leftLim _ _)
        (Eventually.of_forall box)
    · rw [← hr]
      exact box _
  have sign : p.weight true i - p.weight false i =
      if p.family i then strength (p.front i) else -strength (p.front i) := by
    cases hf : p.family i <;> simp [weight, hf]
  rw [onChart.1, sign]
  exact physical_bound hD (h.law i) (phys i) onChart.2

end RunInput.Row
end PeriodicEuler
end
end
