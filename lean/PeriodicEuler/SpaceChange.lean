-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LongTrajectory

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace PeriodicEuler

/-! Spatial coordinates at a fixed time (after Theorem 1.1).
The source period and the image period need not be one. The origin of the image
coordinate is free, and no relation between the origins at different times is imposed. -/

/-- The coordinate has increments given by integrating `v`. From mass to space
this is specific volume. In the other direction it is mass density. -/
structure SpaceChange (v : ℝ → ℝ) (P Q lo hi : ℝ) where
  coord : ℝ ≃o ℝ
  period_pos : 0 < P
  lower_pos : 0 < lo
  bounds : ∀ y, v y ∈ Icc lo hi
  periodic : Function.Periodic v P
  integrable : IntervalIntegrable v volume 0 P
  period_eq : Q = ∫ y in (0 : ℝ)..P, v y
  increment : ∀ a b, coord b - coord a = ∫ y in a..b, v y

namespace SpaceChange

/-- Right-continuous periodic slice, with the seam included in the variation.
At period one this is definitionally `PeriodBV`. -/
def SliceBV {X : Type*} [MetricSpace X] (P : ℝ) (f : ℝ → X) : Prop :=
  Function.Periodic f P ∧ (∀ x, ContinuousWithinAt f (Ici x) x) ∧
    BoundedVariationOn f (Icc 0 P)

/-- The data hypothesis in either coordinate, before a change of units.
At period one this is definitionally `Small`. -/
def SmallSlice (P : ℝ) (base : State) (u : Profile) (δ : ℝ) : Prop :=
  SliceBV P u ∧ (∀ x, dist (u x) base ≤ δ) ∧
    0 ≤ δ ∧ eVariationOn u (Icc 0 P) ≤ ENNReal.ofReal δ

variable {v : ℝ → ℝ} {P Q lo hi : ℝ}

theorem integral_bounds (hb : ∀ y, v y ∈ Icc lo hi) {a b : ℝ} (hab : a ≤ b)
    (hi' : IntervalIntegrable v volume a b) :
    lo * (b - a) ≤ (∫ y in a..b, v y) ∧ (∫ y in a..b, v y) ≤ hi * (b - a) := by
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] using
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hi' (fun y _ => (hb y).1)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] using
      intervalIntegral.integral_mono_on hab hi' intervalIntegrable_const (fun y _ => (hb y).2)

/-- Explicit construction with `coord 0 = origin`. The lower bound gives
strict increase and a positive integral on each period, hence surjectivity. -/
def ofIntegral (origin : ℝ) (hp : 0 < P) (hl : 0 < lo) (hb : ∀ y, v y ∈ Icc lo hi)
    (per : Function.Periodic v P) (h : IntervalIntegrable v volume 0 P) :
    SpaceChange v P (∫ y in (0 : ℝ)..P, v y) lo hi := by
  have hI := per.intervalIntegrable₀ hp.ne' h
  let F := fun a => ∫ y in (0 : ℝ)..a, v y
  have diff (a b : ℝ) : F b - F a = ∫ y in a..b, v y :=
    intervalIntegral.integral_interval_sub_left (hI 0 b) (hI 0 a)
  have mono : StrictMono F := by
    intro a b hab
    rw [← sub_pos, diff]
    exact (mul_pos hl (sub_pos.mpr hab)).trans_le (integral_bounds hb hab.le (hI a b)).1
  have pos : 0 < ∫ y in (0 : ℝ)..P, v y := by
    simpa only [F, intervalIntegral.integral_same] using mono hp
  have onto : Function.Surjective F :=
    (intervalIntegral.continuous_primitive hI 0).surjective
      (per.tendsto_atTop_intervalIntegral_of_pos pos hp)
      (per.tendsto_atBot_intervalIntegral_of_pos pos hp)
  refine ⟨(StrictMono.orderIsoOfSurjective F mono onto).trans (OrderIso.addRight origin),
    hp, hl, hb, per, h, rfl, ?_⟩
  intro a b
  change F b + origin - (F a + origin) = _
  rw [add_sub_add_right_eq_sub, diff]

/-- A single BV period suffices even when values at the jumps of `v` are arbitrary. -/
def ofBV (origin : ℝ) (hp : 0 < P) (hl : 0 < lo) (hb : ∀ y, v y ∈ Icc lo hi)
    (per : Function.Periodic v P) (h : BoundedVariationOn v (Icc 0 P)) :
    SpaceChange v P (∫ y in (0 : ℝ)..P, v y) lo hi :=
  ofIntegral origin hp hl hb per (h.intervalIntegrable (by rw [uIcc_of_le hp.le]))

@[simp] theorem ofIntegral_zero (origin : ℝ) (hp : 0 < P) (hl : 0 < lo)
    (hb : ∀ y, v y ∈ Icc lo hi) (per : Function.Periodic v P)
    (h : IntervalIntegrable v volume 0 P) :
    (ofIntegral origin hp hl hb per h).coord 0 = origin := by
  change (∫ y in (0 : ℝ)..0, v y) + origin = origin
  simp

@[simp] theorem ofBV_zero (origin : ℝ) (hp : 0 < P) (hl : 0 < lo)
    (hb : ∀ y, v y ∈ Icc lo hi) (per : Function.Periodic v P)
    (h : BoundedVariationOn v (Icc 0 P)) :
    (ofBV origin hp hl hb per h).coord 0 = origin :=
  ofIntegral_zero origin hp hl hb per _

variable (c : SpaceChange v P Q lo hi)

section Estimates
include c

theorem formula (a : ℝ) : c.coord a = c.coord 0 + ∫ y in (0 : ℝ)..a, v y := by
  rw [← c.increment, add_sub_cancel]

theorem translate (d : SpaceChange v P Q lo hi) (a : ℝ) :
    d.coord a = c.coord a + (d.coord 0 - c.coord 0) := by
  rw [c.formula a, d.formula a]
  abel

theorem intervalIntegrable (a b : ℝ) : IntervalIntegrable v volume a b :=
  c.periodic.intervalIntegrable₀ c.period_pos.ne' c.integrable a b

theorem shift (a : ℝ) : c.coord (a + P) = c.coord a + Q := by
  rw [add_comm (c.coord a), ← sub_eq_iff_eq_add, c.increment,
    c.periodic.intervalIntegral_add_eq a 0, zero_add, c.period_eq]

theorem inverse_shift (x : ℝ) : c.coord.symm (x + Q) = c.coord.symm x + P := by
  apply c.coord.injective
  rw [c.shift, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

theorem increment_bounds {a b : ℝ} (hab : a ≤ b) :
    lo * (b - a) ≤ c.coord b - c.coord a ∧ c.coord b - c.coord a ≤ hi * (b - a) := by
  rw [c.increment]
  exact integral_bounds c.bounds hab (c.intervalIntegrable a b)

theorem period_bounds : lo * P ≤ Q ∧ Q ≤ hi * P := by
  rw [c.period_eq]
  simpa only [sub_zero] using integral_bounds c.bounds c.period_pos.le c.integrable

theorem image_period_pos : 0 < Q :=
  (mul_pos c.lower_pos c.period_pos).trans_le c.period_bounds.1

theorem dist_bounds (a b : ℝ) :
    lo * dist a b ≤ dist (c.coord a) (c.coord b) ∧
      dist (c.coord a) (c.coord b) ≤ hi * dist a b := by
  wlog h : b ≤ a generalizing a b
  · rw [dist_comm a, dist_comm (c.coord a)]
    exact this b a (le_of_not_ge h)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (c.coord.monotone h))]
  exact c.increment_bounds h

theorem upper_pos : 0 < hi :=
  c.lower_pos.trans_le ((c.bounds 0).1.trans (c.bounds 0).2)

/-- Both directions are strictly increasing, with uniform Lipschitz constants. -/
theorem biLipschitz :
    StrictMono c.coord ∧ StrictMono c.coord.symm ∧
      LipschitzWith (Real.toNNReal hi) c.coord ∧
      LipschitzWith (Real.toNNReal lo⁻¹) c.coord.symm := by
  refine ⟨c.coord.strictMono, c.coord.symm.strictMono,
    LipschitzWith.of_dist_le_mul ?_, LipschitzWith.of_dist_le_mul ?_⟩
  · intro a b
    rw [Real.coe_toNNReal _ c.upper_pos.le]
    exact (c.dist_bounds a b).2
  · intro a b
    rw [Real.coe_toNNReal _ (inv_pos.mpr c.lower_pos).le, le_inv_mul_iff₀ c.lower_pos]
    simpa only [OrderIso.apply_symm_apply] using (c.dist_bounds (c.coord.symm a) (c.coord.symm b)).1

end Estimates

section Transport

variable {X : Type*} [MetricSpace X] {f : ℝ → X}

/-- Variation over a full period does not depend on the cut, even at a jump. -/
theorem variation_period (hp : 0 < P) (hf : Function.Periodic f P) (a : ℝ) :
    eVariationOn f (Icc a (a + P)) = eVariationOn f (Icc 0 P) := by
  have shift_var (l r s : ℝ) (hs : Function.Periodic f s) :
      eVariationOn f (Icc (l + s) (r + s)) = eVariationOn f (Icc l r) := by
    have he := eVariationOn.comp_eq_of_monotoneOn f (OrderIso.addRight s)
      ((OrderIso.addRight s).monotone.monotoneOn (Icc l r))
    rw [OrderIso.image_Icc, show f ∘ OrderIso.addRight s = f from funext hs] at he
    exact he.symm
  have split {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r) :
      eVariationOn f (Icc l m) + eVariationOn f (Icc m r) = eVariationOn f (Icc l r) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hl hr (mem_univ m)
  let k := ⌊a / P⌋
  have hl : (k : ℝ) * P ≤ a := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hr : a ≤ (k : ℝ) * P + P := by
    simpa only [add_mul, one_mul] using ((div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a / P))).le
  rw [← split hr (add_le_add_left hl P), shift_var _ _ _ hf, add_comm, split hl hr]
  simpa only [zero_add, add_comm P] using shift_var 0 P _ (hf.int_mul k)

private theorem comp_variation (e : ℝ ≃o ℝ) (hq : 0 < Q)
    (shift : ∀ a, e (a + P) = e a + Q) (hf : Function.Periodic f Q) :
    eVariationOn (f ∘ e) (Icc 0 P) = eVariationOn f (Icc 0 Q) := by
  rw [eVariationOn.comp_eq_of_monotoneOn f e (e.monotone.monotoneOn _), e.image_Icc,
    show e P = e 0 + Q by simpa only [zero_add] using shift 0, variation_period hq hf]

private theorem comp_slice (e : ℝ ≃o ℝ) (hq : 0 < Q)
    (shift : ∀ a, e (a + P) = e a + Q) (hf : SliceBV Q f) :
    SliceBV P (f ∘ e) := by
  refine ⟨fun x => ?_, fun x => (hf.2.1 (e x)).comp e.continuous.continuousWithinAt
    (fun _ h => e.monotone h), ?_⟩
  · simp only [Function.comp_apply, shift, hf.1 _]
  · unfold BoundedVariationOn
    rw [comp_variation e hq shift hf.1]
    exact hf.2.2

/-- A mass slice in physical coordinates. -/
theorem toSpace (hf : SliceBV P f) : SliceBV Q (f ∘ c.coord.symm) :=
  comp_slice c.coord.symm c.period_pos c.inverse_shift hf

/-- A physical slice in mass coordinates. -/
theorem toMass (hf : SliceBV Q f) : SliceBV P (f ∘ c.coord) :=
  comp_slice c.coord c.image_period_pos c.shift hf

theorem variation_toSpace (hf : Function.Periodic f P) :
    eVariationOn (f ∘ c.coord.symm) (Icc 0 Q) = eVariationOn f (Icc 0 P) :=
  comp_variation c.coord.symm c.period_pos c.inverse_shift hf

theorem variation_toMass (hf : Function.Periodic f Q) :
    eVariationOn (f ∘ c.coord) (Icc 0 P) = eVariationOn f (Icc 0 Q) :=
  comp_variation c.coord c.image_period_pos c.shift hf

theorem sup_toSpace (f : ℝ → X) (z : X) :
    (⨆ x, dist ((f ∘ c.coord.symm) x) z) = ⨆ y, dist (f y) z :=
  c.coord.symm.surjective.iSup_comp (fun y => dist (f y) z)

theorem sup_toMass (f : ℝ → X) (z : X) :
    (⨆ y, dist ((f ∘ c.coord) y) z) = ⨆ x, dist (f x) z :=
  c.coord.surjective.iSup_comp (fun x => dist (f x) z)

end Transport

section Data

variable {base : State} {u : Profile} {δ : ℝ}

private theorem comp_small (e : ℝ ≃o ℝ) (hq : 0 < Q)
    (shift : ∀ a, e (a + P) = e a + Q) (hu : SmallSlice Q base u δ) :
    SmallSlice P base (u ∘ e) δ :=
  ⟨comp_slice e hq shift hu.1, fun y => hu.2.1 (e y), hu.2.2.1,
    (comp_variation e hq shift hu.1.1).trans_le hu.2.2.2⟩

theorem small_toSpace (hu : SmallSlice P base u δ) :
    SmallSlice Q base (u ∘ c.coord.symm) δ :=
  comp_small c.coord.symm c.period_pos c.inverse_shift hu

theorem small_toMass (hu : SmallSlice Q base u δ) :
    SmallSlice P base (u ∘ c.coord) δ :=
  comp_small c.coord c.image_period_pos c.shift hu

/-- Physical data pulled back to mass and measured in units of one period
satisfy the original `Small` hypothesis with the same bound. -/
theorem small_unit (hu : SmallSlice Q base u δ) :
    Small base (fun y => u (c.coord (P * y))) δ := by
  let e := OrderIso.mulLeft₀ P c.period_pos
  have hs (a : ℝ) : e (a + 1) = e a + P := by
    change P * (a + 1) = P * a + P
    ring
  exact comp_small e c.period_pos hs (c.small_toMass hu)

end Data


theorem reciprocal_bv {f : ℝ → ℝ} (hf : BoundedVariationOn f (Icc 0 P)) (hl : 0 < lo)
    (hb : ∀ y, f y ∈ Icc lo hi) : BoundedVariationOn (fun y => (f y)⁻¹) (Icc 0 P) := by
  have smooth : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (Icc lo hi) :=
    contDiffOn_id.inv (fun _ hx => (hl.trans_le hx.1).ne')
  obtain ⟨L, lip⟩ := smooth.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact lip.comp_boundedVariationOn (fun y _ => hb y) hf

/-- The reciprocal of a positive bounded BV slice is BV. -/
theorem reciprocal {f : ℝ → ℝ} (hf : SliceBV P f) (hl : 0 < lo)
    (hb : ∀ y, f y ∈ Icc lo hi) : SliceBV P (fun y => (f y)⁻¹) :=
  ⟨hf.1.comp (fun x => x⁻¹), fun y => (hf.2.1 y).inv₀ (hl.trans_le (hb y).1).ne',
    reciprocal_bv hf.2.2 hl hb⟩

/-- With specific volume given in physical space, construct the coordinate
from space to mass directly. No continuity at the jumps is needed. -/
def ofSpaceBV (origin : ℝ) (hq : 0 < Q) (hl : 0 < lo) (hb : ∀ x, v x ∈ Icc lo hi)
    (per : Function.Periodic v Q) (bv : BoundedVariationOn v (Icc 0 Q)) :
    SpaceChange (fun x => (v x)⁻¹) Q (∫ x in (0 : ℝ)..Q, (v x)⁻¹) hi⁻¹ lo⁻¹ := by
  have hu := hl.trans_le ((hb 0).1.trans (hb 0).2)
  have pos (x : ℝ) := hl.trans_le (hb x).1
  have br (x : ℝ) : (v x)⁻¹ ∈ Icc hi⁻¹ lo⁻¹ :=
    ⟨(inv_le_inv₀ hu (pos x)).mpr (hb x).2, (inv_le_inv₀ (pos x) hl).mpr (hb x).1⟩
  exact ofBV origin hq (inv_pos.mpr hu) br (per.comp (fun x => x⁻¹)) (reciprocal_bv bv hl hb)

@[simp] theorem ofSpaceBV_zero (origin : ℝ) (hq : 0 < Q) (hl : 0 < lo)
    (hb : ∀ x, v x ∈ Icc lo hi) (per : Function.Periodic v Q)
    (bv : BoundedVariationOn v (Icc 0 Q)) :
    (ofSpaceBV origin hq hl hb per bv).coord 0 = origin := by
  unfold ofSpaceBV
  exact ofBV_zero ..

private theorem primitive_right {f : ℝ → ℝ}
    (hI : ∀ a b, IntervalIntegrable f volume a b)
    (hr : ∀ y, ContinuousWithinAt f (Ici y) y) (y : ℝ) :
    HasDerivWithinAt (fun b => ∫ z in (0 : ℝ)..b, f z) (f y) (Ici y) y := by
  have hm : StronglyMeasurableAtFilter f (𝓝[>] y) :=
    ⟨Ioc y (y+1), Ioc_mem_nhdsGT (lt_add_one y), (hI y (y+1)).1.aestronglyMeasurable⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (hI 0 y)
    hm ((hr y).mono Ioi_subset_Ici_self)

/-- The right derivative recovers the specified value even at a jump. -/
theorem deriv_right (hr : ∀ y, ContinuousWithinAt v (Ici y) y) (y : ℝ) :
    HasDerivWithinAt c.coord (v y) (Ici y) y := by
  rw [show ⇑c.coord = _ from funext c.formula]
  exact (primitive_right c.intervalIntegrable hr y).const_add _

theorem integrable_slice {f : ℝ → ℝ} (hp : 0 < P) (hf : SliceBV P f) :
    ∀ a b, IntervalIntegrable f volume a b :=
  hf.1.intervalIntegrable₀ hp.ne' (hf.2.2.intervalIntegrable (by rw [uIcc_of_le hp.le]))

include c in
theorem pos (y : ℝ) : 0 < v y := c.lower_pos.trans_le (c.bounds y).1

/-- Change of variables for any periodic right-continuous BV observable on a slice.
The one-sided chain rule avoids differentiability assumptions at shocks. -/
theorem integral_comp (hr : ∀ y, ContinuousWithinAt v (Ici y) y)
    {g : ℝ → ℝ} (hg : SliceBV Q g) (a b : ℝ) :
    (∫ y in a..b, g (c.coord y) * v y) = ∫ x in c.coord a..c.coord b, g x := by
  have gi := integrable_slice c.image_period_pos hg
  have vi := c.intervalIntegrable a b
  have fi := integrable_slice c.period_pos (c.toMass hg) a b
  have bound (y : ℝ) : ‖v y‖ ≤ hi := by
    rw [Real.norm_eq_abs, abs_of_pos (c.pos y)]
    exact (c.bounds y).2
  have hint : IntervalIntegrable (fun y => g (c.coord y) * v y) volume a b :=
    ⟨fi.1.integrable.mul_bdd vi.1.aestronglyMeasurable (Eventually.of_forall bound),
      fi.2.integrable.mul_bdd vi.2.aestronglyMeasurable (Eventually.of_forall bound)⟩
  let F := fun x => ∫ z in (0 : ℝ)..x, g z
  have hc : Continuous (F ∘ c.coord) :=
    (intervalIntegral.continuous_primitive gi 0).comp c.coord.continuous
  rw [← intervalIntegral.integral_interval_sub_left (gi 0 (c.coord b)) (gi 0 (c.coord a))]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right hc.continuousOn _ hint
  intro y _
  exact ((primitive_right gi hg.2.1 (c.coord y)).comp y (c.deriv_right hr y)
    (fun _ h => c.coord.monotone h)).mono Ioi_subset_Ici_self

/-- Density in the new coordinate. -/
def density (x : ℝ) : ℝ := (v (c.coord.symm x))⁻¹

theorem density_slice (hv : SliceBV P v) : SliceBV Q c.density :=
  reciprocal (c.toSpace hv) c.lower_pos (fun x => c.bounds (c.coord.symm x))

theorem density_bounds (x : ℝ) : c.density x ∈ Icc hi⁻¹ lo⁻¹ :=
  ⟨(inv_le_inv₀ c.upper_pos (c.pos _)).mpr (c.bounds _).2,
    (inv_le_inv₀ (c.pos _) c.lower_pos).mpr (c.bounds _).1⟩

/-- The mass between any two physical endpoints is the integral of density. -/
theorem inverse_increment (hv : SliceBV P v) (a b : ℝ) :
    c.coord.symm b - c.coord.symm a = ∫ x in a..b, c.density x := by
  have h := c.integral_comp hv.2.1 (c.density_slice hv) (c.coord.symm a) (c.coord.symm b)
  have cancel (y : ℝ) : c.density (c.coord y) * v y = 1 := by
    rw [density, OrderIso.symm_apply_apply, inv_mul_cancel₀ (c.pos y).ne']
  simpa only [cancel, OrderIso.apply_symm_apply, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] using h

/-- Reverse the coordinate change, exchanging the two periods and integrating
density. The reciprocal bounds are uniform in the choice of origin. -/
def symm (hv : SliceBV P v) : SpaceChange c.density Q P hi⁻¹ lo⁻¹ where
  coord := c.coord.symm
  period_pos := c.image_period_pos
  lower_pos := inv_pos.mpr c.upper_pos
  bounds := c.density_bounds
  periodic := (c.density_slice hv).1
  integrable := integrable_slice c.image_period_pos (c.density_slice hv) 0 Q
  period_eq := by
    rw [← c.inverse_increment hv, show c.coord.symm Q = c.coord.symm 0 + P by
      simpa only [zero_add] using c.inverse_shift 0, add_sub_cancel_left]
  increment := c.inverse_increment hv

/-- Starting in mass, integrate volume to get the physical coordinate.
Its inverse is defined everywhere on the line. -/
theorem fromMass (origin : ℝ) (hp : 0 < P) (hl : 0 < lo)
    (hb : ∀ y, v y ∈ Icc lo hi) (per : Function.Periodic v P)
    (bv : BoundedVariationOn v (Icc 0 P)) :
    let Q := ∫ y in (0 : ℝ)..P, v y
    0 < Q ∧ ∃ c : SpaceChange v P Q lo hi,
      (∀ a, c.coord a = origin + ∫ y in (0 : ℝ)..a, v y) ∧
      (∀ a, c.coord (a + P) = c.coord a + Q) ∧
      (∀ x, c.coord.symm (x + Q) = c.coord.symm x + P) ∧
      StrictMono c.coord ∧ StrictMono c.coord.symm ∧
      LipschitzWith (Real.toNNReal hi) c.coord ∧
      LipschitzWith (Real.toNNReal lo⁻¹) c.coord.symm := by
  let d := ofBV origin hp hl hb per bv
  refine ⟨d.image_period_pos, d, fun a => ?_, d.shift, d.inverse_shift, d.biLipschitz⟩
  rw [d.formula, show d.coord 0 = origin from ofBV_zero ..]

/-- Starting with specific volume in physical space, integrate its reciprocal.
The new period is the mass in one physical period, and the forward map
integrates the transported specific volume. -/
theorem fromSpace (origin : ℝ) (hq : 0 < Q) (hl : 0 < lo)
    (hb : ∀ x, v x ∈ Icc lo hi) (hv : SliceBV Q v) :
    let P := ∫ x in (0 : ℝ)..Q, (v x)⁻¹
    0 < P ∧ ∃ (w : ℝ → ℝ) (c : SpaceChange w P Q lo hi),
      w = v ∘ c.coord ∧ SliceBV P w ∧
      (∀ x, c.coord.symm x = origin + ∫ z in (0 : ℝ)..x, (v z)⁻¹) ∧
      (∀ a, c.coord a = ∫ y in origin..a, w y) := by
  let ρ := fun x => (v x)⁻¹
  have hr : SliceBV Q ρ := reciprocal hv hl hb
  let d := ofSpaceBV origin hq hl hb hv.1 hv.2.2
  let w := v ∘ d.coord.symm
  have hw : SliceBV (∫ x in (0 : ℝ)..Q, ρ x) w := d.toSpace hv
  have eq : d.density = w := funext fun x => inv_inv (v (d.coord.symm x))
  let e : SpaceChange w (∫ x in (0 : ℝ)..Q, ρ x) Q lo hi :=
    { coord := d.coord.symm
      period_pos := d.image_period_pos
      lower_pos := hl
      bounds := fun y => hb (d.coord.symm y)
      periodic := hw.1
      integrable := integrable_slice d.image_period_pos hw _ _
      period_eq := by rw [← eq]; exact (d.symm hr).period_eq
      increment := by rw [← eq]; exact d.inverse_increment hr }
  have h0 : d.coord 0 = origin := ofSpaceBV_zero ..
  refine ⟨d.image_period_pos, w, e, rfl, hw, fun x => ?_, fun a => ?_⟩
  · rw [← h0]
    exact d.formula x
  · have hz : e.coord origin = 0 := by
      change d.coord.symm origin = 0
      rw [← h0, OrderIso.symm_apply_apply]
    rw [← e.increment, hz, sub_zero]

end SpaceChange

section Solution

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile} {U : Flow}
  {r C E δ lo hi : ℝ}

/-- Physical length of one unit mass period. -/
def physicalPeriod (G : Gas) (u : Profile) : ℝ :=
  ∫ y in (0 : ℝ)..1, G.volumeAt (u y)

/-- The mass conservation law tested with one fixes the physical period. -/
theorem EntropySolution.physicalPeriod_eq (h : EntropySolution G u U) (t : ℝ) (ht : 0 ≤ t) :
    physicalPeriod G (U t) = physicalPeriod G u := by
  have eq : physicalPeriod G (U t) = physicalPeriod G (U 0) :=
    Budget.scalar_mean (h.2 t ht).2.2.2.1
  rw [h.1] at eq
  exact eq

/-- Compactness of the solver's whole closed ball gives constants independent
of the trajectory, its size, and the time. -/
theorem GasSolver.volume_bounds (m : GasSolver G base) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ z ∈ closedBall base m.radius, G.volumeAt z ∈ Icc lo hi := by
  have hc : ContinuousOn G.volumeAt (closedBall base m.radius) := by
    intro z hz
    exact ((m.estimates.regular z hz).chart.comp_of_eq
      (continuousAt_snd (p := z)) rfl).continuousWithinAt
  have hn : (closedBall base m.radius).Nonempty := ⟨base, mem_closedBall_self m.positive.le⟩
  obtain ⟨a,ha,low⟩ := (isCompact_closedBall _ _).exists_isMinOn hn hc
  obtain ⟨b,_,high⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn hc
  exact ⟨G.volumeAt a, G.volumeAt b, (m.estimates.regular a ha).positive,
    fun _ hz => ⟨low hz, high hz⟩⟩

theorem GasSolver.volume_slice (m : GasSolver G base) {P : ℝ} (hu : SpaceChange.SliceBV P u)
    (inside : ∀ y, u y ∈ closedBall base m.radius) : SpaceChange.SliceBV P (G.volumeAt ∘ u) := by
  have hd : ContDiffOn ℝ 1 G.volumeAt (closedBall base m.radius) := by
    intro z hz
    have smooth : ContDiffAt ℝ 1 G.volumeAt z :=
      ((m.estimates.regular z hz).vol_smooth.comp z contDiffAt_snd).of_le (by simp)
    exact smooth.contDiffWithinAt
  obtain ⟨L, lip⟩ := hd.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ⟨hu.1.comp _, fun y => (hd.continuousOn _ (inside y)).comp (hu.2.1 y)
    (fun z _ => inside z), lip.comp_boundedVariationOn (fun z _ => inside z) hu.2.2⟩

/-- Physical initial data on the solver ball give unit-mass data with precisely
the same size bound. Restoring the mass unit recovers the given length `Q`. -/
theorem GasSolver.spaceData (m : GasSolver G base) {Q : ℝ} (hq : 0 < Q)
    (hu : SpaceChange.SmallSlice Q base u δ) (hd : δ ≤ m.radius) :
    let P := ∫ x in (0 : ℝ)..Q, (G.volumeAt (u x))⁻¹
    0 < P ∧ ∃ (lo hi : ℝ) (w : ℝ → ℝ) (c : SpaceChange w P Q lo hi),
      (∀ x, c.coord.symm x = ∫ z in (0 : ℝ)..x, (G.volumeAt (u z))⁻¹) ∧
      w = G.volumeAt ∘ u ∘ c.coord ∧ SpaceChange.SmallSlice P base (u ∘ c.coord) δ ∧
      Small base (fun y => u (c.coord (P * y))) δ ∧
      P * physicalPeriod G (fun y => u (c.coord (P * y))) = Q := by
  let P := ∫ x in (0 : ℝ)..Q, (G.volumeAt (u x))⁻¹
  have inside (x : ℝ) : u x ∈ closedBall base m.radius :=
    mem_closedBall.mpr ((hu.2.1 x).trans hd)
  obtain ⟨lo,hi,hl,hb⟩ := m.volume_bounds
  have hv := m.volume_slice hu.1 inside
  obtain ⟨hp,w,c,hw,_,inv,_⟩ :=
    SpaceChange.fromSpace 0 hq hl (fun x => hb _ (inside x)) hv
  refine ⟨hp, lo, hi, w, c, fun x => ?_, hw, c.small_toMass hu, c.small_unit hu, ?_⟩
  · simpa only [zero_add, Function.comp_apply] using inv x
  · have eq := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) w P
    rw [smul_eq_mul, mul_zero, mul_one, ← c.period_eq, hw] at eq
    exact eq

/-- Given uniform volume bounds on the confinement ball, the coordinate
at every time has the initial physical period. Only the origin is free. -/
theorem AsymptoticsOn.spaceChange_of_bounds (h : AsymptoticsOn m u U r C E δ)
    (hl : 0 < lo) (hb : ∀ z ∈ closedBall base r, G.volumeAt z ∈ Icc lo hi)
    (t : ℝ) (ht : 0 ≤ t) (origin : ℝ) :
    ∃ c : SpaceChange (field U G.volumeAt t) 1 (physicalPeriod G u) lo hi,
      c.coord 0 = origin ∧ SpaceChange.SliceBV (physicalPeriod G u) (U t ∘ c.coord.symm) ∧
      (∀ x, dist ((U t ∘ c.coord.symm) x) base ≤ r) ∧
      eVariationOn (U t ∘ c.coord.symm) (Icc 0 (physicalPeriod G u)) ≤ ENNReal.ofReal (C*δ) := by
  have reg := h.global.1.2 t ht
  have per : Function.Periodic (field U G.volumeAt t) 1 := reg.1.1.comp _
  have bound (y : ℝ) : field U G.volumeAt t y ∈ Icc lo hi := hb _ (h.confined t ht y)
  have hi' : IntervalIntegrable (field U G.volumeAt t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((reg.2.2.1 G.volumeAt (by simp)).2 t (right_mem_Icc.mpr ht))
  rw [← h.global.1.physicalPeriod_eq t ht]
  let c := SpaceChange.ofIntegral origin zero_lt_one hl bound per hi'
  refine ⟨c, SpaceChange.ofIntegral_zero .., c.toSpace reg.1,
    fun x => mem_closedBall.mp (h.confined t ht (c.coord.symm x)), ?_⟩
  exact (c.variation_toSpace reg.1.1).trans_le (h.global.2 t ht).2

/-- For the radius supplied by the global theorem, no additional volume
hypotheses are needed. Every translated spatial slice has the same positive
period, mass one, and the global variation bound. -/
theorem AsymptoticsOn.spaceChange (h : AsymptoticsOn m u U r C E δ) (hr : r ≤ m.radius) :
    ∃ lo hi : ℝ, 0 < lo ∧ physicalPeriod G u ∈ Icc lo hi ∧
      ∀ t ≥ 0, physicalPeriod G (U t) = physicalPeriod G u ∧ PeriodBV (field U G.volumeAt t) ∧
        ∀ origin : ℝ, ∃ c : SpaceChange (field U G.volumeAt t) 1 (physicalPeriod G u) lo hi,
          c.coord 0 = origin ∧ SpaceChange.SliceBV (physicalPeriod G u) (U t ∘ c.coord.symm) ∧
          (∀ x, dist ((U t ∘ c.coord.symm) x) base ≤ r) ∧
          eVariationOn (U t ∘ c.coord.symm) (Icc 0 (physicalPeriod G u)) ≤ ENNReal.ofReal (C*δ) ∧
          (∫ x in (0 : ℝ)..physicalPeriod G u, c.density x) = 1 := by
  obtain ⟨lo,hi,hl,hb⟩ := m.volume_bounds
  have step := h.spaceChange_of_bounds hl (fun z hz => hb z (closedBall_subset_closedBall hr hz))
  obtain ⟨c₀,_⟩ := step 0 le_rfl 0
  refine ⟨lo, hi, hl, ?_, ?_⟩
  · simpa only [mem_Icc, mul_one] using c₀.period_bounds
  intro t ht
  have hv : PeriodBV (field U G.volumeAt t) :=
    m.volume_slice (P := 1) (h.global.1.2 t ht).1 (fun y =>
      closedBall_subset_closedBall hr (h.confined t ht y))
  refine ⟨h.global.1.physicalPeriod_eq t ht, hv, ?_⟩
  intro origin
  obtain ⟨c,hc,hper,hsup,hvar⟩ := step t ht origin
  exact ⟨c, hc, hper, hsup, hvar, (c.symm hv).period_eq.symm⟩

end Solution

end PeriodicEuler
end
end
