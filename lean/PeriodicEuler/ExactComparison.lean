-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LiftMass
public import PeriodicEuler.DiffuseIntegral
public import PeriodicEuler.AtomComparison
public import PeriodicEuler.PhysicalTimes

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace PeriodicEuler
open RunInput PhysicalTimes

variable {G : Gas} {base : State} {F : RiemannSolver} {u : Profile}
  {a k B C z H : ℝ} {box : MeasuredBox F base}

/-- Single-wave data on the chosen box. The frozen pressure jump
uses the entropy at the left trace, also for a right-moving shock. -/
structure PressureLaw (G : Gas) {F : RiemannSolver} {base : State}
    (box : MeasuredBox F base) where
  K : ℝ
  D : ℝ
  hK : 0 ≤ K
  hD : 0 ≤ D
  independent : ∀ x ∈ closedBall base box.radius,
    F.speed (velocity base,pressure x,entropy x) = F.speed x
  lip : ∀ x ∈ closedBall base box.radius, ∀ y ∈ closedBall base box.radius,
    |(F.speed x)⁻¹ - (F.speed y)⁻¹| ≤ K * dist x y
  shock : ∀ l ∈ closedBall base box.radius, ∀ r ∈ closedBall base box.radius,
    ∀ s, Single F l r s → |F.β l r - F.α l r -
      (potential F base (pressure r) (entropy l) - potential F base (pressure l) (entropy l))| ≤
        D * (|F.β l r| + |F.α l r|)^3

namespace PressureLaw

def room (e : PressureLaw G box) (C : ℝ) := box.J ≤ C ∧ e.K ≤ C ∧ e.D ≤ C

private theorem periodic_jump (hu : PeriodBV u) (f : State → State → ℝ) (x : ℝ) :
    RiemannSolver.jump u f x = f (Function.leftLim u x) (u x) := by
  let y := periodLift (x : Circle)
  have hcoe : (y : Circle) = (x : Circle) := AddCircle.coe_equivIoc (a := 0)
  obtain ⟨n,hn⟩ : ∃ n : ℤ, n • (1:ℝ) = y - x := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, hcoe,sub_self]
  rw [zsmul_eq_mul,mul_one] at hn
  have per (t : ℝ) : u (t+n) = u t := by simpa only [mul_one] using hu.1.int_mul n t
  have add : Tendsto (fun t : ℝ => t+n) (𝓝[<] x) (𝓝[<] (x+n)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.add continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_lt_add_left (show t < x from ht) _
  have hl : Function.leftLim u x = Function.leftLim u (x+n) :=
    leftLim_eq_of_tendsto (((Acoustic.tendsto_left hu _).comp add).congr'
      (Eventually.of_forall per))
  change f (Function.leftLim u y) (u y) = _
  rw [show y = x+n by linarith,per,hl]

private theorem lift_atom (μ : SignedMeasure Circle) {x : ℝ} (hx : x ∈ Ioc z (z+1)) :
    (μ.map (liftAt z)) {x} = μ {(x : Circle)} := by
  have hm := measurableEmbedding_liftAt z
  rw [VectorMeasure.map_apply _ hm.measurable (measurableSet_singleton x)]
  have pre : liftAt z ⁻¹' {x} = {(x : Circle)} := by
    ext q
    have he : liftAt z (x : Circle) = x := AddCircle.equivIoc_coe_of_mem hx
    exact ⟨fun h => hm.injective ((show liftAt z q = x from h).trans he.symm),
      fun h => by rw [show q = (x : Circle) from h]; exact he⟩
  rw [pre]

theorem cap (e : Exact F u a k B C) (ha : a ≤ H) (x : ℝ) :
    |e.lift z true {x}| + |e.lift z false {x}| ≤ H := by
  have point (μ : SignedMeasure Circle) :
      |(μ.map (liftAt z)) {x}| ≤ μ.totalVariation.real univ := by
    refine (Limits.abs_le_tv _ (measurableSet_singleton x)).trans ?_
    rw [Limits.tv,mass_liftAt μ z (measurableSet_singleton x)]
    exact measureReal_mono (subset_univ _)
  exact (add_le_add (point e.profile.acoustic.μw)
    (point e.profile.acoustic.μz)).trans (e.sound.symm.le.trans ha)

variable (law : PressureLaw G box) (size : law.room C)
  (e : Exact F u a k B C) (inside : ∀ x, u x ∈ closedBall base box.radius)
  (simple : Simple G F u)

include size in
theorem lip_of_le : ∀ x ∈ closedBall base box.radius, ∀ y ∈ closedBall base box.radius,
    |(F.speed x)⁻¹ - (F.speed y)⁻¹| ≤ C * dist x y :=
  fun _ hx _ hy => (law.lip _ hx _ hy).trans (mul_le_mul_of_nonneg_right size.2.1 dist_nonneg)

include size inside simple in
theorem exact_pressure (ha : a ≤ H) (z : ℝ) :
    let d := BVPrimitive.density F base box.radius e.profile.bv z
    Pressure (d.slice u z) (e.lift z) (localPotential F base box.radius) C H 0 := by
  let d := BVPrimitive.density F base box.radius e.profile.bv z
  let v := d.slice u z
  have hc := law.hK.trans size.2.1
  have lip := law.lip_of_le size
  have primitive := BVPrimitive.pressure_primitive box.positive.le hc lip e.profile.bv inside z
  refine ⟨primitive, fun _ _ hxy _ => BVPrimitive.oscillation _ _ _ _ _ hxy.le,
    BVPrimitive.mass box e inside size.1 z,?_⟩
  have off (A : Set ℝ) (hA : MeasurableSet A) (hJ : A ⊆ (BVPrimitive.jumpSites u z)ᶜ) :
      v.integral v.S A = e.lift z true A - e.lift z false A :=
    BVPrimitive.integral_off_jumps e.profile inside law.independent
      (BVPrimitive.dp_map _ z) hA hJ
  refine AtomComparison.diff hc primitive.actual (BVPrimitive.countable_jumpSites e.profile.bv z)
    off (AtomComparison.singleton_of_cubic hc ?_ (cap e ha))
  intro x
  by_cases hx : x ∈ BVPrimitive.jumpSites u z
  · obtain ⟨s,_,wave⟩ := simple x
    have hl := SolverEstimates.traces isClosed_closedBall e.profile.bv inside x
    have hw := law.shock _ hl _ (inside x) s wave
    have point : v.integral v.S {x} =
        potential F base (pressure (u x)) (entropy (Function.leftLim u x)) -
          potential F base (pressure (Function.leftLim u x)) (entropy (Function.leftLim u x)) :=
      BVPrimitive.integral_singleton box.positive.le hc lip e.profile.bv inside hx.1
    have ew : e.lift z true {x} = F.β (Function.leftLim u x) (u x) :=
      (lift_atom _ hx.1).trans ((e.profile.μw_singleton x).trans (periodic_jump e.profile.bv _ x))
    have ez : e.lift z false {x} = F.α (Function.leftLim u x) (u x) :=
      (lift_atom _ hx.1).trans ((e.profile.μz_singleton x).trans (periodic_jump e.profile.bv _ x))
    change |e.lift z true {x} - e.lift z false {x} - v.integral v.S {x}| ≤ _
    rw [ew,ez,point]
    exact hw.trans (mul_le_mul_of_nonneg_right size.2.2 (by positivity))
  · have he := off {x} (measurableSet_singleton x) (singleton_subset_iff.mpr hx)
    change |e.lift z true {x} - e.lift z false {x} - v.integral v.S {x}| ≤ _
    rw [he,sub_self,abs_zero]
    positivity

end PressureLaw
end PeriodicEuler
end
end
