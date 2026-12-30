-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LineTransfer

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize FrontConvergence Budget MeasureTheory
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

namespace SmallSemigroup
variable (a : SmallSemigroup G base R) (hr : 0 < R) (chart : ChartBounds G (closedBall base R) C)
    (valid : ∀ x ∈ closedBall base R, InChart G x)
    (smooth : ∀ f ∈ ([G.volumeAt, velocity, pressure, G.energyAt, fun z => pressure z * velocity z,
      entropy] : List (State → ℝ)), ∀ x ∈ closedBall base R, ContDiffAt ℝ 1 f x)

open PrefixLink.CrossingGeometry (Family)
open LaunchSpeeds (characteristic)
open EntropyProduction (RankineHugoniot)

/-- Short-time Riemann consistency on finite step data in the domain,
and the elementary wave properties of the same two-state fan. Only the
isolated cut at the origin is read. -/
structure Riemann (a : SmallSemigroup G base R) where
  fan : State → State → Profile
  diagonal : ∀ u ∈ closedBall base R, ∀ z, fan u u z = u
  consistent : ∀ u ∈ a.dom, ∀ F : Finset ℝ, 0 ∈ F →
    (∀ x y, x ≤ y → (∀ r ∈ F, r ∉ Ioc x y) → u x = u y) →
    (∀ z ∈ F, z ≠ 0 → 1 ≤ |z|) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x : ℝ, x ∈ Ioo (-(1/2)) (1/2) →
      a.S u t x = fan (Function.leftLim u 0) (u 0) (x/t)
  radius : ℝ
  cone : ℝ
  height : ℝ
  positive : 0 < radius
  nonneg : 0 ≤ height
  exterior : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius,
    (∀ z, z < -cone → fan l r z = l) ∧ (∀ z, cone < z → fan l r z = r)
  bound : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius,
    ∀ z, dist l (fan l r z) ≤ height * dist l r
  shock : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius, ∀ s,
    velocity r < velocity l → RankineHugoniot G l r s → fan l r = jump l r s
  contact : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius,
    velocity l = velocity r → pressure l = pressure r → fan l r = jump l r 0
  rare : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius, ∀ k : Family,
    velocity l < velocity r → entropy r = entropy l →
    (let I := ∫ p in pressure l..pressure r, (G.soundSpeed (velocity base,p,entropy l))⁻¹
     (k = .slow ∧ pressure r < pressure l ∧ I = -(velocity r - velocity l)) ∨
     (k = .fast ∧ pressure l < pressure r ∧ I = velocity r - velocity l)) →
    (∀ z, z < characteristic G k l → fan l r z = l) ∧
    (∀ z, characteristic G k r < z → fan l r z = r)

variable {a}
def Riemann.isolated (fan : a.Riemann) : LineFans (a.solver hr chart valid) where
  fan := fan.fan
  isolated := by
    let L := a.solver hr chart valid
    constructor
    · intro u hu
      have sub : L.smallRadius ≤ R := by
        have h : L.radius ≤ R := min_le_left _ _
        linarith only [LineFans.four_mul_smallRadius_le L,L.smallRadius_pos,h]
      exact fan.diagonal u (hu.trans sub)
    intro u v hu hv
    let f := LineFans.cutoff base u v
    have data : LineData base L.radius f := LineFans.cutoff_data L hu hv
    have mem := a.mem_of_data chart data
    obtain ⟨F,hF,pieces,away,lo,hi⟩ := LineFans.steps_partition base u v
    refine ⟨a.path f,1/2,⟨f,mem,rfl⟩,by norm_num,?_,?_⟩
    · rw [a.at_start mem]
      exact (LineFans.cutoff_eq_jump base u v).mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
    have step := fan.consistent f mem F hF pieces away
    change Function.leftLim f 0 = u at lo
    change f 0 = v at hi
    rw [lo,hi] at step
    filter_upwards [step,Ioc_mem_nhdsGT zero_lt_one] with t test ht
    rw [a.path_eq (Ioc_subset_Icc_self ht)]
    exact test

def Riemann.models (fan : a.Riemann) : LineModels (a.solver hr chart valid) where
  models := fan.isolated hr chart valid
  radius := min fan.radius (a.solver hr chart valid).smallRadius
  cone := fan.cone
  height := fan.height
  standard := by
    have sub := closedBall_subset_closedBall (x := base)
      (min_le_left fan.radius (a.solver hr chart valid).smallRadius)
    exact ⟨lt_min fan.positive (a.solver hr chart valid).smallRadius_pos,
      min_le_right _ _,fan.nonneg,fun l hl r hr => fan.exterior l (sub hl) r (sub hr),
      fun l hl r hr => fan.bound l (sub hl) r (sub hr),
      fun l hl r hr => fan.shock l (sub hl) r (sub hr),
      fun l hl r hr => fan.contact l (sub hl) r (sub hr),
      fun l hl r hr => fan.rare l (sub hl) r (sub hr)⟩

end SmallSemigroup

end PeriodicEuler
end
end
