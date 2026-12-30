-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalCubic
public import PeriodicEuler.FrozenFront
public import PeriodicEuler.PrefixLink
public import PeriodicEuler.SingleSolver
public import PeriodicEuler.ContactPotential

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology
namespace PeriodicEuler
namespace TwoSounds

open PhysicalTimes Interaction PhysicalCubic ActualPhi SingleSolver
open FrozenFront (Wave)
open UnitInteractions (Event)
open PrefixLink (Resolution)

set_option autoImplicit false

/-! Lemma 2.1(ii,iii). Both paths run left to right from U to R.
P is the common trace of the incoming sounds. A and B are the left
and right traces of the outgoing contact. All strengths are signed. -/

variable {G : Gas} {base U P R A B : State} {m : GasSolver G base} {Ω : Set State}
  {δ L C x y z α k β : ℝ} {fast : Bool}

/-- The primary family of the event is w exactly when fast is true. -/
inductive Incoming (m : GasSolver G base) (U P R : State) : Bool → ℝ → ℝ → ℝ → Prop where
  | wz {x z : ℝ} (first : Wave m true x U P) (second : Wave m false z P R) :
      Incoming m U P R true x 0 z
  | ww {x y : ℝ} (first : Wave m true x U P) (second : Wave m true y P R) :
      Incoming m U P R true x y 0
  | zz {x y : ℝ} (first : Wave m false x U P) (second : Wave m false y P R) :
      Incoming m U P R false x y 0

/-- The outgoing path is always z, contact, w in spatial order. -/
structure Outgoing (m : GasSolver G base) (Ω : Set State) (δ : ℝ)
    (U A B R : State) (α k β : ℝ) : Prop where
  left : A ∈ Ω
  right : B ∈ Ω
  smallZ : |α| ≤ δ
  smallW : |β| ≤ δ
  z : Wave m false α U A
  w : Wave m true β B R
  velocity_eq : velocity A = velocity B
  pressure_eq : pressure A = pressure B
  entropy_eq : entropy B - entropy A = k

/-- Output slots u and v follow the primary family, independently
of the order of the outgoing waves. -/
def event (fast : Bool) (x y z α k β : ℝ) : Event :=
  ⟨x,y,z,0,if fast then β else α,if fast then α else β,k⟩

/-- Orient the primitive so its linear part is primary minus secondary.
The reference pressure is fixed once for the entire interaction. -/
def contribution (G : Gas) (fast : Bool) (U A B : State) : ℝ :=
  if fast then phi G (pressure U) B - phi G (pressure U) A
  else phi G (pressure U) A - phi G (pressure U) B

private def negate (g : Cubic Ω δ L) : Cubic Ω δ L where
  factor := -g.factor
  convex := g.convex
  bound := fun p hp => by rw [Pi.neg_apply, abs_neg]; exact g.bound p hp
  diff := fun p hp => (g.diff p hp).neg
  deriv := fun p hp => by rw [fderiv_neg, norm_neg]; exact g.deriv p hp

private theorem negate_jump (g : Cubic Ω δ L) (t : ℝ) (V : State) :
    (negate g).jump t V = -g.jump t V := by
  simp only [Cubic.jump, negate, Pi.neg_apply, mul_neg]

theorem Outgoing.contact_dist (out : Outgoing m Ω δ U A B R α k β) :
    dist B A = |k| := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |velocity B - velocity A| (max |pressure B - pressure A|
    |entropy B - entropy A|) = _
  rw [out.velocity_eq, out.pressure_eq, out.entropy_eq, sub_self, sub_self, abs_zero,
    max_eq_right (abs_nonneg k), max_eq_right (abs_nonneg k)]

/-- The transmitted w wave starts at B. The intervening displacement
is paid for by the outgoing z wave and the entropy jump alone. -/
theorem Outgoing.shift (out : Outgoing m Ω δ U A B R α k β) (hL : 1 ≤ L)
    (hz : dist A U ≤ L * |α|) : dist U B ≤ L * (|α| + |k|) := by
  rw [dist_comm, mul_add, add_comm]
  exact (dist_triangle B A U).trans (add_le_add
    (out.contact_dist.le.trans (le_mul_of_one_le_left (abs_nonneg k) hL)) hz)

/-- Supply all comparison and displacement data from the two paths.
In the z-z case the z wave starts at U on both paths, and the new w
wave starts at B. Only the two φ coefficients change sign. -/
theorem Incoming.inputs (hin : Incoming m U P R fast x y z)
    (laws : Laws m Ω δ L (pressure U)) (hL : 1 ≤ L)
    (hU : U ∈ Ω) (hP : P ∈ Ω) (hR : R ∈ Ω)
    (hxy : |x| + |y| ≤ δ) (hz : |z| ≤ δ)
    (out : Outgoing m Ω δ U A B R α k β)
    (hc : ContactPhi L δ k (contribution G fast U A B)) :
    Inputs Ω δ L (event fast x y z α k β) := by
  have hx := (le_add_of_nonneg_right (abs_nonneg y)).trans hxy
  have hy := (le_add_of_nonneg_left (abs_nonneg x)).trans hxy
  have a := laws.z out.smallZ hU out.left out.z
  have b := laws.w out.smallW out.right hR out.w
  cases hin with
  | wz wx zz =>
    have i := laws.w hx hU hP wx
    have j := laws.z hz hP hR zz
    suffices Different Ω δ L x z β α k by exact .different rfl rfl this
    refine ⟨laws.rw,laws.sw,laws.rz,laws.sz,U,P,B,hU,hP,out.right,
      hx,hz,out.smallW,out.smallZ,i.dist,out.shift hL a.dist,?_⟩
    refine ⟨?_,⟨phi G (pressure U) B - phi G (pressure U) A,hc,?_⟩,?_⟩
    · linarith only [i.velocity,j.velocity,a.velocity,b.velocity,out.velocity_eq]
    · linarith only [i.phi,j.phi,a.phi,b.phi]
    · linarith only [i.entropy,j.entropy,a.entropy,b.entropy,out.entropy_eq]
  | ww wx wy =>
    have i := laws.w hx hU hP wx
    have j := laws.w hy hP hR wy
    suffices Same Ω δ L x y β α k by exact .same rfl rfl this
    refine ⟨laws.rw,laws.sw,laws.rz,laws.sz,U,P,B,U,hU,hP,out.right,hU,
      hxy,out.smallW,out.smallZ,i.dist,out.shift hL a.dist,?_⟩
    refine ⟨?_,⟨phi G (pressure U) B - phi G (pressure U) A,hc,?_⟩,?_⟩
    · linarith only [i.velocity,j.velocity,a.velocity,b.velocity,out.velocity_eq]
    · linarith only [i.phi,j.phi,a.phi,b.phi]
    · linarith only [i.entropy,j.entropy,a.entropy,b.entropy,out.entropy_eq]
  | zz zx zy =>
    have i := laws.z hx hU hP zx
    have j := laws.z hy hP hR zy
    suffices Same Ω δ L x y α β k by exact .same rfl rfl this
    refine ⟨negate laws.rz,laws.sz,negate laws.rw,laws.sw,U,P,U,B,hU,hP,hU,out.right,
      hxy,out.smallZ,out.smallW,i.dist,?_,?_⟩
    · rw [dist_self]
      exact mul_nonneg (zero_le_one.trans hL) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    refine ⟨?_,⟨phi G (pressure U) A - phi G (pressure U) B,hc,?_⟩,?_⟩
    · linarith only [i.velocity,j.velocity,a.velocity,b.velocity,out.velocity_eq]
    · simp only [negate_jump]
      linarith only [i.phi,j.phi,a.phi,b.phi]
    · linarith only [i.entropy,j.entropy,a.entropy,b.entropy,out.entropy_eq]

/-- Accurate resolution for a given physical chain in the chart. -/
theorem Incoming.accurate (hin : Incoming m U P R fast x y z)
    (laws : Laws m Ω δ L (pressure U)) (hL : 1 ≤ L)
    (hU : U ∈ Ω) (hP : P ∈ Ω) (hR : R ∈ Ω)
    (hxy : |x| + |y| ≤ δ) (hz : |z| ≤ δ)
    (out : Outgoing m Ω δ U A B R α k β)
    (hc : ContactPhi L δ k (contribution G fast U A B)) :
    Resolution Ω δ L (event fast x y z α k β) :=
  .accurate (hin.inputs laws hL hU hP hR hxy hz out hc)

variable {r d : ℝ}

private theorem strength_le {σ : ℝ} (h : Wave m fast σ U R)
    (hU : U ∈ closedBall base r) (hR : R ∈ closedBall base r) : |σ| ≤ 2 * r := by
  rw [← h.strength, ← Real.dist_eq, two_mul]
  exact ((le_max_left _ _ : dist (velocity R) (velocity U) ≤ dist R U).trans
    (dist_triangle_right R U base)).trans (add_le_add hR hU)

/-- Leave room for the sum of both incident strengths in case (iii). -/
theorem Incoming.small (hin : Incoming m U P R fast x y z)
    (hU : U ∈ closedBall base r) (hP : P ∈ closedBall base r) (hR : R ∈ closedBall base r)
    (hr : 2 * r ≤ d) : |x| + |y| ≤ 2 * d ∧ |z| ≤ 2 * d := by
  have hd : 0 ≤ d := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (dist_nonneg.trans (mem_closedBall.mp hU))).trans hr
  cases hin with
  | wz i j =>
    rw [abs_zero,add_zero]
    exact ⟨(strength_le i hU hP).trans (hr.trans (by linarith only [hd])),
      (strength_le j hP hR).trans (hr.trans (by linarith only [hd]))⟩
  | ww i j | zz i j =>
    rw [abs_zero,two_mul]
    exact ⟨add_le_add ((strength_le i hU hP).trans hr) ((strength_le j hP hR).trans hr),
      add_nonneg hd hd⟩

/-- Read the two complete sound waves and the intervening contact from
the local Riemann fan. Each signed output is evaluated on the outer pair. -/
theorem Outgoing.of_fan (f : Fan m (closedBall base d) U R) :
    Outgoing m (closedBall base d) (2 * d) U (zTrace m U R) (wTrace m U R) R
      (m.F.α U R) (m.F.k U R) (m.F.β U R) := by
  have hz : Wave m false (m.F.α U R) U (zTrace m U R) := rfl
  have hw : Wave m true (m.F.β U R) (wTrace m U R) R := rfl
  exact ⟨f.z_mem,f.w_mem,strength_le hz f.left_mem f.z_mem,
    strength_le hw f.w_mem f.right_mem,hz,hw,f.velocity_eq,f.pressure_eq,f.k.symm⟩

/-- The actual event has no incoming contact. Its outgoing contact and
both sound strengths come from the same Riemann problem. -/
def solverEvent (F : RiemannSolver) (U R : State) (fast : Bool) (x y z : ℝ) : Event :=
  event fast x y z (F.α U R) (F.k U R) (F.β U R)

/-- The input ball of radius `radius` leaves room for both contact
traces in the larger ball of radius d. -/
structure Box (m : GasSolver G base) where
  radius : ℝ
  positive : 0 < radius
  d : ℝ
  size : 2 * radius ≤ d
  inside : d ≤ m.radius
  L : ℝ
  scale : Scale L (2 * d)
  laws : ∀ U ∈ closedBall base d,
    Nonempty (Laws m (closedBall base d) (2 * d) L (pressure U))
  contact : ∀ U ∈ closedBall base d, ∀ A ∈ closedBall base d, ∀ B ∈ closedBall base d,
    ∀ k : ℝ, pressure A = pressure B → entropy B - entropy A = k →
      |pressure A - pressure U| ≤ L * (2 * d) → ∀ fast : Bool,
        ContactPhi L (2 * d) k (contribution G fast U A B)
  recovers : ∀ U ∈ closedBall base d, ∀ R ∈ closedBall base d, Recovers m U R
  fan : ∀ U ∈ closedBall base radius, ∀ R ∈ closedBall base radius,
    Fan m (closedBall base d) U R

namespace Box

variable (D : Box m)

theorem subset : closedBall base D.radius ⊆ closedBall base D.d :=
  closedBall_subset_closedBall (by linarith only [D.positive,D.size])

/-- The pressure offset for the contact is controlled by the outgoing
z wave, even for a z-z encounter. -/
theorem accurate (hU : U ∈ closedBall base D.radius) (hP : P ∈ closedBall base D.radius)
    (hR : R ∈ closedBall base D.radius) (hin : Incoming m U P R fast x y z) :
    Resolution (closedBall base D.d) (2 * D.d) D.L (solverEvent m.F U R fast x y z) := by
  obtain ⟨laws⟩ := D.laws U (D.subset hU)
  obtain ⟨hxy,hz⟩ := hin.small hU hP hR D.size
  have out := Outgoing.of_fan (D.fan U hU R hR)
  refine hin.accurate laws D.scale.one (D.subset hU) (D.subset hP) (D.subset hR)
    hxy hz out (D.contact U (D.subset hU) _ out.left _ out.right _
      out.pressure_eq out.entropy_eq ?_ fast)
  have ha := laws.z out.smallZ (D.subset hU) out.left out.z
  rw [← Real.dist_eq]
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans
    (ha.dist.trans (mul_le_mul_of_nonneg_left out.smallZ D.scale.pos))

theorem solver (hC : 44 * D.L ^ 2 ≤ C)
    (hU : U ∈ closedBall base D.radius) (hP : P ∈ closedBall base D.radius)
    (hR : R ∈ closedBall base D.radius) (hin : Incoming m U P R fast x y z) :
    Event.Solver C (solverEvent m.F U R fast x y z) :=
  (D.accurate hU hP hR hin).solver D.scale hC

/-- A fast w wave overtakes a slow z wave. -/
theorem wz (hC : 44 * D.L ^ 2 ≤ C)
    (hU : U ∈ closedBall base D.radius) (hP : P ∈ closedBall base D.radius)
    (hR : R ∈ closedBall base D.radius)
    (hw : U = wStart m.curves (x,P)) (hz : R = zEnd m.curves (z,P)) :
    Event.Solver C ⟨x,0,z,0,m.F.β U R,m.F.α U R,m.F.k U R⟩ :=
  D.solver hC hU hP hR (.wz hw hz)

/-- For two w waves the transmitted strength is β. -/
theorem ww (hC : 44 * D.L ^ 2 ≤ C)
    (hU : U ∈ closedBall base D.radius) (hP : P ∈ closedBall base D.radius)
    (hR : R ∈ closedBall base D.radius)
    (hx : U = wStart m.curves (x,P)) (hy : P = wStart m.curves (y,R)) :
    Event.Solver C ⟨x,y,0,0,m.F.β U R,m.F.α U R,m.F.k U R⟩ :=
  D.solver hC hU hP hR (.ww hx hy)

/-- For two z waves the transmitted strength is α. -/
theorem zz (hC : 44 * D.L ^ 2 ≤ C)
    (hU : U ∈ closedBall base D.radius) (hP : P ∈ closedBall base D.radius)
    (hR : R ∈ closedBall base D.radius)
    (hx : P = zEnd m.curves (x,U)) (hy : R = zEnd m.curves (y,P)) :
    Event.Solver C ⟨x,y,0,0,m.F.α U R,m.F.β U R,m.F.k U R⟩ :=
  D.solver hC hU hP hR (.zz hx hy)

end Box

/-- Choose one working radius and one solver constant for all three
encounters. The contact estimate can use its own initial neighborhood
and lower bound on L. -/
theorem exists_box (m : GasSolver G base) : Nonempty (Box m) := by
  have gas := m.estimates.regular base (mem_closedBall_self m.positive.le)
  obtain ⟨a,ha,K,_,contact⟩ := ContactPotential.oriented gas
  obtain ⟨b,hb,hrec,_⟩ := SingleSolver.exists_radii m
  obtain ⟨s,hs,hm,H,hH,laws⟩ := PhysicalCubic.uniform m
  let L := max H K
  have hL : 1 ≤ L := hH.trans (le_max_left _ _)
  have hp := zero_lt_one.trans_le hL
  let d := min b (min a (min (s / 2) (1 / (84 * L ^ 2))))
  have hd : 0 < d := lt_min hb.1 (lt_min ha (lt_min (half_pos hs) (by positivity)))
  have ⟨db,da,ds,dl⟩ : d ≤ b ∧ d ≤ a ∧ d ≤ s / 2 ∧ d ≤ 1 / (84 * L ^ 2) := by
    simp only [← le_min_iff]
    exact le_rfl
  have hδ : 2 * d ≤ s := by linarith only [ds]
  have sub := closedBall_subset_closedBall (x := base) da
  have recSub := closedBall_subset_closedBall (x := base) db
  have ds' : d ≤ s := by linarith only [hδ,hd]
  obtain ⟨t,ht,hfan⟩ := fan_radius m hd
  have small := closedBall_subset_closedBall (x := base) (min_le_left t (d / 2))
  refine ⟨⟨min t (d / 2),lt_min ht.1 (half_pos hd),d,?_,ds'.trans hm,L,
    ⟨hL,by positivity,?_⟩,?_,?_,fun _ hU _ hR => hrec _ (recSub hU) _ (recSub hR),
    fun _ hU _ hR => hfan _ (small hU) _ (small hR)⟩⟩
  · linarith only [min_le_right t (d / 2)]
  · have h := (le_div_iff₀ (by positivity : 0 < 84 * L ^ 2)).mp dl
    linarith only [h]
  · intro U hU
    have h₀ : pressure U ∈ closedBall (pressure base) d := by
      simp only [mem_closedBall,Prod.dist_eq,max_le_iff] at hU
      exact hU.2.1
    exact laws _ _ hδ (le_max_left _ _) _ (closedBall_subset_closedBall ds' h₀)
      _ (closedBall_subset_closedBall ds') (convex_closedBall _ _)
  · intro U hU A hA B hB
    exact contact _ _ (le_max_right _ _) U (sub hU) A (sub hA) B (sub hB)

end TwoSounds
end PeriodicEuler
end
end
