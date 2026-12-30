-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SimpleFront
public import PeriodicEuler.Finiteness

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
namespace MixedFront
open PhysicalTimes ContactInteraction PrefixLink.CrossingGeometry
open FrozenFront (Wave)
open Interaction (shock shock_bounds)

set_option autoImplicit false

/-! # Transport of a nonphysical jump (Lemma 2.5)

The incoming jumps are U → P → R, the outgoing ones U → T → R.
The physical jumps P → R and U → T have the same signed strength.
Measure both nonphysical jumps in the product metric on states. -/

variable {G : Gas} {base U P R T : State} {m : GasSolver G base}
  {p : PhysicalEvents.Box m} {b : SimpleFront.Box p} {a : Family} {σ r : ℝ}

/-- A single wave in spatial order, including the stationary family. -/
def Physical (m : GasSolver G base) (a : Family) (σ : ℝ) (U T : State) : Prop :=
  match a with
  | .slow => Wave m false σ U T
  | .contact => Jump U T σ
  | .fast => Wave m true σ U T

theorem Physical.size (h : Physical m a σ U T) (hU : U ∈ closedBall base r)
    (hT : T ∈ closedBall base r) : |σ| ≤ 2 * r := by
  have sound {w : Bool} (hw : Wave m w σ U T) : |σ| ≤ 2 * r := by
    rw [← hw.strength, ← Real.dist_eq, two_mul]
    exact ((le_max_left _ _ : dist (velocity T) (velocity U) ≤ dist T U).trans
      (dist_triangle_right T U base)).trans (add_le_add hT hU)
  cases a with
  | slow => exact sound (w := false) h
  | fast => exact sound (w := true) h
  | contact => exact Jump.small h hU hT

/-- Compare increments at their prescribed endpoints. For w the increment
is the right state minus the backward trace. -/
private theorem increments (m : GasSolver G base) :
    ∃ s > 0, ∃ L : ℝ, 0 < L ∧
      ∀ {σ : ℝ}, |σ| ≤ s → ∀ X ∈ closedBall base s, ∀ Y ∈ closedBall base s,
        dist (zEnd m.curves (σ,X) - X) (zEnd m.curves (σ,Y) - Y) ≤ L * |σ| * dist X Y ∧
        dist (X - wStart m.curves (σ,X)) (Y - wStart m.curves (σ,Y)) ≤
          L * |σ| * dist X Y := by
  obtain ⟨f,g,hf,hg,_,_,hz,hw,he,_⟩ := m.smooth
  let coeff := fun q => (f q,g q,m.curves.z.factor q)
  have hc : ContDiffAt ℝ 1 coeff (0,base) :=
    (hf.prodMk (hg.prodMk m.factorZ)).of_le (by simp)
  obtain ⟨C,V,hV,lip⟩ := hc.exists_lipschitzOnWith
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let L : ℝ := C + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min s 1,lt_min hs one_pos,L,hL,?_⟩
  intro σ hσ X hX Y hY
  have mem (A : State) (hA : A ∈ closedBall base (min s 1)) : (σ,A) ∈ V := by
    apply sub
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le hσ (mem_closedBall.mp hA)).trans (min_le_left _ _)
  have bound : dist (coeff (σ,X)) (coeff (σ,Y)) ≤ L * dist X Y := by
    refine (lip.dist_le_mul _ (mem X hX) _ (mem Y hY)).trans ?_
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
  unfold coeff at bound
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff,Real.dist_eq,Real.dist_eq,
    Real.dist_eq] at bound
  have hp : |WaveSplice.drop f g (σ,X) - WaveSplice.drop f g (σ,Y)| ≤
      L * |σ| * dist X Y := by
    rw [WaveSplice.drop, WaveSplice.drop, ← mul_sub, abs_mul, mul_comm L, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg σ)
    by_cases h : σ < 0
    · simpa only [h,ite_true] using bound.2.1
    · simpa only [h,ite_false] using bound.1
  have hs₃ : shock σ ^ 3 ≤ |σ| := by
    obtain ⟨h₀,h₁⟩ := shock_bounds σ
    rw [pow_succ]
    exact (mul_le_of_le_one_left h₀ (pow_le_one₀ h₀
      (h₁.trans (le_min_iff.mp hσ).2))).trans h₁
  have hS : |m.curves.z.ds σ X - m.curves.z.ds σ Y| ≤ L * |σ| * dist X Y := by
    rw [LocalProfile.Curve.ds, LocalProfile.Curve.ds, ← mul_sub, abs_mul, abs_pow,
      abs_of_nonneg (shock_bounds σ).1, mul_comm L, mul_assoc]
    exact mul_le_mul hs₃ bound.2.2 (abs_nonneg _) (abs_nonneg _)
  have ew (A : State) : m.curves.w.ds σ A = -m.curves.z.ds σ A := by
    rw [LocalProfile.Curve.ds, LocalProfile.Curve.ds, he, Pi.neg_apply, mul_neg]
  have z (A : State) : zEnd m.curves (σ,A) - A =
      (σ,-WaveSplice.drop f g (σ,A),m.curves.z.ds σ A) := by
    rw [zEnd, hz, Pi.neg_apply]
    exact Prod.ext (add_sub_cancel_left _ _)
      (Prod.ext (add_sub_cancel_left _ _) (add_sub_cancel_left _ _))
  have w (A : State) : A - wStart m.curves (σ,A) =
      (σ,WaveSplice.drop f g (σ,A),-m.curves.z.ds σ A) := by
    rw [wStart, hw, ew]
    exact Prod.ext (sub_sub_cancel _ _) (Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _))
  have h0 : 0 ≤ L * |σ| * dist X Y := by positivity
  simp only [z, w, Prod.dist_eq, dist_self, Real.dist_eq, neg_sub_neg, max_le_iff]
  exact ⟨⟨h0,by rwa [abs_sub_comm],hS⟩,h0,hp,by rwa [abs_sub_comm]⟩

/-- The smaller ball accepts incident states. The larger ball contains
the new trace and admits comparison of any two actual waves. -/
structure Box (b : SimpleFront.Box p) where
  d : ℝ
  pos : 0 < d
  inside : d ≤ b.radius
  L : ℝ
  positiveL : 0 < L
  small : 2 * L * (2 * d) ≤ 1
  increments : ∀ {σ : ℝ}, |σ| ≤ 2 * d → ∀ X ∈ closedBall base d, ∀ Y ∈ closedBall base d,
    dist (zEnd m.curves (σ,X) - X) (zEnd m.curves (σ,Y) - Y) ≤ L * |σ| * dist X Y ∧
    dist (X - wStart m.curves (σ,X)) (Y - wStart m.curves (σ,Y)) ≤ L * |σ| * dist X Y
  radius : ℝ
  positive : 0 < radius
  size : 2 * radius ≤ d
  path : ∀ q ∈ closedBall ((base,0,0,0) : SimpleFront.Data) (2 * radius),
    b.f.path q ∈ closedBall (base,base,base) d

/-- The outer ball can be taken inside any additional local chart. -/
theorem exists_box_le (b : SimpleFront.Box p) (hr : 0 < r) :
    ∃ c : Box b, c.d ≤ r := by
  obtain ⟨s,hs,L,hL,h⟩ := increments m
  let d := min r (min b.radius (min (s / 2) (1 / (4 * L))))
  have hd : 0 < d := lt_min hr (lt_min b.positive (lt_min (half_pos hs) (by positivity)))
  have ⟨dr,db,ds,dl⟩ : d ≤ r ∧ d ≤ b.radius ∧ d ≤ s / 2 ∧ d ≤ 1 / (4 * L) := by
    simp only [← le_min_iff]
    exact le_rfl
  have sub := closedBall_subset_closedBall (x := base) (show d ≤ s by linarith only [hs,ds])
  have ht : Tendsto b.f.path (𝓝 (base,0,0,0)) (𝓝 (base,base,base)) := by
    rw [← b.f.path_base]
    exact (b.f.path_smooth (m.factorZ.of_le (by simp))).continuousAt
  obtain ⟨t,ht',hp⟩ := nhds_basis_closedBall.mem_iff.mp (ht (closedBall_mem_nhds _ hd))
  refine ⟨⟨d,hd,db,L,hL,?_,fun hσ _ hX _ hY =>
    h (hσ.trans (by linarith only [ds])) _ (sub hX) _ (sub hY),
    min t d / 2,half_pos (lt_min ht' hd),?_,?_⟩,dr⟩
  · linarith only [(le_div_iff₀ (by positivity : 0 < 4 * L)).mp dl]
  · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact min_le_right _ _
  · intro q hq
    exact hp (closedBall_subset_closedBall (by linarith only [min_le_left t d]) hq)

theorem exists_box (b : SimpleFront.Box p) : Nonempty (Box b) := by
  obtain ⟨c,_⟩ := exists_box_le b b.positive
  exact ⟨c⟩

namespace Box
variable (c : Box b)

theorem subset : closedBall base c.radius ⊆ closedBall base c.d :=
  closedBall_subset_closedBall (by linarith only [c.positive,c.size])

theorem simple : closedBall base c.d ⊆ closedBall base b.radius :=
  closedBall_subset_closedBall c.inside

def K : ℝ := 2 * c.L

theorem K_nonneg : 0 ≤ c.K := mul_nonneg (by norm_num) c.positiveL.le

theorem scaled (hP : P ∈ closedBall base c.d) (hR : R ∈ closedBall base c.d)
    (hin : Physical m a σ P R) : c.K * |σ| ≤ 1 :=
  (mul_le_mul_of_nonneg_left (hin.size hP hR) c.K_nonneg).trans c.small

private theorem difference (hU : U ∈ closedBall base c.d) (hP : P ∈ closedBall base c.d)
    (hR : R ∈ closedBall base c.d) (hT : T ∈ closedBall base c.d)
    (hin : Physical m a σ P R) (hout : Physical m a σ U T) :
    dist (T - U) (R - P) ≤ c.L * |σ| * max (dist U P) (dist T R) := by
  have hσ := hin.size hP hR
  have hn := mul_nonneg c.positiveL.le (abs_nonneg σ)
  cases a with
  | slow =>
    have h : dist (T - U) (R - P) ≤ c.L * |σ| * dist U P := by
      rw [show T = zEnd m.curves (σ,U) from hout,show R = zEnd m.curves (σ,P) from hin]
      exact (c.increments hσ _ hU _ hP).1
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hn)
  | fast =>
    have h : dist (T - U) (R - P) ≤ c.L * |σ| * dist T R := by
      rw [show U = wStart m.curves (σ,T) from hout,show P = wStart m.curves (σ,R) from hin]
      exact (c.increments hσ _ hT _ hR).2
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)
  | contact =>
    have jump {A B : State} (h : Jump A B σ) : B - A = (0,0,σ) :=
      Prod.ext (sub_eq_zero.mpr h.vel.symm) (Prod.ext (sub_eq_zero.mpr h.press.symm) h.ent)
    rw [jump (A := U) (B := T) hout,jump (A := P) (B := R) hin,dist_self]
    exact mul_nonneg hn (le_max_of_le_left dist_nonneg)

/-- Transport between two actual waves. For fast waves the change of
increment is paid by the outgoing distance. First bound the larger of
the distances by twice the incoming one, then insert that bound back
into the error term to recover the unit constant at zero. -/
theorem growth (hU : U ∈ closedBall base c.d) (hP : P ∈ closedBall base c.d)
    (hR : R ∈ closedBall base c.d) (hT : T ∈ closedBall base c.d)
    (hin : Physical m a σ P R) (hout : Physical m a σ U T) :
    dist T R ≤ (1 + c.K * |σ|) * dist U P := by
  let D := max (dist U P) (dist T R)
  have hD : 0 ≤ D := le_max_of_le_left dist_nonneg
  have hn := mul_nonneg c.positiveL.le (abs_nonneg σ)
  have step : D ≤ dist U P + c.L * |σ| * D := by
    refine max_le (le_add_of_nonneg_right (mul_nonneg hn hD)) ?_
    have triangle : dist T R ≤ dist U P + dist (T - U) (R - P) := by
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
      calc
        _ = ‖(U - P) + (T - U - (R - P))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    exact triangle.trans (add_le_add le_rfl (c.difference hU hP hR hT hin hout))
  have scale := c.scaled hP hR hin
  unfold K at scale ⊢
  have twice : D ≤ 2 * dist U P := by
    linarith only [step,mul_le_mul_of_nonneg_right scale hD]
  refine (le_max_right _ _ : dist T R ≤ D).trans (step.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left twice hn]

/-- A nonzero nonphysical jump survives the crossing. Conversely, equal
left states determine the same transmitted endpoint in the box. -/
theorem eq_iff (hU : U ∈ closedBall base c.d) (hP : P ∈ closedBall base c.d)
    (hR : R ∈ closedBall base c.d) (hT : T ∈ closedBall base c.d)
    (hin : Physical m a σ P R) (hout : Physical m a σ U T) : T = R ↔ U = P := by
  constructor
  · intro e
    have h := c.difference hU hP hR hT hin hout
    rw [e,dist_self,max_eq_left dist_nonneg,dist_sub_left] at h
    have hs := c.scaled hP hR hin
    unfold K at hs
    apply dist_eq_zero.mp
    linarith only [h,mul_le_mul_of_nonneg_right hs (dist_nonneg (x := U) (y := P)),
      dist_nonneg (x := U) (y := P)]
  · intro e
    have h := c.growth hU hP hR hT hin hout
    rw [e,dist_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

/-- Single-edit bound for a prefix extended by one crossing. -/
theorem twice (hU : U ∈ closedBall base c.d) (hP : P ∈ closedBall base c.d)
    (hR : R ∈ closedBall base c.d) (hT : T ∈ closedBall base c.d)
    (hin : Physical m a σ P R) (hout : Physical m a σ U T) :
    dist T R ≤ 2 * dist U P :=
  (c.growth hU hP hR hT hin hout).trans (mul_le_mul_of_nonneg_right
    (by linarith only [c.scaled hP hR hin]) dist_nonneg)

end Box

/-- Install only the specified signed strength in the simplified solver. -/
def slots (a : Family) (σ : ℝ) : ℝ × ℝ × ℝ :=
  match a with
  | .slow => (σ,0,0)
  | .contact => (0,σ,0)
  | .fast => (0,0,σ)

def endpoint (b : SimpleFront.Box p) (U : State) (a : Family) (σ : ℝ) : State :=
  b.endpoint U (slots a σ).1 (slots a σ).2.1 (slots a σ).2.2

private theorem slots_small {δ : ℝ} (a : Family) (h : |σ| ≤ δ) :
    SimpleFront.Small δ (slots a σ).1 (slots a σ).2.1 (slots a σ).2.2 := by
  have hn := (abs_nonneg σ).trans h
  cases a <;> simp [SimpleFront.Small, slots, h, hn]

/-- Delete the two zero slots in a one-wave output. -/
theorem physical_of_outgoing {Ω : Set State} {δ : ℝ} {A B : State}
    (out : TwoSounds.Outgoing m Ω δ U A B T
      (slots a σ).1 (slots a σ).2.1 (slots a σ).2.2) :
    Physical m a σ U T := by
  obtain ⟨f,g,_,_,_,_,hz,hw,_⟩ := m.smooth
  have z (X : State) : zEnd m.curves (0,X) = X := by
    simp [zEnd,hz,WaveSplice.drop,velocity,pressure,entropy]
  have w (X : State) : wStart m.curves (0,X) = X := by
    simp [wStart,hw,WaveSplice.drop,velocity,pressure,entropy]
  have left : A = zEnd m.curves ((slots a σ).1,U) := out.z
  have right : B = wStart m.curves ((slots a σ).2.2,T) := out.w
  have mid : Jump A B (slots a σ).2.1 := ⟨out.velocity_eq,out.pressure_eq,out.entropy_eq⟩
  cases a with
  | slow =>
    have e : A = B := dist_eq_zero.mp (mid.dist_eq.trans abs_zero)
    have t : B = T := right.trans (w T)
    exact (e.trans t).symm.trans left
  | contact =>
    have u : A = U := left.trans (z U)
    have t : B = T := right.trans (w T)
    rw [← u,← t]
    exact mid
  | fast =>
    have u : A = U := left.trans (z U)
    have e : A = B := dist_eq_zero.mp (mid.dist_eq.trans abs_zero)
    exact (u.symm.trans e).trans right

namespace Box
variable (c : Box b)

/-- The transmitted physical jump exists on the same closed ball for
all three families and both signs. Its new trace lies in the outer ball. -/
theorem outgoing (hU : U ∈ closedBall base c.radius) (hσ : |σ| ≤ 2 * c.radius)
    (a : Family) :
    Physical m a σ U (endpoint b U a σ) ∧ endpoint b U a σ ∈ closedBall base c.d := by
  have hd : 2 * c.radius ≤ b.δ := c.size.trans (c.inside.trans
    (by linarith only [b.size,b.positive]))
  have out := (b.outgoing (b.subset (c.simple (c.subset hU)))
    (slots_small a (hσ.trans hd))).1
  have h := c.path _ (SimpleFront.data_mem.mpr
    ⟨closedBall_subset_closedBall (show c.radius ≤ 2 * c.radius by
      linarith only [c.positive]) hU,slots_small a hσ⟩)
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq] at h
  exact ⟨physical_of_outgoing out,(le_max_right _ _).trans ((le_max_right _ _).trans h)⟩

/-- Sharp estimate at the explicit endpoint of the simplified solver. -/
theorem transport (hU : U ∈ closedBall base c.radius) (hP : P ∈ closedBall base c.radius)
    (hR : R ∈ closedBall base c.radius) (hin : Physical m a σ P R) :
    dist (endpoint b U a σ) R ≤ (1 + c.K * |σ|) * dist U P := by
  obtain ⟨hout,hT⟩ := c.outgoing hU (hin.size hP hR) a
  exact c.growth (c.subset hU) (c.subset hP) (c.subset hR) hT hin hout

/-- Resolve the mixed collision from its three incident states. Neither
a separate strength cutoff nor a bound on the new state is required. -/
theorem resolve (hU : U ∈ closedBall base c.radius) (hP : P ∈ closedBall base c.radius)
    (hR : R ∈ closedBall base c.radius) (hin : Physical m a σ P R) :
    ∃ T ∈ closedBall base c.d, Physical m a σ U T ∧
      dist T R ≤ (1 + c.K * |σ|) * dist U P := by
  obtain ⟨hout,hT⟩ := c.outgoing hU (hin.size hP hR) a
  exact ⟨_,hT,hout,c.transport hU hP hR hin⟩

end Box

/-- Successive traces of a single nonphysical jump. The physical wave
crossed at i joins the right traces before resolution and the left
traces afterwards. There are no scalar growth assumptions. -/
structure Track (c : Box b) where
  last : ℕ
  left : ℕ → State
  right : ℕ → State
  wave : ℕ → Family × ℝ
  inside : ∀ i ≤ last, left i ∈ closedBall base c.d ∧ right i ∈ closedBall base c.d
  incoming : ∀ i < last, Physical m (wave i).1 (wave i).2 (right i) (right (i+1))
  outgoing : ∀ i < last, Physical m (wave i).1 (wave i).2 (left i) (left (i+1))

namespace Track
variable {c : Box b} (t : Track c)

/-- The factor field holds the increment above one. -/
def path : Finiteness.Path where
  last := t.last
  size := fun i => dist (t.left i) (t.right i)
  factor := fun i => c.K * |(t.wave i).2|

/-- Total physical strength met by this label, with multiplicity. -/
def load : ℝ := ∑ i ∈ Finset.range t.last, |(t.wave i).2|

theorem growth : t.path.Growth (dist (t.left 0) (t.right 0)) (c.K * t.load) := by
  refine ⟨le_rfl,fun i _ => mul_nonneg c.K_nonneg (abs_nonneg _),?_,?_⟩
  · intro i hi
    obtain ⟨hU,hP⟩ := t.inside i (Nat.le_of_lt hi)
    obtain ⟨hT,hR⟩ := t.inside (i+1) hi
    exact c.growth hU hP hR hT (t.incoming i hi) (t.outgoing i hi)
  · rw [load,Finset.mul_sum]
    exact le_rfl

/-- Specialize to a physical birth at the product threshold used by
Finiteness.Book.Paths.errors. The accurate branch leaves a zero jump.
The only global estimate needed here is on the strengths encountered. -/
theorem error {C A Δ θ x y z k : ℝ} {fast : Bool}
    (hU : U ∈ closedBall base b.radius) (hP : P ∈ closedBall base b.radius)
    (hR : R ∈ closedBall base b.radius) (hin : SimpleFront.Incoming m U P R fast x y z k)
    (left : t.left 0 = if θ ≤ |x * (y + z + k)| then R else
      b.endpoint U (SimpleFront.slowStrength fast x y z) k (SimpleFront.fastStrength fast x y z))
    (right : t.right 0 = R) (hΔ : 0 ≤ Δ) (hload : t.load ≤ A * Δ)
    (birth : b.K ≤ C) (cross : c.K * A ≤ C) :
    t.path.Growth (if θ ≤ |x * (y + z + k)| then 0 else C * |x * (y + z + k)|) (C * Δ) := by
  have h := t.growth
  refine ⟨h.start.trans ?_,h.nonneg,h.step,h.total.trans ?_⟩
  · rw [left,right]
    split
    · exact (dist_self _).le
    · exact (b.product hU hP hR hin).trans (mul_le_mul_of_nonneg_right birth (abs_nonneg _))
  · refine (mul_le_mul_of_nonneg_left hload c.K_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cross hΔ

end Track

end MixedFront
end PeriodicEuler
end
end
