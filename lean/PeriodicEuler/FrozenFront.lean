-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasSolver
public import PeriodicEuler.ActualPhi
public import PeriodicEuler.AtomicPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
namespace FrozenFront
open PhysicalTimes FrontConvergence RunInput

set_option autoImplicit false

variable {G : Gas} {base l r x : State} {m : GasSolver G base} {σ s : ℝ} {w : Bool}

/-- The strength is oriented from left to right. The prescribed state is
the right trace for w and the left trace for z. -/
def Wave (m : GasSolver G base) (w : Bool) (σ : ℝ) (l r : State) : Prop :=
  if w then l = wStart m.curves (σ,r) else r = zEnd m.curves (σ,l)

theorem Wave.strength (h : Wave m w σ l r) : velocity r - velocity l = σ := by
  cases w with
  | false =>
    have he : r = zEnd m.curves (σ,l) := h
    rw [he]
    exact add_sub_cancel_left _ _
  | true =>
    have he : l = wStart m.curves (σ,r) := h
    rw [he]
    exact sub_sub_cancel _ _

/-- Only sound fronts require a wave identification. -/
def Identified (m : GasSolver G base) (w : Bool) (f : Front) : Prop :=
  match f.kind with
  | .shock σ _ => σ < 0 ∧ Wave m w σ f.left f.right
  | .rare σ _ _ => 0 ≤ σ ∧ Wave m w σ f.left f.right
  | _ => True

/-- Integrate in physical order, freezing the entropy at x. -/
abbrev integral (m : GasSolver G base) (l r x : State) : ℝ :=
  ∫ q in pressure l..pressure r, (m.F.speed (velocity base,q,entropy x))⁻¹

private theorem coordinates {d : ℝ} (hx : x ∈ closedBall base d) :
    pressure x ∈ closedBall (pressure base) d ∧ entropy x ∈ closedBall (entropy base) d := by
  rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hx
  exact hx.2

/-- The full segment at either endpoint entropy lies in the solver chart. -/
theorem integral_eq_primitive (hl : l ∈ closedBall base m.radius)
    (hr : r ∈ closedBall base m.radius) (hx : x ∈ closedBall base m.radius) :
    integral m l r x = ActualPhi.primitive G (pressure l) (pressure r) (entropy x) := by
  apply intervalIntegral.integral_congr
  intro q hq
  have hp := (convex_closedBall (pressure base) m.radius).ordConnected.uIcc_subset
    (coordinates hl).1 (coordinates hr).1 hq
  have hy : (velocity base,q,entropy x) ∈ closedBall base m.radius := by
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le ((dist_self _).le.trans m.positive.le) (max_le hp (coordinates hx).2)
  exact congrArg Inv.inv (m.speed _ hy)

/-- Uniform estimates before changing the entropy in the w integral. -/
structure Upstream (m : GasSolver G base) (B P E σ : ℝ) (x : State) : Prop where
  small : |σ| ≤ 1
  pressure_w : |m.curves.w.dp (σ,x)| ≤ P * |σ|
  entropy_w : RiemannSolver.Increment E σ (m.curves.w.ds σ x)
  rare : 0 ≤ σ →
    ActualPhi.primitive G (pressure x) (pressure (zEnd m.curves (σ,x))) (entropy x) = -σ ∧
    ActualPhi.primitive G (pressure (wStart m.curves (σ,x))) (pressure x) (entropy x) = σ
  shock : σ < 0 →
    |-σ - ActualPhi.primitive G (pressure x) (pressure (zEnd m.curves (σ,x))) (entropy x)| ≤
      B * |σ|^3 ∧
    |σ - ActualPhi.primitive G (pressure (wStart m.curves (σ,x))) (pressure x) (entropy x)| ≤
      B * |σ|^3

private theorem upstream (m : GasSolver G base) (gas : G.Regular base) :
    ∃ B P E : ℝ, 0 ≤ B ∧ 0 ≤ P ∧ 0 ≤ E ∧
      ∀ᶠ q : ℝ × State in 𝓝 (0,base), Upstream m B P E q.1 q.2 := by
  obtain ⟨b,c,_,hc,_,hc0,hz,hw,_,_,hj⟩ := m.smooth
  obtain ⟨a,ha,hi⟩ := PressureCubic.frozen_integral gas hc m.factorZ hc0
    (hj.mono fun _ h => h.2.2.1)
  obtain ⟨P,E,hP,hE,hpe⟩ := m.curves.w.bounds
  let B := |a (0,base)| + 1
  have hb : ∀ᶠ q in 𝓝 ((0 : ℝ),base), |a q| < B :=
    ha.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one _))
  have ht : ∀ᶠ q : ℝ × State in 𝓝 (0,base), |q.1| < 1 :=
    continuousAt_fst.abs.eventually (gt_mem_nhds (by simp))
  refine ⟨B,P,E,by unfold B; positivity,hP,zero_le_one.trans hE,?_⟩
  filter_upwards [ht,hpe,m.rare,hi,hb] with q ht' hp hr h hB
  refine ⟨ht'.le,hp.1,hp.2,hr,?_⟩
  intro hn
  have he : |-q.1 - ActualPhi.primitive G (pressure q.2)
      (pressure q.2 - q.1 * c q) (entropy q.2)| ≤ B * |q.1|^3 := by
    change |-q.1 - (∫ p in pressure q.2..pressure q.2 - q.1 * c q,
      (G.soundSpeed (velocity base,p,entropy q.2))⁻¹)| ≤ _
    rw [h, sub_add_cancel_left, abs_neg, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hB.le (by positivity)
  have ez : pressure (zEnd m.curves (q.1,q.2)) = pressure q.2 - q.1 * c q := by
    change pressure q.2 + m.curves.z.dp q = _
    rw [hz, Pi.neg_apply, WaveSplice.drop, ite_eq_left hn, sub_eq_add_neg]
  have ew : pressure (wStart m.curves (q.1,q.2)) = pressure q.2 - q.1 * c q := by
    change pressure q.2 - m.curves.w.dp q = _
    rw [hw, WaveSplice.drop, ite_eq_left hn]
  rw [ez,ew]
  refine ⟨he,?_⟩
  unfold ActualPhi.primitive at he ⊢
  rw [intervalIntegral.integral_symm, sub_neg_eq_add, ← abs_neg, neg_add, ← sub_eq_add_neg]
  exact he

/-- If the other family and the contact vanish, the two solver traces
are the endpoints of the remaining sound curve. -/
def Anchors (m : GasSolver G base) (l r : State) : Prop :=
  m.F.k l r = 0 →
    (m.F.β l r = 0 → Wave m false (m.F.α l r) l r) ∧
    (m.F.α l r = 0 → Wave m true (m.F.β l r) l r)

private theorem anchors (m : GasSolver G base) :
    ∀ᶠ q : State × State in 𝓝 (base,base), Anchors m q.1 q.2 := by
  filter_upwards [m.solves.pressure_jump, m.solves.z_jump, m.solves.w_jump,
    continuousAt_fst.tendsto.eventually m.curves.z.zero,
    continuousAt_snd.tendsto.eventually m.curves.w.zero] with q hp hz hw ez ew
  have hu : m.F.α q.1 q.2 + m.F.β q.1 q.2 = velocity q.2 - velocity q.1 := by
    unfold RiemannSolver.α RiemannSolver.β
    ring
  have hS : m.F.sz q.1 q.2 + m.F.k q.1 q.2 + m.F.sw q.1 q.2 =
      entropy q.2 - entropy q.1 := by
    unfold RiemannSolver.sz RiemannSolver.k RiemannSolver.sw
    ring
  intro hk
  rw [hz,hw,hk,add_zero] at hS
  constructor
  · intro h
    rw [h,ew,add_zero] at hp
    rw [h,m.curves.w.ds_rare le_rfl,add_zero] at hS
    rw [h,add_zero] at hu
    change q.2 = zEnd m.curves (m.F.α q.1 q.2,q.1)
    exact Prod.ext (by change velocity q.2 = velocity q.1 + _; linarith only [hu])
      (Prod.ext (by change pressure q.2 = pressure q.1 + _; linarith only [hp])
        (by change entropy q.2 = entropy q.1 + _; linarith only [hS]))
  · intro h
    rw [h,ez,zero_add] at hp
    rw [h,m.curves.z.ds_rare le_rfl,zero_add] at hS
    rw [h,zero_add] at hu
    change q.1 = wStart m.curves (m.F.β q.1 q.2,q.2)
    exact Prod.ext (by change velocity q.1 = velocity q.2 - _; linarith only [hu])
      (Prod.ext (by change pressure q.1 = pressure q.2 - _; linarith only [hp])
        (by change entropy q.1 = entropy q.2 - _; linarith only [hS]))

/-- A common working radius and constants for both the finite rows and
the jumps of the BV solution. The strength range covers every pair of
traces in the ball. -/
structure Box (m : GasSolver G base) where
  radius : ℝ
  positive : 0 < radius
  inside : radius ≤ m.radius
  K : ℝ
  B : ℝ
  P : ℝ
  E : ℝ
  hK : 0 ≤ K
  hB : 0 ≤ B
  hP : 0 ≤ P
  hE : 0 ≤ E
  lip : ∀ x ∈ closedBall base radius, ∀ y ∈ closedBall base radius,
    |(m.F.speed x)⁻¹ - (m.F.speed y)⁻¹| ≤ K * dist x y
  branch : ∀ σ : ℝ, |σ| ≤ 2 * radius → ∀ x ∈ closedBall base radius, Upstream m B P E σ x
  anchor : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius, Anchors m l r
  subtract : ∀ l ∈ closedBall base radius, ∀ r ∈ closedBall base radius,
    ∀ x ∈ closedBall base radius,
    ActualPhi.primitive G (pressure base) (pressure r) (entropy x) -
      ActualPhi.primitive G (pressure base) (pressure l) (entropy x) =
      ActualPhi.primitive G (pressure l) (pressure r) (entropy x)

/-- Regularity at the center follows from the physical solver itself. -/
theorem exists_box (m : GasSolver G base) : Nonempty (Box m) := by
  have gas := m.estimates.regular base (mem_closedBall_self m.positive.le)
  have hn : m.F.speed base ≠ 0 := by
    rw [m.speed _ (mem_closedBall_self m.positive.le)]
    exact gas.soundSpeed_pos.ne'
  have hi : ContDiffAt ℝ 1 (fun x => (m.F.speed x)⁻¹) base :=
    ((m.solves.speed_smooth gas).inv hn).of_le (by simp)
  obtain ⟨K,V,hV,hK⟩ := hi.exists_lipschitzOnWith
  obtain ⟨B,P,E,hB,hP,hE,hu⟩ := upstream m gas
  obtain ⟨a,ha,branch⟩ := nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨d,hd,anchor⟩ := nhds_basis_closedBall.mem_iff.mp (anchors m)
  obtain ⟨e,he,sub⟩ := nhds_basis_closedBall.mem_iff.mp (ActualPhi.primitive_sub gas)
  obtain ⟨ρ,hρ,incl⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let R := min ρ m.radius
  let b := min R (min (a/2) (min d e))
  have hb : 0 < b := lt_min (lt_min hρ m.positive) (lt_min (half_pos ha) (lt_min hd he))
  have hbR : b ≤ R := min_le_left _ _
  have hbm : b ≤ m.radius := hbR.trans (min_le_right _ _)
  have hba : b ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hde : b ≤ min d e := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : closedBall base b ⊆ V :=
    (closedBall_subset_closedBall (hbR.trans (min_le_left _ _))).trans incl
  refine ⟨⟨b,hb,hbm,K,B,P,E,K.coe_nonneg,hB,hP,hE,?_,?_,?_,?_⟩⟩
  · intro x hx y hy
    rw [← Real.dist_eq]
    exact hK.dist_le_mul _ (hsmall hx) _ (hsmall hy)
  · intro σ hσ x hx
    apply branch (a := (σ,x))
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le (by linarith only [hσ,hba]) ((mem_closedBall.mp hx).trans (by linarith))
  · intro l hl r hr
    apply anchor (a := (l,r))
    rw [mem_closedBall, Prod.dist_eq]
    exact (max_le (mem_closedBall.mp hl) (mem_closedBall.mp hr)).trans
      (hde.trans (min_le_left _ _))
  · intro l hl r hr x hx
    apply sub (a := (pressure base,pressure r,pressure l,entropy x))
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self]
    exact (max_le hb.le (max_le (coordinates hr).1
      (max_le (coordinates hl).1 (coordinates hx).2))).trans (hde.trans (min_le_right _ _))

namespace Box

variable (b : Box m)

/-- The uniform cubic coefficient includes the cost of changing the
entropy of the w integral. -/
def D : ℝ := b.B + b.K * b.E * b.P

theorem hD : 0 ≤ b.D :=
  add_nonneg b.hB (mul_nonneg (mul_nonneg b.hK b.hE) b.hP)

theorem subset : closedBall base b.radius ⊆ closedBall base m.radius :=
  closedBall_subset_closedBall b.inside

theorem bound (x : State) (hx : x ∈ closedBall base b.radius) : |(m.F.speed x)⁻¹| ≤ m.M := by
  obtain ⟨_,hc,hc'⟩ := m.estimates.solver.positive
  rw [abs_of_pos (inv_pos.mpr (hc.trans_le (hc' x (b.subset hx))))]
  exact m.estimates.solver.upper x (b.subset hx)

theorem hM (m : GasSolver G base) : 0 ≤ m.M := by
  have h := mem_closedBall_self (x := base) m.positive.le
  obtain ⟨_,hc,hc'⟩ := m.estimates.solver.positive
  exact (inv_nonneg.mpr (hc.le.trans (hc' base h))).trans (m.estimates.solver.upper base h)

theorem strength_le (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (h : Wave m w σ l r) : |σ| ≤ 2 * b.radius := by
  rw [← h.strength, ← Real.dist_eq, two_mul]
  exact ((le_max_left _ _ : dist (velocity r) (velocity l) ≤ dist r l).trans
    (dist_triangle_right r l base)).trans (add_le_add hr hl)

private theorem potential_eq (hr : r ∈ closedBall base b.radius)
    (hx : x ∈ closedBall base b.radius) :
    localPotential m.F base b.radius (pressure r) (entropy x) =
      ActualPhi.primitive G (pressure base) (pressure r) (entropy x) := by
  rw [localPotential_eq _ _ (by rw [← Real.dist_eq]; exact (coordinates hr).1)
    (by rw [← Real.dist_eq]; exact (coordinates hx).2)]
  exact integral_eq_primitive (mem_closedBall_self m.positive.le) (b.subset hr) (b.subset hx)

/-- This form also identifies the increment used in a BV primitive. -/
theorem integral_eq (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (hx : x ∈ closedBall base b.radius) :
    integral m l r x =
      localPotential m.F base b.radius (pressure r) (entropy x) -
      localPotential m.F base b.radius (pressure l) (entropy x) := by
  rw [b.potential_eq hr hx,b.potential_eq hl hx,b.subtract _ hl _ hr _ hx]
  exact integral_eq_primitive (b.subset hl) (b.subset hr) (b.subset hx)

/-- The change of entropy in a w shock costs one extra power of the
strength. The entropy jump is cubic and the pressure interval is linear. -/
theorem w_switch (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (hn : σ < 0) (hw : Wave m true σ l r) :
    |integral m l r r - integral m l r l| ≤ b.K * b.E * b.P * |σ|^4 := by
  have h := b.branch σ (b.strength_le hl hr hw) r hr
  have he : l = wStart m.curves (σ,r) := hw
  have hp : |pressure r - pressure l| ≤ b.P * |σ| := by
    rw [he]
    change |pressure r - (pressure r - m.curves.w.dp (σ,r))| ≤ _
    rw [sub_sub_cancel]
    exact h.pressure_w
  have hs : |entropy r - entropy l| ≤ b.E * |σ|^3 := by
    rw [he]
    change |entropy r - (entropy r - m.curves.w.ds σ r)| ≤ _
    rw [sub_sub_cancel]
    exact h.entropy_w.shock hn
  rw [b.integral_eq hl hr hr, b.integral_eq hl hr hl]
  refine (localPotential_lip b.positive.le b.hK b.lip _ _ _ _).trans ?_
  calc
    _ ≤ b.K * (b.E * |σ|^3) * (b.P * |σ|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs b.hK) hp (abs_nonneg _)
        (mul_nonneg b.hK (mul_nonneg b.hE (by positivity)))
    _ = _ := by ring

/-- The signed shock estimate at the left entropy, valid for arbitrary
wave endpoints in the box. -/
theorem shock (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (hn : σ < 0) (hw : Wave m w σ l r) :
    |(if w then σ else -σ) -
      (∫ q in pressure l..pressure r, (m.F.speed (velocity base,q,entropy l))⁻¹)| ≤
      b.D * |σ|^3 := by
  have hσ := b.strength_le hl hr hw
  cases w with
  | false =>
    have he : r = zEnd m.curves (σ,l) := hw
    change |-σ - integral m l r l| ≤ _
    rw [integral_eq_primitive (b.subset hl) (b.subset hr) (b.subset hl), he]
    exact ((b.branch σ hσ l hl).shock hn).1.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg b.hK b.hE) b.hP)) (by positivity))
  | true =>
    have h := b.branch σ hσ r hr
    have hu : |σ - integral m l r r| ≤ b.B * |σ|^3 := by
      have he : l = wStart m.curves (σ,r) := hw
      rw [integral_eq_primitive (b.subset hl) (b.subset hr) (b.subset hr), he]
      exact (h.shock hn).2
    have h4 : |σ|^4 ≤ |σ|^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) h.small
    change |σ - integral m l r l| ≤ _
    rw [D, add_mul]
    exact (abs_sub_le _ (integral m l r r) _).trans (add_le_add hu
      ((b.w_switch hl hr hn hw).trans
        (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg b.hK b.hE) b.hP))))

/-- The physical rarefaction integrals are exact, including at zero. -/
theorem rare (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (hn : 0 ≤ σ) (hw : Wave m w σ l r) :
    integral m l r l = (if w then σ else -σ) := by
  have hσ := b.strength_le hl hr hw
  rw [integral_eq_primitive (b.subset hl) (b.subset hr) (b.subset hl)]
  cases w with
  | false =>
    have he : r = zEnd m.curves (σ,l) := hw
    rw [he]
    exact ((b.branch σ hσ l hl).rare hn).1
  | true =>
    have he : l = wStart m.curves (σ,r) := hw
    have hs : entropy l = entropy r := by
      rw [he]
      change entropy r - m.curves.w.ds σ r = _
      rw [m.curves.w.ds_rare hn,sub_zero]
    rw [hs,he]
    exact ((b.branch σ hσ r hr).rare hn).2


/-- Supply exactly the physical input required by the finite row estimate. -/
theorem physicalIncrement {f : Front} (hl : f.left ∈ closedBall base b.radius)
    (hr : f.right ∈ closedBall base b.radius) (h : Identified m w f) :
    Row.PhysicalIncrement m.F base b.D w f := by
  cases hk : f.kind with
  | shock σ v =>
    simp only [Identified, hk] at h
    simp only [Row.PhysicalIncrement, hk]
    exact b.shock hl hr h.1 h.2
  | rare σ lo hi =>
    simp only [Identified, hk] at h
    simp only [Row.PhysicalIncrement, hk]
    exact b.rare hl hr h.1 h.2
  | contact | nonphysical => simp only [Row.PhysicalIncrement, hk]

/-- A signed shock of a specified family can also be recognized using
the solver classification alone, with no additional jump laws. -/
theorem wave_of_single (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (single : Single m.F l r s) (hn : σ < 0) (hσ : velocity r - velocity l = σ)
    (hs : if w then 0 < s else s < 0) : Wave m w σ l r := by
  have hv := sub_neg.mp (hσ.trans_lt hn)
  cases single with
  | zero he => exact (hv.ne (congrArg velocity he.symm)).elim
  | contact _ he => exact (hv.ne he).elim
  | z neg _ hz hk hw =>
    have hf : w = false := by
      cases w
      · rfl
      · exact (neg.not_ge (le_of_lt hs)).elim
    rw [hf, ← hσ, ← hz]
    exact (b.anchor l hl r hr hk).1 hw
  | w pos _ hz hk hw =>
    have hf : w = true := by
      cases w
      · exact (pos.not_ge (le_of_lt hs)).elim
      · rfl
    rw [hf, ← hσ, ← hw]
    exact (b.anchor l hl r hr hk).2 hz

theorem shock_of_single (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (single : Single m.F l r s) (hn : σ < 0) (hσ : velocity r - velocity l = σ)
    (hs : if w then 0 < s else s < 0) :
    |(if w then σ else -σ) -
      (∫ q in pressure l..pressure r, (m.F.speed (velocity base,q,entropy l))⁻¹)| ≤
      b.D * |σ|^3 :=
  b.shock hl hr hn (b.wave_of_single hl hr single hn hσ hs)

/-- At a physical shock use the unperturbed Rankine–Hugoniot speed. -/
theorem shock_of_rh (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (rh : EntropyProduction.RankineHugoniot G l r s)
    (hn : σ < 0) (hσ : velocity r - velocity l = σ) (hs : if w then 0 < s else s < 0) :
    |(if w then σ else -σ) -
      (∫ q in pressure l..pressure r, (m.F.speed (velocity base,q,entropy l))⁻¹)| ≤
      b.D * |σ|^3 :=
  b.shock_of_single hl hr (m.estimates.classify _ (b.subset hl) _ (b.subset hr) _ rh
    (sub_nonpos.mp (hσ.trans_le hn.le))) hn hσ hs

/-- At an exact atom, the signed strength is β − α. This covers the
zero and stationary cases and requires no separate family tag. -/
theorem single (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (h : Single m.F l r s) :
    |m.F.β l r - m.F.α l r -
      (∫ q in pressure l..pressure r, (m.F.speed (velocity base,q,entropy l))⁻¹)| ≤
      b.D * (|m.F.β l r| + |m.F.α l r|)^3 := by
  cases h with
  | zero he hz _ hw => rw [hz,hw,he]; simp
  | contact _ _ hp _ hz _ hw => simp [hz,hw,hp]
  | z _ drop hz hk hw =>
    have hn := hz.trans_lt (sub_neg.mpr drop)
    rw [hw,zero_sub,abs_zero,zero_add]
    exact b.shock hl hr hn ((b.anchor _ hl _ hr hk).1 hw)
  | w _ drop hz hk hw =>
    have hn := hw.trans_lt (sub_neg.mpr drop)
    rw [hz,sub_zero,abs_zero,add_zero]
    exact b.shock hl hr hn ((b.anchor _ hl _ hr hk).2 hz)

/-- The same bound in the primitive coordinates used by the singleton
integral of the BV slice. -/
theorem single_potential (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (h : Single m.F l r s) :
    |m.F.β l r - m.F.α l r -
      (potential m.F base (pressure r) (entropy l) -
        potential m.F base (pressure l) (entropy l))| ≤
      b.D * (|m.F.β l r| + |m.F.α l r|)^3 := by
  have hp (x : State) (hx : x ∈ closedBall base b.radius) :=
    localPotential_eq m.F base
      (show |pressure x - pressure base| ≤ b.radius by rw [← Real.dist_eq]; exact (coordinates hx).1)
      (show |entropy l - entropy base| ≤ b.radius by rw [← Real.dist_eq]; exact (coordinates hl).2)
  rw [← hp _ hr, ← hp _ hl, ← b.integral_eq hl hr hl]
  exact b.single hl hr h


/-- For a split rarefaction one can use its isentropic integral directly.
A shock is specified by its strength and physical speed, independently
of any perturbation of the front speed. -/
theorem physicalIncrement_of_laws {f : Front} (hl : f.left ∈ closedBall base b.radius)
    (hr : f.right ∈ closedBall base b.radius)
    (law : match f.kind with
      | .shock σ v => σ < 0 ∧ velocity f.right - velocity f.left = σ ∧
          (if w then 0 < v else v < 0) ∧ EntropyProduction.RankineHugoniot G f.left f.right v
      | .rare σ _ _ => (∫ q in pressure f.left..pressure f.right,
          (G.soundSpeed (velocity base,q,entropy f.left))⁻¹) = (if w then σ else -σ)
      | _ => True) :
    Row.PhysicalIncrement m.F base b.D w f := by
  cases hk : f.kind with
  | shock σ v =>
    rw [hk] at law
    simp only [Row.PhysicalIncrement, hk]
    exact b.shock_of_rh hl hr law.2.2.2 law.1 law.2.1 law.2.2.1
  | rare σ lo hi =>
    rw [hk] at law
    simp only [Row.PhysicalIncrement, hk]
    exact (integral_eq_primitive (b.subset hl) (b.subset hr) (b.subset hl)).trans law
  | contact | nonphysical => simp only [Row.PhysicalIncrement, hk]

variable {p : Row} {run : OneStep.Run} {t start B δ M H C ε : ℝ}

/-- It suffices to put the represented profile in the box. At a front
with equal endpoints the strength vanishes even without a trace bound. -/
theorem row (h : p.Represents run t start B δ)
    (per : Function.Periodic (run.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (inside : ∀ x, run.profile t x ∈ closedBall base b.radius)
    (waves : ∀ i, Identified m (p.family i) (p.front i)) :
    ∀ i, Row.PhysicalIncrement m.F base b.D (p.family i) (p.front i) := by
  intro i
  have hw := waves i
  by_cases he : (p.front i).left = (p.front i).right
  · cases hk : (p.front i).kind with
    | shock σ _ | rare σ _ _ =>
      simp only [Identified, hk] at hw
      have hz : σ = 0 := hw.2.strength.symm.trans (sub_eq_zero.mpr (congrArg velocity he.symm))
      simp [Row.PhysicalIncrement, hk, Row.frozenJump, he, hz]
    | contact | nonphysical => simp only [Row.PhysicalIncrement, hk]
  obtain ⟨hl,hr⟩ := h.front_traces per hd 0 i he
  refine b.physicalIncrement ?_ ?_ hw
  · rw [← hl]
    exact isClosed_closedBall.mem_of_mapClusterPt (mapClusterPt_leftLim _ _)
      (Eventually.of_forall inside)
  · rw [← hr]
    exact inside _

/-- Apply the atomic pressure estimate with the same constants for all
rows and all choices of the periodic seam. -/
theorem exists_pressure (h : p.Represents run t start B δ)
    (per : Function.Periodic (run.profile t) 1)
    (hd : Function.Injective (fun i => ((p.front i).x : Circle)))
    (z : ℝ) (inside : ∀ x, run.profile t x ∈ closedBall base b.radius)
    (waves : ∀ i, Identified m (p.family i) (p.front i))
    (cap : ∀ i, (p.front i).sound ≤ M * H)
    (hB : B ≤ C) (hKC : b.K ≤ C) (hDC : b.D * M^2 ≤ C)
    (err : δ ≤ ε) (errA : m.M * δ ≤ ε) :
    ∃ d : Density, Pressure (d.slice (run.profile t) z) (p.lift z)
      (localPotential m.F base b.radius) C H ε :=
  h.exists_pressure per hd z b.positive.le inside b.hK b.lip (hM m) b.bound b.hD
    (b.row h per hd inside waves) cap hB hKC hDC err errA

end Box
end FrozenFront

/-- Choose one chart for both the front tracking and exact BV estimates. -/
def GasSolver.frozenBox {G : Gas} {base : State} (m : GasSolver G base) : FrozenFront.Box m :=
  (FrozenFront.exists_box m).some

end PeriodicEuler
end
end
