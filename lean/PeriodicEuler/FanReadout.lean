-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ResolvedPath
public import PeriodicEuler.LocalFans
public import PeriodicEuler.CommonBox
public import PeriodicEuler.LaunchSpeeds

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PeriodicEuler
namespace FanReadout

open FrontConvergence RunInput PrefixLink.CrossingGeometry
open scoped Classical
set_option autoImplicit false

open Localize
open LaunchSpeeds (characteristic)
open EntropyProduction (RankineHugoniot)

variable {G : Gas} {base l r : State} {L : LineSolver G base} {models : LineFans L}
  {m : GasSolver G base} {b : FrozenFront.Box m}
  {ρ R H c C δ ε v σ s : ℝ}

/-- The additional line input for the *same* isolated solver at every pair.
The first two conditions on the profiles are uniform, including pairs
left over by a simplified solver. At a single rarefaction we only need
the exterior states. All widths and strength estimates are proved below. -/
structure Standard (models : LineFans L) (ρ R H : ℝ) : Prop where
  positive : 0 < ρ
  small : ρ ≤ L.smallRadius
  nonneg : 0 ≤ H
  cone : ∀ l ∈ closedBall base ρ, ∀ r ∈ closedBall base ρ,
    (∀ z, z < -R → models.fan l r z = l) ∧ (∀ z, R < z → models.fan l r z = r)
  height : ∀ l ∈ closedBall base ρ, ∀ r ∈ closedBall base ρ,
    ∀ z, dist l (models.fan l r z) ≤ H * dist l r
  shock : ∀ l ∈ closedBall base ρ, ∀ r ∈ closedBall base ρ, ∀ s,
    velocity r < velocity l → RankineHugoniot G l r s → models.fan l r = jump l r s
  contact : ∀ l ∈ closedBall base ρ, ∀ r ∈ closedBall base ρ,
    velocity l = velocity r → pressure l = pressure r → models.fan l r = jump l r 0
  rare : ∀ l ∈ closedBall base ρ, ∀ r ∈ closedBall base ρ, ∀ a : Family,
    velocity l < velocity r → entropy r = entropy l →
    (let I := ∫ p in pressure l..pressure r, (G.soundSpeed (velocity base,p,entropy l))⁻¹
     (a = .slow ∧ pressure r < pressure l ∧ I = -(velocity r - velocity l)) ∨
     (a = .fast ∧ pressure l < pressure r ∧ I = velocity r - velocity l)) →
    (∀ z, z < characteristic G a l → models.fan l r z = l) ∧
    (∀ z, characteristic G a r < z → models.fan l r z = r)

/-- The shock speed is the physical secant. Only the travelling step
uses the adjusted speed. -/
def physical (models : LineFans L) (f : LaunchSpeeds.Front) (v : ℝ) : Front where
  x := f.x
  left := f.left
  right := f.right
  speed := v
  fan := models.fan f.left f.right
  kind := if f.wave.1 = .contact then .contact
    else if f.wave.2 < 0 then .shock f.wave.2 (f.nominal G)
    else .rare f.wave.2 (characteristic G f.wave.1 f.left) (characteristic G f.wave.1 f.right)

def family (f : LaunchSpeeds.Front) : Bool :=
  match f.wave.1 with
  | .fast => true
  | _ => false

/-- Cover both the line cone and the prescribed speed of the error front. -/
def extra (models : LineFans L) (R x : ℝ) (l r : State) (c : ℝ) : Front where
  x := x
  left := l
  right := r
  speed := c
  fan := models.fan l r
  kind := .nonphysical (-(max R |c|)) (max R |c|)

/-- Uniform bounds for the comparison, pressure and flight records. -/
structure Certified (models : LineFans L) (w : Bool) (q : Front) (C ε : ℝ) : Prop where
  valid : q.Valid C ε
  law : JumpLaw q C
  physical : PhysicalFront G base w q
  fan : q.fan = models.fan q.left q.right
  speed : |q.speed| ≤ C

/-- The coefficient is independent of all front strengths and tolerances.
Here c is the fixed speed used for all nonphysical jumps. -/
def bound (b : FrozenFront.Box m) (R H c : ℝ) : ℝ :=
  max (max m.J m.D) (max (m.J^2 * b.K * m.J)
    (max ((H+1) * m.J) (2 * max R |c|)))

theorem one_le_bound (b : FrozenFront.Box m) (R H c : ℝ) : 1 ≤ bound b R H c :=
  m.one.trans ((le_max_left _ _).trans (le_max_left _ _))

theorem Standard.radius_pos (std : Standard models ρ R H) (b : FrozenFront.Box m) :
    0 < min ρ b.radius := lt_min std.positive b.positive

theorem Standard.height_both (std : Standard models ρ R H)
    (hl : l ∈ closedBall base ρ) (hr : r ∈ closedBall base ρ)
    (z : ℝ) (h : (H+1) * dist l r ≤ C) :
    dist l (models.fan l r z) ≤ C ∧ dist r (models.fan l r z) ≤ C := by
  have hd := std.height _ hl _ hr z
  rw [add_mul,one_mul] at h
  refine ⟨hd.trans ((le_add_of_nonneg_right dist_nonneg).trans h),?_⟩
  apply (dist_triangle _ l _).trans
  rw [dist_comm r l,add_comm]
  exact (add_le_add_left hd _).trans h

theorem Standard.extra (std : Standard models ρ R H)
    (hl : l ∈ closedBall base ρ) (hr : r ∈ closedBall base ρ)
    (hc : 2 * max R |c| ≤ C) (hH : H+1 ≤ C) (x ε : ℝ) (w : Bool) :
    Certified models w (extra models R x l r c) C ε := by
  have hv := (le_max_right R |c|)
  obtain ⟨before,after⟩ := std.cone _ hl _ hr
  refine ⟨⟨abs_le.mp hv,by simpa only [sub_neg_eq_add,two_mul] using hc,?_,?_,?_⟩,
    trivial,trivial,rfl,hv.trans (by linarith only [hc,hv,abs_nonneg c])⟩
  · exact fun z hz => before z (hz.trans_le (neg_le_neg (le_max_left _ _)))
  · exact fun z hz => after z ((le_max_left _ _).trans_lt hz)
  · exact fun z _ => std.height_both hl hr z (mul_le_mul_of_nonneg_right hH dist_nonneg)

private theorem coord_dist (h : velocity r - velocity l = σ)
    (hJ : 1 ≤ C) (hp : |pressure r - pressure l| ≤ C * |σ|)
    (he : |entropy r - entropy l| ≤ C * |σ|) : dist l r ≤ C * |σ| := by
  rw [dist_comm,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  refine max_le ?_ (max_le hp he)
  change |velocity r - velocity l| ≤ _
  rw [h]
  exact le_mul_of_one_le_left (abs_nonneg _) hJ

/-- Classification fixes the other two strengths to zero, so the
one-wave entropy cost has exactly the solver's cubic coefficient. -/
theorem shock_bounds (b : FrozenFront.Box m)
    (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius)
    (hn : σ < 0) (hσ : velocity r - velocity l = σ) (rh : RankineHugoniot G l r s) :
    dist l r ≤ max m.J m.D * |σ| ∧ |entropy r - entropy l| ≤ m.D * |σ|^3 := by
  have drop := sub_neg.mp (hσ.trans_lt hn)
  have hz := m.estimates.solver.z _ (b.subset hl) _ (b.subset hr)
  have hw := m.estimates.solver.w _ (b.subset hl) _ (b.subset hr)
  have hp := m.estimates.solver.pressure _ (b.subset hl) _ (b.subset hr)
  have est : |pressure r - pressure l| ≤ m.J * |σ| ∧
      |entropy r - entropy l| ≤ m.D * |σ|^3 := by
    cases m.estimates.classify _ (b.subset hl) _ (b.subset hr) _ rh drop.le with
    | zero same => exact (drop.ne (congrArg velocity same.symm)).elim
    | contact _ eq => exact (drop.ne eq).elim
    | z _ _ α k β =>
      rw [α,hσ] at hz hp
      rw [β] at hw hp
      have same := hw.rare le_rfl
      have eq : entropy r - entropy l = m.F.sz l r := by
        unfold RiemannSolver.k at k
        unfold RiemannSolver.sw at same
        unfold RiemannSolver.sz
        rw [sub_eq_zero.mp same,sub_eq_zero.mp k]
      exact ⟨by simpa using hp,eq.symm ▸ hz.shock hn⟩
    | w _ _ α k β =>
      rw [β,hσ] at hw hp
      rw [α] at hz hp
      have same := hz.rare le_rfl
      have eq : entropy r - entropy l = m.F.sw l r := by
        unfold RiemannSolver.k at k
        unfold RiemannSolver.sz at same
        unfold RiemannSolver.sw
        rw [sub_eq_zero.mp k,sub_eq_zero.mp same]
      exact ⟨by simpa using hp,eq.symm ▸ hw.shock hn⟩
  have small : |σ| ≤ 1 := by
    have h : |σ| ≤ 2*b.radius := by
      rw [← hσ,← Real.dist_eq,two_mul]
      exact ((le_max_left _ _ : dist (velocity r) (velocity l) ≤ dist r l).trans
        (dist_triangle_right _ _ base)).trans (add_le_add hr hl)
    exact (b.branch σ h _ hl).small
  refine ⟨coord_dist hσ (m.one.trans (le_max_left _ _))
    (est.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) ?_,est.2⟩
  exact est.2.trans (mul_le_mul (le_max_right _ _)
    (pow_le_of_le_one (abs_nonneg _) small (by decide : 3 ≠ 0))
    (by positivity) (zero_le_one.trans (m.one.trans (le_max_left _ _))))

private theorem lower_integral {J x y : ℝ} {f : ℝ → ℝ}
    (hJ : 0 < J) (lo : ∀ p ∈ uIcc x y, J⁻¹ ≤ f p)
    (hne : (∫ p in x..y, f p) ≠ 0) :
    |y-x| ≤ J * |∫ p in x..y, f p| := by
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero hne
  have step {a b : ℝ} (hab : a ≤ b) (hl : ∀ p ∈ Icc a b, J⁻¹ ≤ f p)
      (hint : IntervalIntegrable f volume a b) : |b-a| ≤ J * |∫ p in a..b, f p| := by
    have he := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint hl
    rw [intervalIntegral.integral_const,smul_eq_mul,← div_eq_mul_inv] at he
    rw [abs_of_nonneg (sub_nonneg.mpr hab),mul_comm]
    exact (div_le_iff₀ hJ).mp (he.trans (le_abs_self _))
  rcases le_total x y with h | h
  · rw [uIcc_of_le h] at lo
    exact step h lo hi
  · rw [uIcc_of_ge h] at lo
    rw [abs_sub_comm,intervalIntegral.integral_symm,abs_neg]
    exact step h lo hi.symm

/-- Inverting the isentropic integral only uses the lower bound on
inverse speed along the pressure segment, also for a split wave. -/
theorem rare_dist (m : GasSolver G base)
    (hl : l ∈ closedBall base m.radius) (hr : r ∈ closedBall base m.radius)
    (hs : 0 < σ) (hσ : velocity r - velocity l = σ) (he : entropy r = entropy l)
    (hI : |∫ p in pressure l..pressure r,
      (G.soundSpeed (velocity base,p,entropy l))⁻¹| = |σ|) : dist l r ≤ m.J * |σ| := by
  have hJ := zero_lt_one.trans_le m.one
  refine coord_dist hσ m.one ?_ ?_
  · rw [← hI]
    refine lower_integral hJ ?_ (abs_pos.mp (hI.trans_gt (abs_pos.mpr hs.ne')))
    intro p hp
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at hl hr
    have hmem := (convex_closedBall (pressure base) m.radius).ordConnected.uIcc_subset
      (show pressure l ∈ closedBall (pressure base) m.radius from hl.2.1) hr.2.1 hp
    have inside : (velocity base,p,entropy l) ∈ closedBall base m.radius := by
      rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
      exact max_le ((dist_self _).le.trans m.positive.le) (max_le hmem hl.2.2)
    rw [← m.speed _ inside]
    exact m.estimates.solver.lower _ inside
  · rw [he,sub_self,abs_zero]
    exact mul_nonneg hJ.le (abs_nonneg _)

theorem sound_bounds (m : GasSolver G base) (hl : l ∈ closedBall base m.radius) :
    0 < G.soundSpeed l ∧ G.soundSpeed l ≤ m.J := by
  have h := (m.estimates.regular _ hl).soundSpeed_pos
  refine ⟨h,(inv_le_inv₀ (zero_lt_one.trans_le m.one) h).mp ?_⟩
  rw [← m.speed _ hl]
  exact m.estimates.solver.lower _ hl

/-- Reuse the common pressure chart for the Lipschitz bound on the
characteristic speeds themselves. -/
theorem speed_lip (b : FrozenFront.Box m)
    (hl : l ∈ closedBall base b.radius) (hr : r ∈ closedBall base b.radius) :
    |G.soundSpeed r - G.soundSpeed l| ≤ m.J^2 * b.K * dist l r := by
  have h := b.lip _ hl _ hr
  rw [m.speed _ (b.subset hl),m.speed _ (b.subset hr)] at h
  obtain ⟨pl,ul⟩ := sound_bounds m (b.subset hl)
  obtain ⟨pr,ur⟩ := sound_bounds m (b.subset hr)
  have eq : G.soundSpeed r - G.soundSpeed l = G.soundSpeed l * G.soundSpeed r *
      ((G.soundSpeed l)⁻¹ - (G.soundSpeed r)⁻¹) := by
    field_simp
  rw [eq,abs_mul,abs_of_pos (mul_pos pl pr),sq,mul_assoc (m.J * m.J)]
  exact mul_le_mul (mul_le_mul ul ur pr.le (pl.le.trans ul)) h (abs_nonneg _) (mul_self_nonneg _)

variable {f : LaunchSpeeds.Front}

theorem speed_floor_pos (m : GasSolver G base) : 0 < m.M⁻¹ := by
  have hb := mem_closedBall_self (x := base) m.positive.le
  have h := m.estimates.solver.upper _ hb
  rw [m.speed _ hb] at h
  exact inv_pos.mpr ((inv_pos.mpr (sound_bounds m hb).1).trans_le h)

theorem sound_floor (m : GasSolver G base) (hl : l ∈ closedBall base m.radius) :
    m.M⁻¹ ≤ G.soundSpeed l := by
  have h := m.estimates.solver.upper _ hl
  rw [m.speed _ hl] at h
  simpa only [inv_inv] using
    (inv_le_inv₀ (inv_pos.mp (speed_floor_pos m)) (inv_pos.mpr (sound_bounds m hl).1)).mpr h

/-- The open characteristic test in a launch gives a uniform positive
speed floor and upper bound, independent of the acoustic strength. -/
theorem adjusted_range (m : GasSolver G base)
    (hl : f.left ∈ closedBall base m.radius) (hr : f.right ∈ closedBall base m.radius)
    (fits : f.Fits G v) :
    match f.wave.1 with
    | .fast => v ∈ Ioo (m.M⁻¹) m.J
    | .slow => v ∈ Ioo (-m.J) (-m.M⁻¹)
    | .contact => v = 0 := by
  have pl := sound_floor m hl
  have pr := sound_floor m hr
  have ul := (sound_bounds m hl).2
  have ur := (sound_bounds m hr).2
  cases ha : f.wave.1 with
  | contact => simpa only [LaunchSpeeds.Front.Fits,ha,ite_true] using fits
  | slow | fast =>
    simp only [LaunchSpeeds.Front.Fits,ha,LaunchSpeeds.Front.interval,characteristic,
      reduceCtorEq,ite_false] at fits
    split at fits <;> obtain ⟨h₁,h₂⟩ := fits <;> constructor <;> linarith

theorem adjusted_speed (m : GasSolver G base)
    (hl : f.left ∈ closedBall base m.radius) (hr : f.right ∈ closedBall base m.radius)
    (fits : f.Fits G v) : |v| ≤ m.J := by
  have h := adjusted_range m hl hr fits
  have hp := speed_floor_pos m
  cases ha : f.wave.1 <;> simp only [ha,mem_Ioo] at h <;>
    rw [abs_le] <;> constructor <;> linarith [m.one]

/-- Read a physical edge at its current lift. A birth piece may use
δ = ε, while continued rarefactions may use the full δ = 2ε. -/
theorem Standard.of_edge (std : Standard models ρ R H)
    (b : FrozenFront.Box m) (room : bound b R H c ≤ C)
    (hl : f.left ∈ closedBall base (min ρ b.radius))
    (hr : f.right ∈ closedBall base (min ρ b.radius))
    (edge : InitialFans.Edge G base δ f.left f.wave f.right) (mesh : δ ≤ 2*ε)
    (fits : f.Fits G v) (adj : |v - f.nominal G| ≤ ε) :
    Certified models (family f) (physical models f v) C ε := by
  simp only [bound,max_le_iff] at room
  obtain ⟨⟨hJ,hD⟩,hw,hh,_⟩ := room
  have left := closedBall_subset_closedBall (min_le_left ρ b.radius) hl
  have right := closedBall_subset_closedBall (min_le_left ρ b.radius) hr
  have bl := closedBall_subset_closedBall (min_le_right ρ b.radius) hl
  have br := closedBall_subset_closedBall (min_le_right ρ b.radius) hr
  have hv := (adjusted_speed m (b.subset bl) (b.subset br) fits).trans hJ
  obtain ⟨x,l,r,a,d⟩ := f
  change InitialFans.Edge G base δ l (a,d) r at edge
  cases edge with
  | shock drop hσ sign rh =>
    have hu := sub_neg.mp (hσ.trans_lt drop)
    have eq := ShockSpeed.actual_eq rh hu.ne
    obtain ⟨hd,he⟩ := shock_bounds b bl br drop hσ rh
    have hd' := hd.trans (mul_le_mul_of_nonneg_right (max_le hJ hD) (abs_nonneg _))
    have he' := he.trans (mul_le_mul_of_nonneg_right hD (by positivity))
    have fan := std.shock l left r right _ hu rh
    have ha : a ≠ .contact := by
      rcases sign with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
    simp only [LaunchSpeeds.Front.nominal,ha,ite_false,drop,ite_true,eq] at adj
    refine ⟨?_,?_,?_,rfl,hv⟩ <;>
      simp only [physical,Front.Valid,JumpLaw,PhysicalFront,LaunchSpeeds.Front.nominal,
        ha,ite_false,drop,ite_true,eq,true_and]
    · exact ⟨adj,hd',fan⟩
    · exact he'
    · refine ⟨hσ,?_,rh⟩
      rcases sign with ⟨rfl,neg,_⟩ | ⟨rfl,pos,_⟩
      · exact neg
      · exact pos
  | rare rise size hσ he law =>
    have hu := sub_pos.mp (hσ.trans_gt rise)
    obtain ⟨before,after⟩ := std.rare l left r right a hu he (by rw [hσ]; exact law)
    have hd := rare_dist m (b.subset bl) (b.subset br) rise hσ he (by
      rcases law with ⟨_,_,hi⟩ | ⟨_,_,hi⟩ <;> simp only [hi,abs_neg])
    have height : (H+1) * dist l r ≤ C * |d| := by
      apply (mul_le_mul_of_nonneg_left hd (add_nonneg std.nonneg zero_le_one)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    have width : |G.soundSpeed r - G.soundSpeed l| ≤ C * |d| := by
      apply (speed_lip b bl br).trans
      apply (mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg _) b.hK)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    have hd' := hd.trans (mul_le_mul_of_nonneg_right hJ (abs_nonneg _))
    have piece : |d| ≤ 2*ε := (abs_of_pos rise).trans_le (size.trans mesh)
    have fan : Fan l r (models.fan l r) (characteristic G a l)
        (characteristic G a r) (C * |d|) :=
      ⟨before,after,fun z _ => std.height_both left right z height⟩
    have ha : a ≠ .contact := by
      rcases law with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
    simp only [LaunchSpeeds.Front.nominal,LaunchSpeeds.Front.Fits,
      LaunchSpeeds.Front.interval,ha,ite_false,rise.not_gt] at adj fits
    refine ⟨?_,?_,?_,rfl,hv⟩ <;>
      simp only [physical,Front.Valid,JumpLaw,PhysicalFront,ha,ite_false,rise.not_gt]
    · refine ⟨adj,hd',fits.1.le.trans fits.2.le,?_,piece,fan⟩
      rcases law with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · simp only [characteristic]
        linarith only [(abs_le.mp width).1]
      · exact (abs_le.mp width).2
    · exact he
    · refine ⟨rise.le,hσ,?_⟩
      rcases law with ⟨rfl,_,hi⟩ | ⟨rfl,_,hi⟩ <;> exact hi
  | stationary _ u p =>
    simp only [LaunchSpeeds.Front.Fits,ite_true] at fits
    refine ⟨?_,?_,?_,rfl,hv⟩ <;>
      simp only [physical,Front.Valid,JumpLaw,PhysicalFront,ite_true]
    · exact ⟨fits,std.contact _ left _ right u p⟩
    · exact ⟨u.symm,p.symm⟩

/-- The comparison row uses exactly the acoustic strengths of the
launch. Neither contacts nor error fronts contribute acoustic mass. -/
@[simp] theorem physical_strength :
    strength (physical models f v) = if f.wave.1 = .contact then 0 else f.wave.2 := by
  unfold physical strength
  split_ifs <;> rfl

@[simp] theorem physical_sound :
    (physical models f v).sound = if f.wave.1 = .contact then 0 else |f.wave.2| := by
  rw [sound_eq,physical_strength]
  split <;> simp

@[simp] theorem physical_extra : (physical models f v).extra = 0 := by
  unfold physical Front.extra
  split_ifs <;> rfl

theorem physical_stationary (edge : InitialFans.Edge G base δ f.left f.wave f.right) :
    Drift.stationary (physical models f v) = if f.wave.1 = .contact then f.wave.2 else 0 := by
  obtain ⟨x,l,r,a,d⟩ := f
  change InitialFans.Edge G base δ l (a,d) r at edge
  cases edge with
  | shock drop _ sign =>
    rcases sign with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Drift.stationary,physical,drop]
  | rare rise _ _ _ law =>
    rcases law with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Drift.stationary,physical,rise.not_gt]
  | stationary _ _ _ h => simpa [Drift.stationary,physical] using h

theorem physical_contact (edge : InitialFans.Edge G base δ f.left f.wave f.right) :
    contact (physical models f v) = if f.wave.1 = .contact then |f.wave.2| else 0 := by
  have eq (q : Front) : contact q = |Drift.stationary q| := by
    unfold contact Drift.stationary
    cases q.kind <;> simp
  rw [eq,physical_stationary edge]
  split <;> simp

theorem physical_weight (w : Bool) :
    (if family f = w then strength (physical models f v) else 0) =
      if f.wave.1 = (if w then Family.fast else Family.slow) then f.wave.2 else 0 := by
  cases w <;> cases ha : f.wave.1 <;> simp [family,ha]

@[simp] theorem extra_strength (x : ℝ) : strength (extra models R x l r c) = 0 := rfl
@[simp] theorem extra_sound (x : ℝ) : (extra models R x l r c).sound = 0 := rfl
@[simp] theorem extra_contact (x : ℝ) : contact (extra models R x l r c) = 0 := rfl
@[simp] theorem extra_stationary (x : ℝ) : Drift.stationary (extra models R x l r c) = 0 := rfl
@[simp] theorem extra_size (x : ℝ) : (extra models R x l r c).extra = dist l r := rfl

/-- Provenance of a front in a mixed row. The family index can be
chosen freely for an error front. All such fronts travel at c. -/
inductive Source (models : LineFans L) (R c ε : ℝ) : Bool → Front → Prop
  | wave {f : LaunchSpeeds.Front} {δ v : ℝ}
      (edge : InitialFans.Edge G base δ f.left f.wave f.right)
      (mesh : δ ≤ 2*ε) (fits : f.Fits G v) (adj : |v - f.nominal G| ≤ ε) :
      Source models R c ε (family f) (physical models f v)
  | residual (w : Bool) (x : ℝ) (l r : State) :
      Source models R c ε w (extra models R x l r c)

variable {w : Bool} {q : Front}

theorem Source.fan (src : Source models R c ε w q) :
    q.fan = models.fan q.left q.right := by
  cases src <;> rfl

/-- Relifting or advancing the position leaves all local data unchanged. -/
theorem Source.move (src : Source models R c ε w q) (x : ℝ) :
    Source models R c ε w {q with x := x} := by
  cases src with
  | @wave f δ v e h fits adj => exact .wave (f := {f with x := x}) e h fits adj
  | residual => exact .residual _ _ _ _

theorem Source.mono (src : Source models R c δ w q) (le : δ ≤ ε) :
    Source models R c ε w q := by
  cases src with
  | wave e mesh fits adj =>
    exact .wave e (mesh.trans (mul_le_mul_of_nonneg_left le (by norm_num))) fits (adj.trans le)
  | residual => exact .residual _ _ _ _

theorem Standard.certify (std : Standard models ρ R H)
    (b : FrozenFront.Box m) (room : bound b R H c ≤ C)
    (hl : q.left ∈ closedBall base (min ρ b.radius))
    (hr : q.right ∈ closedBall base (min ρ b.radius))
    (src : Source models R c ε w q) : Certified models w q C ε := by
  cases src with
  | wave edge mesh fits adj => exact std.of_edge b room hl hr edge mesh fits adj
  | residual w x l r =>
    simp only [bound,max_le_iff] at room
    exact std.extra (closedBall_subset_closedBall (min_le_left _ _) hl)
      (closedBall_subset_closedBall (min_le_left _ _) hr) room.2.2.2
      ((le_mul_of_one_le_right (add_nonneg std.nonneg zero_le_one) m.one).trans room.2.2.1)
      x ε w

variable {fs : List LaunchSpeeds.Front} {V : ℕ → ℝ} {Ω : Set State}
  {J η : ℝ} {i : ℕ}

/-- Read one chosen label, retaining the speed selected by the tracker. -/
theorem Source.of_launch (path : LaunchSpeeds.Path G base Ω δ l fs r)
    (a : LaunchSpeeds.Launch G fs J c η V)
    (hi : i ∈ (LaunchSpeeds.scene G fs).labels) (mesh : δ ≤ 2*ε) (le : η ≤ ε) :
    Source models R c ε (family (LaunchSpeeds.entry fs i))
      (physical models (LaunchSpeeds.entry fs i) (V i)) :=
  .wave (path.member (LaunchSpeeds.entry_mem hi)).2.2 mesh (a.fits _ hi)
    ((a.adjustment.small _ hi).le.trans le)

theorem Standard.of_launch (std : Standard models ρ R H)
    (b : FrozenFront.Box m) (room : bound b R H c ≤ C)
    (sub : Ω ⊆ closedBall base (min ρ b.radius))
    (path : LaunchSpeeds.Path G base Ω δ l fs r)
    (a : LaunchSpeeds.Launch G fs J c η V)
    (hi : i ∈ (LaunchSpeeds.scene G fs).labels) (mesh : δ ≤ 2*ε) (le : η ≤ ε) :
    Certified models (family (LaunchSpeeds.entry fs i))
      (physical models (LaunchSpeeds.entry fs i) (V i)) C ε := by
  obtain ⟨hl,hr,_⟩ := path.member (LaunchSpeeds.entry_mem hi)
  exact std.certify b room (sub hl) (sub hr) (.of_launch path a hi mesh le)

/-- Per-copy comparison against the very same two-state line model. -/
theorem Certified.cost (h : Certified models w q C ε) (hc : 0 ≤ C) (he : 0 ≤ ε)
    {τ : ℝ} (ht : 0 < τ) (j : ℤ) :
    Cost (q.stepAt j τ) (ray (models.fan q.left q.right) (q.x+j) τ)
      (τ * ((C + 2*C^2) * ε * q.sound + C^2 * q.extra)) := by
  rw [← h.fan]
  exact q.cost h.valid hc he ht j

theorem Certified.jump (h : Certified models w q C ε) :
    dist q.left q.right ≤ C * q.sound + contact q + q.extra := by
  have hv := h.valid
  have law := h.law
  cases hk : q.kind <;>
    simp only [Front.Valid,JumpLaw,Front.sound,contact,Front.extra,hk,
      mul_zero,add_zero,zero_add] at hv law ⊢
  · exact hv.2.1
  · exact hv.2.1
  · obtain ⟨hu,hp⟩ := law
    rw [dist_comm,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |velocity q.right - velocity q.left|
      (max |pressure q.right - pressure q.left| |entropy q.right - entropy q.left|) ≤ _
    simp [hu,hp]
  · exact le_rfl

/-- The geometric and counting facts needed from the execution. At tied
positions the trace telescopes through all the intermediate states. -/
structure RowData (models : LineFans L) (Ω : Set State) (R c ε : ℝ)
    (run : OneStep.Run) (t : ℝ) (p : Row) : Prop where
  source : ∀ i, Source models R c ε (p.family i) (p.front i)
  states : ∀ i, (p.front i).left ∈ Ω ∧ (p.front i).right ∈ Ω
  lifts : ∀ i, (p.front i).x ∈ Ico (start L) (start L + 1)
  sound : ∑ i, (p.front i).sound = run.sound t
  contacts : ∑ i, contact (p.front i) = run.contacts t
  extra : ∑ i, (p.front i).extra ≤ ε
  trace : ∀ (g : State → ℝ) x, x ∈ Icc (0 : ℝ) 1 →
    g (run.profile t x) = g (run.profile t 0) + EntropyStep.Jump.trace (p.jumps g) x

variable {run : OneStep.Run} {t : ℝ} {p : Row}

namespace RowData

variable (d : RowData models Ω R c δ run t p)
include d

theorem certify (std : Standard models ρ R H) (b : FrozenFront.Box m)
    (room : bound b R H c ≤ C) (sub : Ω ⊆ closedBall base (min ρ b.radius))
    (i : Fin p.m) : Certified models (p.family i) (p.front i) C δ :=
  std.certify b room (sub (d.states i).1) (sub (d.states i).2) (d.source i)

theorem represents (std : Standard models ρ R H) (b : FrozenFront.Box m)
    (room : bound b R H c ≤ C) (sub : Ω ⊆ closedBall base (min ρ b.radius))
    (le : δ ≤ ε) : p.Represents run t (start L) C ε := by
  have h (i) := std.certify b room (sub (d.states i).1) (sub (d.states i).2)
    ((d.source i).mono le)
  exact ⟨fun i => ⟨d.lifts i,(h i).valid⟩,fun i => (h i).law,
    d.sound,d.contacts,d.extra.trans le,d.trace⟩

private theorem trace_sum (g : State → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    g (run.profile t x) = g (run.profile t 0) + ∑ i,
      if periodLift ((p.front i).x : Circle) ≤ x then
        g (p.front i).right - g (p.front i).left else 0 := by
  simpa only [EntropyStep.Jump.trace,Row.jumps,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply] using d.trace g x hx

/-- One anchor suffices, also in the empty row. -/
theorem inside (per : Function.Periodic (run.profile t) 1) (anchor : run.profile t 0 ∈ Ω)
    (x : ℝ) : run.profile t x ∈ Ω := by
  let g : State → ℝ := fun y => if y ∈ Ω then 0 else 1
  have hx : x - (⌊x⌋ : ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
  have eq := d.trace_sum g hx
  rw [show run.profile t (x - (⌊x⌋ : ℝ)) = run.profile t x by
    simpa only [mul_one] using per.sub_int_mul_eq (x := x) ⌊x⌋] at eq
  by_contra bad
  have zero : ∀ i, g (p.front i).right - g (p.front i).left = 0 := fun i => by
    simp [g,(d.states i).1,(d.states i).2]
  simp only [zero,ite_self,Finset.sum_const_zero,add_zero] at eq
  simp [g,bad,anchor] at eq

/-- The trace is a right-continuous step function, even at a seam. -/
theorem right (per : Function.Periodic (run.profile t) 1) (x : ℝ) :
    ContinuousWithinAt (run.profile t) (Ici x) x := by
  let k := (⌊x⌋ : ℝ)
  have lo : 0 ≤ x-k := sub_nonneg.mpr (Int.floor_le _)
  have hi : x < k+1 := Int.lt_floor_add_one _
  have shift (y : ℝ) : run.profile t (y-k) = run.profile t y := by
    simpa only [mul_one] using per.sub_int_mul_eq (x := y) ⌊x⌋
  let u := fun i => periodLift ((p.front i).x : Circle)
  have sides : ∀ᶠ y in 𝓝[≥] x, ∀ i, u i ≤ y-k ↔ u i ≤ x-k := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : u i ≤ x-k
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact iff_of_true (h.trans (sub_le_sub_right (show x ≤ y from hy) k)) h
    · have hx : x < u i + k := sub_lt_iff_lt_add.mp (not_le.mp h)
      filter_upwards [Ico_mem_nhdsGE_of_mem (show x ∈ Ico x (u i+k) from ⟨le_rfl,hx⟩)]
        with y hy
      exact iff_of_false (sub_lt_iff_lt_add.mpr hy.2).not_ge h
  rw [ContinuousWithinAt]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [sides,Ico_mem_nhdsGE_of_mem (show x ∈ Ico x (k+1) from ⟨le_rfl,hi⟩)]
    with y hy hy'
  let g := fun z => dist (run.profile t x) z
  have hx := d.trace_sum g (show x-k ∈ Icc (0:ℝ) 1 from
    ⟨lo,(sub_lt_iff_lt_add'.mpr hi).le⟩)
  have hz := d.trace_sum g (show y-k ∈ Icc (0:ℝ) 1 from
    ⟨lo.trans (sub_le_sub_right hy'.1 k),(sub_lt_iff_lt_add'.mpr hy'.2).le⟩)
  rw [shift] at hx hz
  have eq : g (run.profile t x) = g (run.profile t y) := by
    rw [hx,hz]
    congr 1
    exact Finset.sum_congr rfl fun i _ => if_congr (hy i).symm rfl rfl
  exact dist_eq_zero.mp ((dist_self _).symm.trans eq).symm

/-- The state variation is bounded by the sum of the actual jump
distances. Use the distance from the initial value of each partition
interval as the scalar test, with no loss for the three coordinates. -/
theorem variation : VarLe (run.profile t) (∑ i, dist (p.front i).left (p.front i).right) := by
  let cost := fun i => dist (p.front i).left (p.front i).right
  let u := fun i => periodLift ((p.front i).x : Circle)
  let spent := fun x => ∑ i, if u i ≤ x then cost i else 0
  have step {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
      dist (run.profile t y) (run.profile t x) ≤ spent y - spent x := by
    let g := fun z => dist z (run.profile t x)
    have eq : dist (run.profile t y) (run.profile t x) =
        g (run.profile t y) - g (run.profile t x) := by simp [g]
    rw [eq,d.trace_sum g hy,d.trace_sum g hx,add_sub_add_left_eq_sub]
    unfold spent
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases a : u i ≤ x
    · simp only [show periodLift ((p.front i).x : Circle) = u i from rfl,
        a,a.trans h,ite_true,sub_self,le_refl]
    by_cases z : u i ≤ y
    · simp only [show periodLift ((p.front i).x : Circle) = u i from rfl,
        a,z,ite_false,ite_true,sub_zero]
      unfold g cost
      rw [dist_comm (p.front i).left (p.front i).right,sub_le_iff_le_add]
      exact dist_triangle (p.front i).right (p.front i).left (run.profile t x)
    · simp only [show periodLift ((p.front i).x : Circle) = u i from rfl,
        a,z,ite_false,sub_self,le_refl]
  refine ⟨Finset.sum_nonneg fun _ _ => dist_nonneg,?_⟩
  apply iSup_le
  rintro ⟨n,f,hf,mem⟩
  have inc (i : ℕ) := step (mem i) (mem (i+1)) (hf (Nat.le_succ i))
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (spent (f (i+1)) - spent (f i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (inc i)
    _ = ENNReal.ofReal (spent (f n) - spent (f 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg.trans (inc i)),
        Finset.sum_range_sub (fun i => spent (f i))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (sub_le_self _ (Finset.sum_nonneg fun i _ => ?_)).trans
        (Finset.sum_le_sum fun i _ => ?_) <;>
        split <;> first | exact le_rfl | exact dist_nonneg

theorem state_bound (std : Standard models ρ R H) (b : FrozenFront.Box m)
    (room : bound b R H c ≤ C) (sub : Ω ⊆ closedBall base (min ρ b.radius)) :
    VarLe (run.profile t) (C * run.sound t + run.contacts t + δ) := by
  apply d.variation.weaken
  refine (Finset.sum_le_sum fun i _ => (d.certify std b room sub i).jump).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,d.sound,d.contacts]
  exact add_le_add le_rfl d.extra

theorem small (std : Standard models ρ R H) (b : FrozenFront.Box m)
    (room : bound b R H c ≤ C) (sub : Ω ⊆ closedBall base (min ρ b.radius))
    (per : Function.Periodic (run.profile t) 1) (anchor : run.profile t 0 ∈ Ω)
    (cap : C * run.sound t + run.contacts t + δ ≤ L.smallRadius) :
    Small base (run.profile t) L.smallRadius := by
  have hv := (d.state_bound std b room sub).weaken cap
  refine ⟨⟨per,d.right per,(hv.2.trans_lt ENNReal.ofReal_lt_top).ne⟩,?_,hv⟩
  exact fun x => (mem_closedBall.mp (sub (d.inside per anchor x))).trans
    ((min_le_left _ _).trans std.small)

/-- The pressure comparison uses the actual tolerance δ. The larger
envelope ε can also absorb the inverse-speed multiplier. -/
theorem reading (std : Standard models ρ R H) (b : FrozenFront.Box m)
    (room : bound b R H c ≤ C) (sub : Ω ⊆ closedBall base (min ρ b.radius))
    (per : Function.Periodic (run.profile t) 1) (anchor : run.profile t 0 ∈ Ω)
    (distinct : Function.Injective (fun i => ((p.front i).x : Circle)))
    (le : δ ≤ ε) (inv : m.M * δ ≤ ε) :
    RowReading b.chart run p t (start L) C ε := by
  have box : Ω ⊆ closedBall base b.measured.radius :=
    sub.trans (closedBall_subset_closedBall (min_le_right ρ b.radius))
  exact ⟨fun x => box (d.inside per anchor x),distinct,
    fun i => ⟨box (d.states i).1,box (d.states i).2⟩,
    fun i => (d.certify std b room sub i).physical,
    δ,le,inv,d.represents std b room sub le_rfl⟩

end RowData

/-- Construct the comparison path from the mixed rows. The only local
motion input off the events is the geometry of the gaps. The line fan
identity follows from the source at each label, including error fronts. -/
def Standard.resolved (std : Standard models ρ R H)
    (b : FrozenFront.Box m) (room : bound b R H c ≤ C)
    (sub : Ω ⊆ closedBall base (min ρ b.radius)) {rows : ℝ → Row}
    (data : ∀ t ∈ Icc s (s+1), RowData models Ω R c δ run t (rows t))
    (le : δ ≤ ε)
    (per : ∀ t ∈ Icc s (s+1), Function.Periodic (run.profile t) 1)
    (anchor : ∀ t ∈ Icc s (s+1), run.profile t 0 ∈ Ω)
    (cap : ∀ t ∈ Icc s (s+1), C * run.sound t + run.contacts t + δ ≤ L.smallRadius)
    (history : FlightHistory.History run rows C s (s+1)) (events : Finset ℝ)
    (ordinary : ∀ t ∈ Ioo s (s+1), t ∉ events →
      LocalFans.Ordinary (rows t) (fun h => run.profile (t+h))) :
    ResolvedPath L models run rows s C ε where
  rows t ht := (data t ht).represents std b room sub le
  small τ hτ := by
    have ht : s+τ ∈ Icc s (s+1) :=
      ⟨le_add_of_nonneg_right hτ.1,add_le_add_right hτ.2 _⟩
    exact (data _ ht).small std b room sub (per _ ht) (anchor _ ht) (cap _ ht)
  history := history
  events := events
  physical t ht ne := ⟨ordinary t ht ne,
    fun i => ((data t (Ioo_subset_Icc_self ht)).source i).fan⟩

/-- Keep the affine position modulo one and take its representative
in the first half-open period of the comparison window. -/
def advance (L : LineSolver G base) (q : Front) (h : ℝ) : Front :=
  {q with x := AddCircle.equivIco (1 : ℝ) (start L) ((q.x + q.speed*h : ℝ) : Circle)}

theorem advance_mem (L : LineSolver G base) (q : Front) (h : ℝ) :
    (advance L q h).x ∈ Ico (start L) (start L + 1) :=
  (AddCircle.equivIco (1 : ℝ) (start L) ((q.x + q.speed*h : ℝ) : Circle)).property

theorem advance_coe (L : LineSolver G base) (q : Front) (h : ℝ) :
    ((advance L q h).x : Circle) = ((q.x + q.speed*h : ℝ) : Circle) :=
  AddCircle.coe_equivIco (p := (1:ℝ)) (a := start L) (y := ((q.x + q.speed*h : ℝ) : Circle))

theorem Source.advance (src : Source models R c ε w q) (h : ℝ) :
    Source models R c ε w (advance L q h) := src.move _

/-- A physical flight, indexed by launch labels. The same advance
operation can be applied to residual fronts in a mixed flight. -/
def launchRow (models : LineFans L) (fs : List LaunchSpeeds.Front) (V : ℕ → ℝ)
    (h : ℝ) : Row where
  m := fs.length
  front i := advance L (physical models (LaunchSpeeds.entry fs i.val) (V i.val)) h
  family i := family (LaunchSpeeds.entry fs i.val)

theorem launchRow_coe (h : ℝ) (i : Fin fs.length) :
    (((launchRow models fs V h).front i).x : Circle) =
      ((((LaunchSpeeds.scene G fs).withSpeeds V).track i.val).x h : Circle) :=
  advance_coe L _ h

theorem launchRow_distinct (models : LineFans L)
    (a : LaunchSpeeds.Launch G fs J c η V) {h : ℝ}
    (free : ¬ (((LaunchSpeeds.scene G fs).withSpeeds V).arrivals h).Nonempty) :
    Function.Injective (fun i => (((launchRow models fs V h).front i).x : Circle)) := by
  let F := (LaunchSpeeds.scene G fs).withSpeeds V
  intro i j eq
  have same : ((F.track i.val).x h : Circle) = ((F.track j.val).x h : Circle) :=
    (launchRow_coe (models := models) (V := V) (fs := fs) h i).symm.trans
      (eq.trans (launchRow_coe (models := models) (V := V) (fs := fs) h j))
  have mem (i : Fin fs.length) : i.val ∈ F.labels := Finset.mem_range.mpr i.isLt
  apply Fin.ext
  apply a.adjustment.regular.separated.injective free (mem i) (mem j)
  obtain ⟨k,hk⟩ : ∃ k : ℤ, k • (1:ℝ) = (F.track i.val).x h - (F.track j.val).x h := by
    rw [← AddCircle.coe_eq_zero_iff,AddCircle.coe_sub,same,sub_self]
  rw [zsmul_eq_mul,mul_one] at hk
  exact Int.fract_eq_fract.mpr ⟨k,hk.symm⟩

theorem launchRow_data (models : LineFans L) (R h : ℝ)
    (path : LaunchSpeeds.Path G base Ω δ l fs r)
    (a : LaunchSpeeds.Launch G fs J c η V) (mesh : δ ≤ 2*ε) (le : η ≤ ε) (he : 0 ≤ ε)
    (sound : (∑ i : Fin fs.length, if (LaunchSpeeds.entry fs i.val).wave.1 = .contact
      then 0 else |(LaunchSpeeds.entry fs i.val).wave.2|) = run.sound t)
    (contacts : (∑ i : Fin fs.length, if (LaunchSpeeds.entry fs i.val).wave.1 = .contact
      then |(LaunchSpeeds.entry fs i.val).wave.2| else 0) = run.contacts t)
    (trace : ∀ (g : State → ℝ) x, x ∈ Icc (0 : ℝ) 1 →
      g (run.profile t x) = g (run.profile t 0) +
        EntropyStep.Jump.trace ((launchRow models fs V h).jumps g) x) :
    RowData models Ω R c ε run t (launchRow models fs V h) := by
  have mem (i : Fin fs.length) : i.val ∈ (LaunchSpeeds.scene G fs).labels :=
    Finset.mem_range.mpr i.isLt
  have facts (i : Fin fs.length) := path.member (LaunchSpeeds.entry_mem (mem i))
  refine ⟨fun i => (Source.of_launch (models := models) (R := R) path a (mem i) mesh le).advance h,
    fun i => ⟨(facts i).1,(facts i).2.1⟩,fun i => advance_mem L _ h,?_,?_,?_,trace⟩
  · exact (Finset.sum_congr rfl fun i _ =>
      physical_sound (models := models) (f := LaunchSpeeds.entry fs i.val) (v := V i.val)).trans sound
  · exact (Finset.sum_congr rfl fun i _ =>
      physical_contact (models := models) (f := LaunchSpeeds.entry fs i.val) (v := V i.val)
        (facts i).2.2).trans contacts
  · exact (Finset.sum_eq_zero fun i _ =>
      physical_extra (models := models) (f := LaunchSpeeds.entry fs i.val) (v := V i.val)).trans_le he

end FanReadout
end PeriodicEuler
end
end
