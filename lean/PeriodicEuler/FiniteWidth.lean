-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Width
public import PeriodicEuler.SoundInputs

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

set_option autoImplicit false

/-! Lemma 3.3 in the finite-family construction. The run uses the actual
spatial integral of the strip. Only its traces on the closed time interval
matter, so extensions beyond the two cuts can be chosen independently. -/

namespace Width.Run

variable {x y : ℝ} {D : ℝ → ℝ} (r : Run x y D)

theorem Dstar_eq : r.Dstar = sSup (D '' Icc x y) :=
  r.supD.sSup_eq.symm

theorem Vw_nonneg {t : ℝ} (ht : t ∈ Icc x y) : 0 ≤ r.Vw t :=
  (abs_nonneg _).trans (r.net t ht)

theorem rate_nonneg : 0 ≤ r.rate :=
  div_nonneg (mul_nonneg (by norm_num) r.budget) r.speed.le

theorem kappa_nonneg : 0 ≤ r.κ := add_nonneg r.contact (sq_nonneg _)

/-- A uniform cap on charged strengths and a uniform lower bound on
relative speed give one rate for all the strips. -/
theorem rate_le_of_geometry {B v : ℝ} (hB : r.B ≤ B) (hv : 0 < v) (hs : v ≤ r.v) :
    r.rate ≤ 2 * B / v :=
  (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) r.budget) hv hs).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hv.le)

/-- Increasing the sound cap also increases the coefficient of Vz in the
integrand. The extra term uses the front transit alone. -/
theorem crossing_le {A : ℝ} (ha : r.A ≤ A) :
    (∫ t in x..y, A * r.Vz t + r.Kp t) ≤ r.rate * (r.K + A^2) * r.Dstar := by
  have hz := r.fronts.integral_le r.speed r.D_nonneg r.intZ r.frontMass
  have h := r.crossing
  rw [intervalIntegral.integral_add (r.intZ.const_mul r.A) r.intK,
    intervalIntegral.integral_const_mul] at h
  rw [intervalIntegral.integral_add (r.intZ.const_mul A) r.intK,
    intervalIntegral.integral_const_mul]
  have hΔ := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha)
  have slack := mul_nonneg (mul_nonneg (div_nonneg r.budget r.speed.le) r.D_nonneg)
    (mul_nonneg (sub_nonneg.mpr ha)
      (add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (r.sound.1.trans ha)) r.sound.1))
  unfold rate κ at h
  unfold rate
  simp only [div_eq_mul_inv] at h hΔ slack ⊢
  linarith only [h, hΔ, slack]

/-- The three unsigned masses and the signed strength in this orientation. -/
def waves (t : ℝ) : FiniteStrips.Waves where
  net := r.n t
  mass
    | .w => r.Vw t
    | .z => r.Vz t
    | .contact => r.Kp t

end Width.Run

namespace FiniteStrips

open Decay (Piece)

variable {X : Model} {i : ℕ} {R : Run} {I : Piece} {x y e : ℝ} {D : ℝ → ℝ}

/-- The local constants may be sharper than the common ones. The
crossing budget uses the sound cap of the model, as does its integrand. -/
structure WidthCaps (X : Model) (e : ℝ) {x y : ℝ} {D : ℝ → ℝ}
    (r : Width.Run x y D) : Prop where
  lower : X.c ≤ r.c
  upper : r.C ≤ X.C
  sound : r.A ≤ X.A
  mesh : r.ε ≤ e
  transport : r.rate * (r.K + X.A^2) ≤ X.ρ * X.κ

namespace WidthCaps

variable {r : Width.Run x y D}

theorem of_geometry {B v : ℝ} (hc : X.c ≤ r.c) (hC : r.C ≤ X.C) (ha : r.A ≤ X.A)
    (he : r.ε ≤ e) (hK : r.K + X.A^2 ≤ X.κ) (hB : r.B ≤ B) (hv : 0 < v) (hs : v ≤ r.v)
    (hρ : 2 * B / v ≤ X.ρ) : WidthCaps X e r := by
  have hr := (r.rate_le_of_geometry hB hv hs).trans hρ
  exact ⟨hc, hC, ha, he, mul_le_mul hr hK
    (add_nonneg r.contact (sq_nonneg _)) (r.rate_nonneg.trans hr)⟩

/-- Specialization to the caps of a sound run, including a single good pair. -/
theorem of_tracking (d : Sound.Tracking) (p : Sound.Coefficients) (b k : ℝ) (τ : ℕ → ℝ)
    {B v : ℝ} (hc : p.c ≤ r.c) (hC : r.C ≤ p.C) (ha : r.A ≤ 2 * b) (he : r.ε ≤ e)
    (hK : r.K ≤ 2 * k + b^2) (hB : r.B ≤ B) (hv : 0 < v) (hs : v ≤ r.v)
    (hρ : 2 * B / v ≤ p.rate) : WidthCaps (d.model p b k τ) e r := by
  apply of_geometry hc hC ha he _ hB hv hs hρ
  exact add_le_add hK le_rfl

theorem crossing_budget (h : WidthCaps X e r) :
    r.rate * (r.K + X.A^2) * r.Dstar ≤ X.ρ * X.κ * sSup (D '' Icc x y) := by
  rw [← r.Dstar_eq]
  exact mul_le_mul_of_nonneg_right h.transport r.D_nonneg

theorem square (h : WidthCaps X e r) : r.A^2 ≤ X.A^2 :=
  pow_le_pow_left₀ r.sound.1 h.sound 2

theorem evolution_budget (h : WidthCaps X e r) :
    r.rate * r.κ * r.Dstar ≤ X.ρ * X.κ * sSup (D '' Icc x y) :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.square) r.rate_nonneg)
    r.D_nonneg).trans h.crossing_budget

end WidthCaps

/-- Identification of the coefficient and wave traces on the physical run. -/
structure WidthMatch (R : Run) (I : Piece) {x y : ℝ}
    (r : Width.Run x y (R.D I)) : Prop where
  theta : EqOn (R.theta I) r.theta (Icc x y)
  net : ∀ t ∈ Icc x y, (R.waves I t).net = r.n t
  w : ∀ t ∈ Icc x y, (R.waves I t).mass .w = r.Vw t
  z : ∀ t ∈ Icc x y, (R.waves I t).mass .z = r.Vz t
  contact : ∀ t ∈ Icc x y, (R.waves I t).mass .contact = r.Kp t

open scoped Classical in
/-- Choose the coefficient on all eligible intervals, keeping the wave
observations used for the independent charge calculation. -/
def Run.withWidthTheta (R : Run) {P : Piece → Prop}
    (runs : ∀ I, P I → Width.Run x y (R.D I)) : Run :=
  { R with theta := fun I => if h : P I then (runs I h).theta else R.theta I }

theorem Run.withWidthTheta_eq (R : Run) {P : Piece → Prop}
    (runs : ∀ I, P I → Width.Run x y (R.D I)) (hI : P I) :
    (R.withWidthTheta runs).theta I = (runs I hI).theta := by
  rw [withWidthTheta]
  exact dite_eq_left hI

theorem Run.withWidthTheta_match (R : Run) {P : Piece → Prop}
    (runs : ∀ I, P I → Width.Run x y (R.D I)) (hI : P I)
    (hw : EqOn (R.waves I) (runs I hI).waves (Icc x y)) :
    WidthMatch (R.withWidthTheta runs) I (runs I hI) :=
  ⟨fun t _ => congrFun (R.withWidthTheta_eq runs hI) t,
    fun _ ht => congrArg Waves.net (hw ht),
    fun _ ht => congrArg (fun w : Waves => w.mass .w) (hw ht),
    fun _ ht => congrArg (fun w : Waves => w.mass .z) (hw ht),
    fun _ ht => congrArg (fun w : Waves => w.mass .contact) (hw ht)⟩

open scoped Classical in
/-- Alternatively, take both the observations and the coefficient from
the physical run. Curves, weights, sources and sampling stay fixed. -/
def Run.withWidths (R : Run) {P : Piece → Prop}
    (runs : ∀ I, P I → Width.Run x y (R.D I)) : Run :=
  { R.withWidthTheta runs with
    waves := fun I => if h : P I then (runs I h).waves else R.waves I }

theorem Run.withWidths_match (R : Run) {P : Piece → Prop}
    (runs : ∀ I, P I → Width.Run x y (R.D I)) (hI : P I) :
    WidthMatch (R.withWidths runs) I (runs I hI) := by
  refine ⟨fun t _ => congrFun (R.withWidthTheta_eq runs hI) t, ?_, ?_, ?_, ?_⟩ <;>
    intro t _ <;> simp only [withWidths, dite_eq_left hI, Width.Run.waves]

/-- The separate source estimate (H2) on the strip. -/
def Run.HasCharges (R : Run) (I : Piece) (x y : ℝ) : Prop :=
  ∀ s t, x ≤ s → s < t → t ≤ y →
    |(R.waves I t).net - (R.waves I s).net| ≤ R.source I ∧
      (R.waves I t).mass .w ≤ (R.waves I s).mass .w + R.source I

namespace WidthMatch

section

variable {r : Width.Run x y (R.D I)} (h : WidthMatch R I r)

include h

theorem flux {t : ℝ} (ht : t ∈ Icc x y) :
    R.theta I t * (R.waves I t).net = r.theta t * r.n t := by
  rw [h.theta ht, h.net t ht]

theorem theta_integrable : IntervalIntegrable (R.theta I) volume x y := by
  apply r.theta_integrable.congr_uIoo
  rw [uIoo_of_le r.grid.time]
  exact h.theta.symm.mono Ioo_subset_Icc_self

theorem regular : Sound.RegularStrip R I x y := by
  refine ⟨?_, r.nonneg, r.continuous, ?_, ?_⟩
  · have hx := left_mem_Icc.mpr r.grid.time
    rw [h.z x hx]
    exact r.other x hx
  · apply r.theta_n_integrable.congr_uIoo
    rw [uIoo_of_le r.grid.time]
    exact fun _ ht => (h.flux (Ioo_subset_Icc_self ht)).symm
  · apply r.intW.congr_uIoo
    rw [uIoo_of_le r.grid.time]
    exact fun t ht => (h.w t (Ioo_subset_Icc_self ht)).symm

theorem V_nonneg {t : ℝ} (ht : t ∈ Icc x y) : 0 ≤ (R.waves I t).V := by
  rw [Waves.V, h.w t ht, h.z t ht]
  exact add_nonneg (r.Vw_nonneg ht) (r.other t ht)

/-- Both endpoint costs follow from the physical strengths. A nonempty
time step also recovers the sign of the source from (H2). -/
theorem cost (ht : x < y) (charges : Run.HasCharges R I x y) :
    0 ≤ R.source I ∧ 0 ≤ (R.waves I x).V ∧ 0 ≤ (R.waves I y).V :=
  ⟨(abs_nonneg _).trans (charges x y le_rfl ht le_rfl).1,
    h.V_nonneg (left_mem_Icc.mpr ht.le), h.V_nonneg (right_mem_Icc.mpr ht.le)⟩

theorem theta_mem (caps : WidthCaps X e r) {t : ℝ} (ht : t ∈ Icc x y) :
    R.theta I t ∈ Icc X.c X.C := by
  rw [h.theta ht]
  exact ⟨caps.lower.trans (r.theta_mem t).1, (r.theta_mem t).2.trans caps.upper⟩

theorem differential (caps : WidthCaps X e r) :
    ∀ᵐ t ∂volume.restrict (Icc x y), DifferentiableAt ℝ (R.D I) t ∧
      |deriv (R.D I) t - R.theta I t * (R.waves I t).net| ≤
        X.C * (X.A * (R.waves I t).mass .z + (R.waves I t).mass .contact +
          X.A^2 * (R.waves I t).mass .w + e) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, r.differential] with t ht hd
  refine ⟨hd.1, ?_⟩
  rw [h.flux ht, h.z t ht, h.contact t ht, h.w t ht]
  have hz := r.other t ht
  have hw := r.Vw_nonneg ht
  exact hd.2.trans (mul_le_mul caps.upper
    (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right caps.sound hz) le_rfl)
      (mul_le_mul_of_nonneg_right caps.square hw)) caps.mesh)
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg r.sound.1 hz)
      (r.contacts t ht)) (mul_nonneg (sq_nonneg _) hw)) r.mesh) X.C_nonneg)

theorem crossing (caps : WidthCaps X e r) :
    (∫ t in x..y, X.A * (R.waves I t).mass .z + (R.waves I t).mass .contact) ≤
      X.ρ * X.κ * sSup (R.D I '' Icc x y) := by
  refine le_trans (le_of_eq ?_) ((r.crossing_le caps.sound).trans caps.crossing_budget)
  apply intervalIntegral.integral_congr_Ioo_of_le r.grid.time
  intro t ht
  have hm := Ioo_subset_Icc_self ht
  simp only [h.z t hm, h.contact t hm]

/-- Keep the same coefficient on every subinterval, including those ending
at interaction times. Only the crossing term uses a whole-run budget. -/
theorem change (caps : WidthCaps X e r) {s t : ℝ} (hs : x ≤ s) (hst : s ≤ t) (ht : t ≤ y) :
    |R.D I t - R.D I s - (∫ u in s..t, R.theta I u * (R.waves I u).net)| ≤
      X.C * (X.ρ * X.κ * sSup (R.D I '' Icc x y) +
        (∫ u in s..t, X.A^2 * (R.waves I u).mass .w) + (t - s) * e) := by
  have sub := Icc_subset_Icc hs ht
  have flux_eq : (∫ u in s..t, R.theta I u * (R.waves I u).net) =
      ∫ u in s..t, r.theta u * r.n u :=
    intervalIntegral.integral_congr_Ioo_of_le hst fun _ hu => h.flux (sub (Ioo_subset_Icc_self hu))
  have w_eq : (∫ u in s..t, (R.waves I u).mass .w) = ∫ u in s..t, r.Vw u :=
    intervalIntegral.integral_congr_Ioo_of_le hst fun u hu => h.w u (sub (Ioo_subset_Icc_self hu))
  have hw : 0 ≤ ∫ u in s..t, r.Vw u :=
    intervalIntegral.integral_nonneg hst fun _ hu => r.Vw_nonneg (sub hu)
  have hev := r.evolution hs hst ht
  rw [intervalIntegral.integral_const_mul] at hev
  rw [flux_eq, intervalIntegral.integral_const_mul, w_eq]
  exact hev.trans (mul_le_mul caps.upper
    (add_le_add (add_le_add caps.evolution_budget (mul_le_mul_of_nonneg_right caps.square hw))
      (mul_le_mul_of_nonneg_left caps.mesh (sub_nonneg.mpr hst)))
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg r.rate_nonneg r.kappa_nonneg) r.D_nonneg)
      (mul_nonneg (sq_nonneg _) hw)) (mul_nonneg (sub_nonneg.mpr hst) r.mesh)) X.C_nonneg)

end

/-- Combine (H1) with the independently supplied (H2). -/
theorem bounds {r : Width.Run (X.T i) (X.T (i+1)) (R.D I)} (h : WidthMatch R I r)
    (caps : WidthCaps X e r) (charges : R.HasCharges I (X.T i) (X.T (i+1))) :
    Bounds X i R I e :=
  ⟨charges, fun _ => h.theta_mem caps, h.differential caps, h.crossing caps,
    fun _ _ => h.change caps⟩

end WidthMatch

/-- The two fields of Local and the regularity field of Sound.Geometry
for this mesh. Use one physical witness per eligible terminal interval. -/
theorem Run.width_fields (R : Run) (ht : X.T i < X.T (i+1))
    (physical : ∀ I, Sound.eligible X i I →
      ∃ r : Width.Run (X.T i) (X.T (i+1)) (R.D I), WidthMatch R I r ∧ WidthCaps X e r)
    (charges : ∀ I, Sound.eligible X i I → R.HasCharges I (X.T i) (X.T (i+1))) :
    (∀ I, Short I → Ends (X.good (i+1)) I → Bounds X i R I e) ∧
    (∀ I, Short I → Ends (X.good (i+1)) I →
      0 ≤ R.source I ∧ 0 ≤ (R.waves I (X.T i)).V ∧ 0 ≤ (R.waves I (X.T (i+1))).V) ∧
    (∀ I, Sound.eligible X i I → Sound.RegularStrip R I (X.T i) (X.T (i+1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI hg
    obtain ⟨_, h, caps⟩ := physical I ⟨hI, hg⟩
    exact h.bounds caps (charges I ⟨hI, hg⟩)
  · intro I hI hg
    obtain ⟨_, h, _⟩ := physical I ⟨hI, hg⟩
    exact h.cost ht (charges I ⟨hI, hg⟩)
  · intro I hI
    obtain ⟨_, h, _⟩ := physical I hI
    exact h.regular

end FiniteStrips
end PeriodicEuler
end
end
