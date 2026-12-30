-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace Width

set_option autoImplicit false

/-! Lemma 3.3. All cuts below are times in a single run. At a cut the width
is continuous, but front strengths and the two distance potentials may jump.
We use the interior of each piece for all differential inequalities. -/

variable {s b x y : ℝ}

/-- The spatial integral measuring the strip at one time. -/
def weighted (cMax : ℝ) (speed : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ m in l..r, Real.sqrt (cMax / speed m)

theorem weighted_bounds {cMin cMax l r : ℝ} {speed : ℝ → ℝ}
    (hlr : l ≤ r) (hc : 0 < cMin)
    (hb : ∀ m ∈ Icc l r, speed m ∈ Icc cMin cMax)
    (hi : IntervalIntegrable (fun m => Real.sqrt (cMax / speed m)) volume l r) :
    r - l ≤ weighted cMax speed l r ∧
    weighted cMax speed l r ≤ Real.sqrt (cMax / cMin) * (r - l) := by
  constructor
  · calc
      _ = ∫ _ in l..r, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hlr intervalIntegrable_const hi
        intro m hm
        obtain ⟨h₁, h₂⟩ := hb m hm
        exact Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div (hc.trans_le h₁)).mpr h₂)
  · calc
      _ ≤ ∫ _ in l..r, Real.sqrt (cMax / cMin) := by
        apply intervalIntegral.integral_mono_on hlr hi intervalIntegrable_const
        intro m hm
        obtain ⟨h₁, h₂⟩ := hb m hm
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (hc.le.trans (h₁.trans h₂)) hc h₁)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The finite partition includes both endpoints. Repeated cuts are harmless. -/
structure Grid (s b : ℝ) where
  size : ℕ
  cut : ℕ → ℝ
  mono : Monotone cut
  first : cut 0 = s
  last : cut size = b

namespace Grid

variable (g : Grid s b)

def cell (i : ℕ) : Set ℝ := Ioo (g.cut i) (g.cut (i+1))

theorem step (i : ℕ) : g.cut i ≤ g.cut (i+1) := g.mono (Nat.le_succ _)

include g in
theorem time : s ≤ b := g.first.ge.trans ((g.mono (Nat.zero_le g.size)).trans g.last.le)

theorem sub {i : ℕ} (hi : i < g.size) :
    Icc (g.cut i) (g.cut (i+1)) ⊆ Icc s b :=
  Icc_subset_Icc (g.first.ge.trans (g.mono (Nat.zero_le _))) ((g.mono hi).trans g.last.le)

theorem ae_cell : ∀ᵐ t ∂volume.restrict (Icc s b), ∃ i < g.size, t ∈ g.cell i := by
  let ends := (Finset.range (g.size + 1)).image g.cut
  have avoid : ∀ᵐ t ∂volume, t ∉ (ends : Set ℝ) :=
    ae_iff.mpr (by simpa using (ends.finite_toSet.measure_zero (μ := volume)))
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae avoid] with t ht he
  have ne (i : ℕ) (hi : i ≤ g.size) : g.cut i ≠ t := by
    intro h
    exact he (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), h⟩)
  have aux (j : ℕ) (hj : j ≤ g.size) (h : t ≤ g.cut j) : ∃ i < g.size, t ∈ g.cell i := by
    induction j with
    | zero => exact (ne 0 hj (le_antisymm (g.first.le.trans ht.1) h)).elim
    | succ j ih =>
      rcases lt_or_ge (g.cut j) t with h' | h'
      · exact ⟨j, hj, h', lt_of_le_of_ne h (ne _ hj).symm⟩
      · exact ih (Nat.le_of_succ_le hj) h'
  exact aux _ le_rfl (ht.2.trans g.last.ge)

theorem integrable {f : ℝ → ℝ}
    (h : ∀ i < g.size, IntervalIntegrable f volume (g.cut i) (g.cut (i+1))) :
    IntervalIntegrable f volume s b := by
  simpa only [g.first, g.last] using (IntervalIntegrable.trans_iterate (a := g.cut) h)

/-- Integrability for strengths that are constant on open pieces. The
representatives at interaction times can be chosen independently. -/
theorem integrable_step {f : ℝ → ℝ}
    (h : ∀ i < g.size, ∃ a : ℝ, ∀ t ∈ g.cell i, f t = a) :
    IntervalIntegrable f volume s b := by
  apply g.integrable
  intro i hi
  obtain ⟨a, ha⟩ := h i hi
  apply (intervalIntegrable_const (c := a)).congr_uIoo
  rw [uIoo_of_le (g.step i)]
  exact fun t ht => (ha t ht).symm

/-- FTC between arbitrary times, including cuts. Only the open pieces
require differentiability. -/
theorem integral_deriv {D : ℝ → ℝ} (hc : ContinuousOn D (Icc s b))
    (hd : ∀ i < g.size, ∀ t ∈ g.cell i, DifferentiableAt ℝ D t)
    (hi : IntervalIntegrable (deriv D) volume s b)
    (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    ∫ t in x..y, deriv D t = D y - D x := by
  have subInt {u v : ℝ} (hu : s ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      IntervalIntegrable (deriv D) volume u v := by
    exact hi.mono_set (by rw [uIcc_of_le huv, uIcc_of_le g.time]; exact Icc_subset_Icc hu hv)
  have aux (j : ℕ) (hj : j ≤ g.size) (u : ℝ) (hu : s ≤ u) (hu' : u ≤ g.cut j) :
      ∫ t in s..u, deriv D t = D u - D s := by
    induction j generalizing u with
    | zero =>
      have e := le_antisymm hu (hu'.trans g.first.le)
      rw [e, intervalIntegral.integral_same, sub_self]
    | succ j ih =>
      rcases le_total u (g.cut j) with h | h
      · exact ih (Nat.le_of_succ_le hj) u hu h
      have hsj := g.first.ge.trans (g.mono (Nat.zero_le j))
      have hub := hu'.trans ((g.mono hj).trans g.last.le)
      have huInt := subInt hsj h hub
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
        (hc.mono (Icc_subset_Icc hsj hub))
        (fun t ht => (hd j hj t ⟨ht.1, ht.2.trans_le hu'⟩).hasDerivAt) huInt
      rw [← intervalIntegral.integral_add_adjacent_intervals (subInt le_rfl hsj (h.trans hub))
        huInt, he, ih (Nat.le_of_succ_le hj) _ hsj le_rfl]
      ring
  have he := intervalIntegral.integral_add_adjacent_intervals
    (subInt le_rfl hx (hxy.trans hy)) (subInt hx hxy hy)
  rw [aux _ le_rfl x hx (hxy.trans (hy.trans g.last.ge)),
    aux _ le_rfl y (hx.trans hxy) (hy.trans g.last.ge)] at he
  linarith only [he]

end Grid

/-- A distance potential on each closed piece, with incoming traces at cuts.
The zero trace at the first cut makes charge 0 count the initial content.
Subsequent charges pay for the positive jumps only. There is no charge at b. -/
structure Transit (g : Grid s b) (f : ℝ → ℝ) (v d : ℝ) where
  Z : ℕ → ℝ → ℝ
  trace : ℕ → ℝ
  charge : ℕ → ℝ
  initial : trace 0 = 0
  final : 0 ≤ trace g.size
  jump : ∀ i < g.size, Z i (g.cut i) - trace i ≤ d * charge i
  incoming : ∀ i < g.size, Z i (g.cut (i+1)) = trace (i+1)
  continuous : ∀ i < g.size, ContinuousOn (Z i) (Icc (g.cut i) (g.cut (i+1)))
  diff : ∀ i < g.size, ∀ t ∈ g.cell i, DifferentiableAt ℝ (Z i) t
  integrable : ∀ i < g.size, IntervalIntegrable (deriv (Z i)) volume (g.cut i) (g.cut (i+1))
  decay : ∀ i < g.size, ∀ t ∈ g.cell i, v * f t ≤ -deriv (Z i) t

namespace Transit

variable {g : Grid s b} {f : ℝ → ℝ} {v d : ℝ} (p : Transit g f v d)

def mass : ℝ := ∑ i ∈ Finset.range g.size, p.charge i

/-- Keep the terminal potential in the telescoping estimate. -/
theorem balance (hf : IntervalIntegrable f volume s b) :
    v * (∫ t in s..b, f t) + p.trace g.size ≤ d * p.mass := by
  have hi (i : ℕ) (hi : i < g.size) :
      IntervalIntegrable f volume (g.cut i) (g.cut (i+1)) :=
    hf.mono_set (by rw [uIcc_of_le (g.step i), uIcc_of_le g.time]; exact g.sub hi)
  have hstep (i : ℕ) (h : i < g.size) :
      v * (∫ t in g.cut i..g.cut (i+1), f t) + (p.trace (i+1) - p.trace i) ≤
        d * p.charge i := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (g.step i)
      (p.continuous i h) (fun t ht => (p.diff i h t ht).hasDerivAt) (p.integrable i h)
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo (g.step i)
      ((hi i h).const_mul v) (p.integrable i h).neg (p.decay i h)
    simp only [Pi.neg_apply, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
      he, p.incoming i h] at hm
    linarith only [hm, p.jump i h]
  have hs := Finset.sum_le_sum (s := Finset.range g.size)
    (fun i hi => hstep i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub, p.initial,
    sub_zero, intervalIntegral.sum_integral_adjacent_intervals (a := g.cut) hi, g.first,
    g.last, ← Finset.mul_sum] at hs
  exact hs

theorem integral_le {B : ℝ} (hv : 0 < v) (hd : 0 ≤ d)
    (hf : IntervalIntegrable f volume s b) (hm : p.mass ≤ B) :
    (∫ t in s..b, f t) ≤ B / v * d := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  linarith only [p.balance hf, p.final, mul_le_mul_of_nonneg_left hm hd]

/-- For sound fronts the initial population is included among the entries.
Internal gains are counted separately. -/
theorem mass_le_of_crossings {entry gain : ℕ → ℝ} {E G : ℝ}
    (hj : ∀ i < g.size, p.charge i ≤ entry i + gain i)
    (he : ∑ i ∈ Finset.range g.size, entry i ≤ E)
    (hg : ∑ i ∈ Finset.range g.size, gain i ≤ G) :
    p.mass ≤ E + G := by
  unfold mass
  refine (Finset.sum_le_sum fun i hi => hj i (Finset.mem_range.mp hi)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add he hg

/-- For contacts use their maximal strengths throughout a visit. Each label
can enter at most M times, counting translates and any initial visit. -/
theorem mass_le_of_contacts {ι : Type*} (labels : Finset ι) (cap : ι → ℝ)
    (visits : ι → Finset ℕ) {M : ℕ} {K : ℝ}
    (hcap : ∀ l ∈ labels, 0 ≤ cap l)
    (hj : ∀ i < g.size, p.charge i ≤
      ∑ l ∈ labels, if i ∈ visits l then cap l else 0)
    (hv : ∀ l ∈ labels, (visits l).card ≤ M)
    (hk : ∑ l ∈ labels, cap l ≤ K) :
    p.mass ≤ M * K := by
  unfold mass
  refine (Finset.sum_le_sum fun i hi => hj i (Finset.mem_range.mp hi)).trans ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg M))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hcap l hl)
  exact (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)).trans (hv l hl)

end Transit

/-- The secant coefficient for the scaled function
F(u) = 2 √cMax g(φ₀ + u, S₀). Compression reverses the endpoints. -/
theorem secant {F : ℝ → ℝ} {N c C : ℝ} (hc : c ≤ C)
    (hF : ContinuousOn F (uIcc 0 N)) (hd : DifferentiableOn ℝ F (uIoo 0 N))
    (hb : ∀ u ∈ uIoo 0 N, deriv F u ∈ Icc c C) :
    ∃ q ∈ Icc c C, F N - F 0 = q * N := by
  rcases lt_trichotomy 0 N with hp | he | hn
  · rw [uIcc_of_le hp.le] at hF
    rw [uIoo_of_le hp.le] at hd hb
    obtain ⟨u, hu, heq⟩ := exists_deriv_eq_slope F hp hF hd
    rw [sub_zero] at heq
    exact ⟨_, hb u hu, ((eq_div_iff hp.ne').mp heq).symm⟩
  · subst N
    exact ⟨c, ⟨le_rfl, hc⟩, by ring⟩
  · rw [uIcc_of_ge hn.le] at hF
    rw [uIoo_of_ge hn.le] at hd hb
    obtain ⟨u, hu, heq⟩ := exists_deriv_eq_slope F hn hF hd
    refine ⟨_, hb u hu, ?_⟩
    linarith only [(eq_div_iff (sub_pos.mpr hn).ne').mp heq]

private theorem combine_errors {d J a w z k ε L C m : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hC : 2 * L * (1 + L) ≤ C)
    (hw : w ∈ Icc 0 (L * a)) (hz : 0 ≤ z) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (h₁ : |d - J| ≤ L * (k + a ^ 2 * z + a ^ 2 * w + ε))
    (h₂ : |J - m| ≤ L * ((z + k + a ^ 2 * (w + z) + ε) * w + a ^ 2 * w)) :
    |d - m| ≤ C * (a * z + k + a ^ 2 * w + ε) := by
  let E := a * z + k + a ^ 2 * w + ε
  have hw₀ := hw.1
  have ha₀ := ha.1
  have hE : 0 ≤ E := by unfold E; positivity
  have haz : a ^ 2 * z ≤ a * z :=
    mul_le_mul_of_nonneg_right (by nlinarith only [ha.1, ha.2]) hz
  have hbase : k + a ^ 2 * z + a ^ 2 * w + ε ≤ E := by unfold E; linarith only [haz]
  have hwL : w ≤ L := hw.2.trans (mul_le_of_le_one_right hL ha.2)
  have hmix : (z + k + a ^ 2 * (w + z) + ε) * w + a ^ 2 * w ≤
      2 * L * E + E := by
    have h₃ := mul_le_mul hbase hwL hw₀ hE
    have h₄ : a * z ≤ E := by
      unfold E
      linarith only [mul_nonneg (sq_nonneg a) hw₀, hk, hε]
    have h₅ : a ^ 2 * w ≤ E := by
      unfold E
      linarith only [mul_nonneg ha₀ hz, hk, hε]
    linarith only [h₃, h₅, mul_le_mul_of_nonneg_left h₄ hL,
      mul_le_mul_of_nonneg_left hw.2 hz]
  change |d - m| ≤ C * E
  linarith only [abs_sub_le d J m, h₁, h₂, mul_le_mul_of_nonneg_left hbase hL,
    mul_le_mul_of_nonneg_left hmix hL, mul_le_mul_of_nonneg_right hC hE]

/-- Supply `Run.piece` from the two local front estimates in the proof of
Lemma 3.3. J is the sum of the w-front jumps of √c, scaled by 2 √cMax.
The first error is the speed calculation and the second is the error in
telescoping these jumps with entropy frozen at the left boundary. -/
theorem piece_of_front_errors {I : Set ℝ} {D J F n w z k : ℝ → ℝ} {N A ε L c C : ℝ}
    (hc : c ≤ C) (ha : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (hC : 2 * L * (1 + L) ≤ C)
    (hF : ContinuousOn F (uIcc 0 N)) (hd : DifferentiableOn ℝ F (uIoo 0 N))
    (hb : ∀ u ∈ uIoo 0 N, deriv F u ∈ Icc c C)
    (hn : ∀ t ∈ I, n t = N) (hw : ∀ t ∈ I, w t ∈ Icc 0 (L * A))
    (hz : ∀ t ∈ I, 0 ≤ z t) (hk : ∀ t ∈ I, 0 ≤ k t)
    (hspeed : ∀ t ∈ I, |deriv D t - J t| ≤ L * (k t + A ^ 2 * z t + A ^ 2 * w t + ε))
    (hsum : ∀ t ∈ I, |J t - (F N - F 0)| ≤
      L * ((z t + k t + A ^ 2 * (w t + z t) + ε) * w t + A ^ 2 * w t)) :
    ∃ q ∈ Icc c C, ∀ t ∈ I,
      |deriv D t - q * n t| ≤ C * (A * z t + k t + A ^ 2 * w t + ε) := by
  obtain ⟨q, hq, he⟩ := secant hc hF hd hb
  refine ⟨q, hq, fun t ht => ?_⟩
  rw [hn t ht, ← he]
  exact combine_errors ha hL hC (hw t ht) (hz t ht) (hk t ht) hε (hspeed t ht) (hsum t ht)

/-- Local inputs for a single run. D can be instantiated with the function
`fun t => weighted cMax (speed t) (left t) (right t)`. The coefficient is
chosen locally, before integration. B bounds total charged strengths and v
is the lower bound for speed relative to the left boundary. -/
structure Run (s b : ℝ) (D : ℝ → ℝ) where
  grid : Grid s b
  n : ℝ → ℝ
  Vw : ℝ → ℝ
  Vz : ℝ → ℝ
  Kp : ℝ → ℝ
  Dstar : ℝ
  Vstar : ℝ
  c : ℝ
  C : ℝ
  A : ℝ
  K : ℝ
  ε : ℝ
  B : ℝ
  v : ℝ
  c_pos : 0 < c
  c_le : c ≤ C
  sound : A ∈ Icc (0 : ℝ) 1
  contact : 0 ≤ K
  mesh : 0 ≤ ε
  budget : 0 ≤ B
  speed : 0 < v
  nonneg : ∀ t ∈ Icc s b, 0 ≤ D t
  supD : IsLUB (D '' Icc s b) Dstar
  supV : IsLUB (Vw '' Icc s b) Vstar
  net : ∀ t ∈ Icc s b, |n t| ≤ Vw t
  other : ∀ t ∈ Icc s b, 0 ≤ Vz t
  contacts : ∀ t ∈ Icc s b, 0 ≤ Kp t
  intN : IntervalIntegrable n volume s b
  intW : IntervalIntegrable Vw volume s b
  intZ : IntervalIntegrable Vz volume s b
  intK : IntervalIntegrable Kp volume s b
  continuous : ContinuousOn D (Icc s b)
  diff : ∀ i < grid.size, ∀ t ∈ grid.cell i, DifferentiableAt ℝ D t
  piece : ∀ i < grid.size, ∃ q ∈ Icc c C, ∀ t ∈ grid.cell i,
    |deriv D t - q * n t| ≤ C * (A * Vz t + Kp t + A ^ 2 * Vw t + ε)
  fronts : Transit grid Vz v Dstar
  fixed : Transit grid Kp v Dstar
  frontMass : fronts.mass ≤ B * A
  contactMass : fixed.mass ≤ B * (K + A ^ 2)

namespace Run

variable {D : ℝ → ℝ} (r : Run s b D)

def κ : ℝ := r.K + r.A ^ 2

def rate : ℝ := 2 * r.B / r.v

theorem C_nonneg : 0 ≤ r.C := r.c_pos.le.trans r.c_le

theorem D_nonneg : 0 ≤ r.Dstar :=
  (r.nonneg s (left_mem_Icc.mpr r.grid.time)).trans
    (r.supD.1 ⟨s, left_mem_Icc.mpr r.grid.time, rfl⟩)

theorem V_le {t : ℝ} (ht : t ∈ Icc s b) : r.Vw t ≤ r.Vstar := r.supV.1 ⟨t, ht, rfl⟩

theorem V_nonneg : 0 ≤ r.Vstar := by
  have hs := left_mem_Icc.mpr r.grid.time
  exact (abs_nonneg _).trans ((r.net s hs).trans (r.V_le hs))

/-- Use the local coefficient inside each piece, with the harmless value
c at every cut. -/
def theta (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ i < r.grid.size, t ∈ r.grid.cell i then
    (r.piece h.choose h.choose_spec.1).choose else r.c

theorem theta_mem (t : ℝ) : r.theta t ∈ Icc r.c r.C := by
  unfold theta
  split
  · rename_i h
    exact (r.piece _ h.choose_spec.1).choose_spec.1
  · exact ⟨le_rfl, r.c_le⟩

private theorem theta_on {i : ℕ} (hi : i < r.grid.size) {t : ℝ} (ht : t ∈ r.grid.cell i) :
    r.theta t = (r.piece i hi).choose := by
  have h : ∃ j < r.grid.size, t ∈ r.grid.cell j := ⟨i, hi, ht⟩
  rw [theta, dite_eq_left h]
  have e : h.choose = i := by
    have hm := h.choose_spec.2
    rcases lt_trichotomy h.choose i with hlt | he | hgt
    · exact (ht.1.not_ge (hm.2.le.trans (r.grid.mono hlt))).elim
    · exact he
    · exact (hm.1.not_ge (ht.2.le.trans (r.grid.mono hgt))).elim
  exact congrArg (fun j : Fin r.grid.size => (r.piece j.val j.isLt).choose)
    (show (⟨h.choose, h.choose_spec.1⟩ : Fin r.grid.size) = ⟨i, hi⟩ from Fin.ext e)

theorem theta_integrable : IntervalIntegrable r.theta volume s b :=
  r.grid.integrable_step fun _ hi => ⟨_, fun _ ht => r.theta_on hi ht⟩

private theorem restrict_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume s b)
    (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : IntervalIntegrable f volume x y :=
  hf.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le (hx.trans (hxy.trans hy))]
                  exact Icc_subset_Icc hx hy)

theorem theta_n_integrable : IntervalIntegrable (fun t => r.theta t * r.n t) volume s b := by
  apply r.grid.integrable
  intro i hi
  have hn := r.intN.mono_set (by
    rw [uIcc_of_le (r.grid.step i), uIcc_of_le r.grid.time]
    exact r.grid.sub hi : uIcc (r.grid.cut i) (r.grid.cut (i+1)) ⊆ uIcc s b)
  apply (hn.const_mul (r.piece i hi).choose).congr_uIoo
  rw [uIoo_of_le (r.grid.step i)]
  intro t ht
  simp only [r.theta_on hi ht]

/-- First assertion of (H1). This also gives differentiability off a null set. -/
theorem differential : ∀ᵐ t ∂volume.restrict (Icc s b),
    DifferentiableAt ℝ D t ∧
    |deriv D t - r.theta t * r.n t| ≤
      r.C * (r.A * r.Vz t + r.Kp t + r.A ^ 2 * r.Vw t + r.ε) := by
  filter_upwards [r.grid.ae_cell] with t ht
  obtain ⟨i, hi, hm⟩ := ht
  rw [r.theta_on hi hm]
  exact ⟨r.diff i hi t hm, (r.piece i hi).choose_spec.2 t hm⟩

theorem error_integrable : IntervalIntegrable
    (fun t => r.C * (r.A * r.Vz t + r.Kp t + r.A ^ 2 * r.Vw t + r.ε)) volume s b :=
  ((((r.intZ.const_mul r.A).add r.intK).add (r.intW.const_mul (r.A ^ 2))).add
    intervalIntegrable_const).const_mul r.C

include r in
theorem deriv_integrable : IntervalIntegrable (deriv D) volume s b := by
  apply (r.error_integrable.add r.theta_n_integrable.abs).mono_fun'
    (measurable_deriv D).aestronglyMeasurable
  rw [uIoc_of_le r.grid.time]
  have h := ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) r.differential
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs]
  exact (sub_le_iff_le_add.mp
    ((abs_sub_abs_le_abs_sub _ _).trans ht.2))

/-- Second assertion of (H1), with the explicit constant 2 B / v. -/
theorem crossing :
    (∫ t in s..b, r.A * r.Vz t + r.Kp t) ≤ r.rate * r.κ * r.Dstar := by
  have hz := r.fronts.integral_le r.speed r.D_nonneg r.intZ r.frontMass
  have hk := r.fixed.integral_le r.speed r.D_nonneg r.intK r.contactMass
  rw [intervalIntegral.integral_add (r.intZ.const_mul r.A) r.intK,
    intervalIntegral.integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hz r.sound.1) hk).trans ?_
  unfold rate κ
  have hv := r.speed
  field_simp
  linarith only [mul_nonneg (mul_nonneg r.budget r.contact) r.D_nonneg]

/-- Integrated (H1) on any closed subinterval, before estimating the
individual terms. The endpoints may be interaction times. -/
theorem integrated (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    |D y - D x - (∫ t in x..y, r.theta t * r.n t)| ≤
      ∫ t in x..y, r.C * (r.A * r.Vz t + r.Kp t + r.A ^ 2 * r.Vw t + r.ε) := by
  have hd := restrict_integral r.deriv_integrable hx hxy hy
  have hn := restrict_integral r.theta_n_integrable hx hxy hy
  rw [← r.grid.integral_deriv r.continuous r.diff r.deriv_integrable hx hxy hy,
    ← intervalIntegral.integral_sub hd hn]
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
  apply intervalIntegral.integral_mono_ae_restrict hxy (hd.sub hn).abs
    (restrict_integral r.error_integrable hx hxy hy)
  exact ae_mono (Measure.restrict_mono (Icc_subset_Icc hx hy) le_rfl)
    (r.differential.mono fun _ h => h.2)

/-- Keep the exact integral of the same-family error. Only the other
family and the contacts use the whole-run crossing budget. -/
theorem evolution (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    |D y - D x - (∫ t in x..y, r.theta t * r.n t)| ≤
      r.C * (r.rate * r.κ * r.Dstar + (∫ t in x..y, r.A ^ 2 * r.Vw t) +
        (y - x) * r.ε) := by
  have hz := (r.intZ.const_mul r.A).add r.intK
  have hz' := restrict_integral hz hx hxy hy
  have hw := (restrict_integral r.intW hx hxy hy).const_mul (r.A ^ 2)
  have hcross := intervalIntegral.integral_mono_interval hx hxy hy (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := Ioc_subset_Icc_self ht
    exact add_nonneg (mul_nonneg r.sound.1 (r.other t h)) (r.contacts t h)) hz
  refine (r.integrated hx hxy hy).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hz'.add hw) intervalIntegrable_const,
    intervalIntegral.integral_add hz' hw, intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hcross.trans r.crossing) le_rfl) le_rfl) r.C_nonneg

/-- A uniform upper bound for Vw is only needed on the chosen subinterval. -/
theorem evolution_le {M : ℝ} (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    (hm : ∀ t ∈ Icc x y, r.Vw t ≤ M) :
    |D y - D x - (∫ t in x..y, r.theta t * r.n t)| ≤
      r.C * (r.rate * r.κ * r.Dstar + (y - x) * (r.A ^ 2 * M + r.ε)) := by
  have hw := (restrict_integral r.intW hx hxy hy).const_mul (r.A ^ 2)
  have h := intervalIntegral.integral_mono_on hxy hw
    (intervalIntegrable_const (c := r.A ^ 2 * M)) fun t ht =>
      mul_le_mul_of_nonneg_left (hm t ht) (sq_nonneg r.A)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  refine (r.evolution hx hxy hy).trans (mul_le_mul_of_nonneg_left ?_ r.C_nonneg)
  linarith only [h]

theorem transport_le (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    |∫ t in x..y, r.theta t * r.n t| ≤ (y - x) * (r.C * r.Vstar) := by
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
  have hn := restrict_integral r.theta_n_integrable hx hxy hy
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on hxy hn.abs intervalIntegrable_const
  intro t ht
  have hm := Icc_subset_Icc hx hy ht
  obtain ⟨hl, hu⟩ := r.theta_mem t
  rw [abs_mul, abs_of_nonneg (r.c_pos.le.trans hl)]
  exact mul_le_mul hu ((r.net t hm).trans (r.V_le hm)) (abs_nonneg _) r.C_nonneg

/-- The estimate prior to absorption. -/
theorem before_absorption :
    r.Dstar ≤ D b + r.C * (r.rate * r.κ * r.Dstar) +
      2 * r.C * (b - s) * (r.Vstar + r.ε) := by
  apply r.supD.2
  rintro _ ⟨t, ht, rfl⟩
  have he := r.evolution_le ht.1 ht.2 le_rfl fun u hu =>
    r.V_le (Icc_subset_Icc ht.1 le_rfl hu)
  have hi := r.transport_le ht.1 ht.2 le_rfl
  have ha : r.A ^ 2 ≤ 1 := by
    nlinarith only [r.sound.1, r.sound.2]
  have hV := mul_le_mul_of_nonneg_right ha r.V_nonneg
  have htime := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_left ht.1 b) (add_nonneg r.V_nonneg r.mesh)) r.C_nonneg
  have hw := mul_le_mul_of_nonneg_left hV (mul_nonneg r.C_nonneg (sub_nonneg.mpr ht.2))
  have hε := mul_nonneg (mul_nonneg r.C_nonneg (sub_nonneg.mpr ht.2)) r.mesh
  linarith only [(abs_le.mp he).1, (abs_le.mp hi).1, htime, hw, hε]

/-- (back-width) for small K + A², with explicit constants. -/
theorem backward (hsmall : r.C * (r.rate * r.κ) ≤ 1 / 2) :
    r.Dstar ≤ 2 * D b + 4 * r.C * (b - s) * (r.Vstar + r.ε) := by
  linarith only [r.before_absorption, mul_le_mul_of_nonneg_right hsmall r.D_nonneg]

end Run

/-- Lemma 3.3 specialized to the spatial width integral. The same θ works
for all subintervals. Smallness is used only for the last assertion. -/
theorem weighted_estimates {cMax : ℝ} {speed : ℝ → ℝ → ℝ} {left right : ℝ → ℝ}
    (r : Run s b (fun t => weighted cMax (speed t) (left t) (right t))) :
    ∃ θ : ℝ → ℝ, (∀ t ∈ Icc s b, θ t ∈ Icc r.c r.C) ∧
      IntervalIntegrable θ volume s b ∧ IntervalIntegrable (fun t => θ t * r.n t) volume s b ∧
      (∀ᵐ t ∂volume.restrict (Icc s b),
        |deriv (fun u => weighted cMax (speed u) (left u) (right u)) t - θ t * r.n t| ≤
          r.C * (r.A * r.Vz t + r.Kp t + r.A ^ 2 * r.Vw t + r.ε)) ∧
      (∫ t in s..b, r.A * r.Vz t + r.Kp t) ≤ r.rate * r.κ * r.Dstar ∧
      (∀ x y : ℝ, s ≤ x → x ≤ y → y ≤ b →
        |(∫ m in left y..right y, Real.sqrt (cMax / speed y m)) -
         (∫ m in left x..right x, Real.sqrt (cMax / speed x m)) -
         (∫ t in x..y, θ t * r.n t)| ≤
          r.C * (r.rate * r.κ * r.Dstar + (∫ t in x..y, r.A ^ 2 * r.Vw t) +
            (y - x) * r.ε)) ∧
      (r.C * (r.rate * r.κ) ≤ 1 / 2 →
        r.Dstar ≤ 2 * (∫ m in left b..right b, Real.sqrt (cMax / speed b m)) +
          4 * r.C * (b - s) * (r.Vstar + r.ε)) :=
  ⟨r.theta, fun t _ => r.theta_mem t, r.theta_integrable, r.theta_n_integrable,
    r.differential.mono (fun _ h => h.2), r.crossing, fun _ _ => r.evolution, r.backward⟩

end Width
end PeriodicEuler
end
end
