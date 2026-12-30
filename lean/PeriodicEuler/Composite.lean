-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Strip

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace Composite

set_option autoImplicit false

/-! Lemma 3.6. Run i occupies [T i, T (i+1)]. Each run retains its own
two endpoint traces. Only the representative used in the integral and
in StripControl has to choose a single value at a restart. -/

structure Runs where
  M : ℕ
  pos : 0 < M
  T : ℕ → ℝ
  step : ∀ i < M, T i < T (i+1)
  D : ℕ → ℝ → ℝ
  n : ℕ → ℝ → ℝ
  θ : ℕ → ℝ → ℝ
  Vw : ℕ → ℝ → ℝ
  /-- Total sound strengths at the start and end of each run. -/
  V₀ : ℕ → ℝ
  V₁ : ℕ → ℝ
  /-- Sum of the strip's interaction charges in each run. -/
  S : ℕ → ℝ

namespace Runs

variable (R : Runs)

def cell (i : ℕ) := Icc (R.T i) (R.T (i+1))
def domain := Icc (R.T 0) (R.T R.M)
def duration := R.T R.M - R.T 0

theorem mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.M) : R.T i ≤ R.T j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (R.step k hj).le

theorem time : R.T 0 ≤ R.T R.M := R.mono (Nat.zero_le _) le_rfl

theorem sub {i : ℕ} (hi : i < R.M) : R.cell i ⊆ R.domain :=
  Icc_subset_Icc (R.mono (Nat.zero_le _) hi.le) (R.mono hi le_rfl)

theorem start {i : ℕ} (hi : i < R.M) : R.T i ∈ R.cell i :=
  left_mem_Icc.mpr (R.step i hi).le

theorem finish {i : ℕ} (hi : i < R.M) : R.T (i+1) ∈ R.cell i :=
  right_mem_Icc.mpr (R.step i hi).le

open scoped Classical in
/-- The first run whose end reaches t gives the left trace at a restart. -/
def index (t : ℝ) : ℕ :=
  if h : ∃ i : ℕ, t ≤ R.T (i+1) then Nat.find h else 0

theorem index_spec {t : ℝ} (ht : t ∈ R.domain) :
    R.index t < R.M ∧ t ∈ R.cell (R.index t) := by
  have last : R.M - 1 + 1 = R.M := Nat.sub_add_cancel R.pos
  have h : ∃ i : ℕ, t ≤ R.T (i+1) := ⟨R.M - 1, by rw [last]; exact ht.2⟩
  rw [index, dite_eq_left h]
  have he := Nat.find_min' h (m := R.M - 1) (by rw [last]; exact ht.2)
  refine ⟨by omega, ?_, Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => exact ht.1
  | succ k => exact (not_le.mp (Nat.find_min h (show k < Nat.find h by omega))).le

theorem index_eq {i : ℕ} (hi : i < R.M) {t : ℝ} (ht : t ∈ Ioc (R.T i) (R.T (i+1))) :
    R.index t = i := by
  have h : ∃ k : ℕ, t ≤ R.T (k+1) := ⟨i, ht.2⟩
  rw [index, dite_eq_left h]
  refine le_antisymm (Nat.find_min' h ht.2) (le_of_not_gt fun hlt => ?_)
  exact ht.1.not_ge ((Nat.find_spec h).trans (R.mono hlt hi.le))

theorem index_first : R.index (R.T 0) = 0 := by
  have h : ∃ k : ℕ, R.T 0 ≤ R.T (k+1) := ⟨0, (R.step 0 R.pos).le⟩
  rw [index, dite_eq_left h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (R.step 0 R.pos).le)

theorem index_last : R.index (R.T R.M) = R.M - 1 := by
  have he : R.M - 1 + 1 = R.M := Nat.sub_add_cancel R.pos
  have hi : R.M - 1 < R.M := by omega
  apply R.index_eq hi
  exact ⟨(R.step _ hi).trans_eq (congrArg R.T he), (congrArg R.T he).ge⟩

def width (t : ℝ) := R.D (R.index t) t
def net (t : ℝ) := R.n (R.index t) t
def theta (t : ℝ) := R.θ (R.index t) t
def flux (t : ℝ) := R.theta t * R.net t
def peak (i : ℕ) := sSup (R.D i '' R.cell i)
def star := sSup (R.width '' R.domain)

/-- Per-run summand of (Sbar), including both one-sided variations. -/
def charge (A : ℝ) (i : ℕ) := R.S i + A^2 * R.V₀ i + A^2 * R.V₁ i
def sbar (A : ℝ) := ∑ i ∈ Finset.range R.M, R.charge A i

/-- Additivity under subdivision in space. The first sum is Lemma
3.2(iii). The other two express that each front occurs in exactly one
substrip at each one-sided trace. -/
theorem sbar_additive {ι : Type*} (J : Finset ι) (P : ι → Runs) (A : ℝ)
    (hm : ∀ j ∈ J, (P j).M = R.M)
    (hs : ∀ i < R.M, ∑ j ∈ J, (P j).S i = R.S i)
    (h₀ : ∀ i < R.M, ∑ j ∈ J, (P j).V₀ i = R.V₀ i)
    (h₁ : ∀ i < R.M, ∑ j ∈ J, (P j).V₁ i = R.V₁ i) :
    ∑ j ∈ J, (P j).sbar A = R.sbar A := by
  calc
    _ = ∑ j ∈ J, ∑ i ∈ Finset.range R.M, (P j).charge A i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [sbar, hm j hj]
    _ = _ := by
      rw [Finset.sum_comm, sbar]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      simp only [charge, Finset.sum_add_distrib, ← Finset.mul_sum, hs i hi', h₀ i hi', h₁ i hi']

/-- Integrating over a portion of a single run ignores the choice of
representative at either of its endpoints. -/
theorem flux_integral {i : ℕ} (hi : i < R.M) {s t : ℝ}
    (hs : s ∈ R.cell i) (ht : t ∈ R.cell i) (hst : s ≤ t) :
    (∫ r in s..t, R.flux r) = ∫ r in s..t, R.θ i r * R.n i r := by
  apply intervalIntegral.integral_congr_Ioo_of_le hst
  intro r hr
  simp only [flux, theta, net, R.index_eq hi
    (show r ∈ Ioc (R.T i) (R.T (i+1)) from ⟨hs.1.trans_lt hr.1, hr.2.le.trans ht.2⟩)]

theorem between {i j : ℕ} (hij : i < j) (hj : j < R.M)
    {s t : ℝ} (hs : s ∈ R.cell i) (ht : t ∈ R.cell j) : s ≤ t :=
  hs.2.trans ((R.mono hij hj.le).trans ht.1)

theorem integrable_sub {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (R.T 0) (R.T R.M))
    {s t : ℝ} (hs : s ∈ R.domain) (ht : t ∈ R.domain) (hst : s ≤ t) :
    IntervalIntegrable f volume s t :=
  hf.mono_set (by rw [uIcc_of_le hst, uIcc_of_le R.time]; exact Icc_subset_Icc hs.1 ht.2)

/-- Add the interval integrals and the width increments together. The
induction keeps the jump out of the last run in reserve. Thus extending
a chain uses exactly the jump at the common time. Taking f = 0 gives
the same statement for oscillation. -/
theorem glue {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {J B : ℕ → ℝ}
    (hf : IntervalIntegrable f volume (R.T 0) (R.T R.M))
    (hJ : ∀ k < R.M, 0 ≤ J k)
    (piece : ∀ k < R.M, ∀ x ∈ R.cell k, ∀ y ∈ R.cell k, x ≤ y →
      |F k y - F k x - (∫ r in x..y, f r)| + J k ≤ B k)
    (jump : ∀ k, k+1 < R.M → |F (k+1) (R.T (k+1)) - F k (R.T (k+1))| ≤ J k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < R.M)
    {s t : ℝ} (hs : s ∈ R.cell i) (ht : t ∈ R.cell j) (hst : s ≤ t) :
    |F j t - F i s - (∫ r in s..t, f r)| ≤ ∑ k ∈ Finset.range R.M, B k := by
  have aux : |F j t - F i s - (∫ r in s..t, f r)| + J j ≤
      ∑ k ∈ Finset.Ico i (j+1), B k := by
    induction j, hij using Nat.le_induction generalizing t with
    | base => simpa using piece i hj s hs t ht hst
    | succ k hk ih =>
      have hkM : k < R.M := Nat.lt_of_succ_lt hj
      have hu := R.finish hkM
      have hv := R.start hj
      have hsu : s ≤ R.T (k+1) := hs.2.trans (R.mono (Nat.succ_le_succ hk) hkM)
      have h₁ := ih hkM hu hsu
      have h₂ := jump k hj
      have h₃ := piece (k+1) hj _ hv t ht ht.1
      have ha := R.integrable_sub hf (R.sub (hk.trans_lt hkM) hs) (R.sub hkM hu) hsu
      have hb := R.integrable_sub hf (R.sub hj hv) (R.sub hj ht) ht.1
      rw [Finset.sum_Ico_succ_top (hk.trans (Nat.le_succ _)),
        ← intervalIntegral.integral_add_adjacent_intervals ha hb, ← le_sub_iff_add_le, abs_le]
      constructor <;> linarith only [abs_le.mp (le_sub_iff_add_le.mpr h₁),
        abs_le.mp h₂, abs_le.mp (le_sub_iff_add_le.mpr h₃)]
  refine (le_add_of_nonneg_right (hJ j hj)).trans (aux.trans ?_)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hj)
  · intro k hk _
    have h := Finset.mem_range.mp hk
    exact (add_nonneg (abs_nonneg _) (hJ k h)).trans
      (piece k h _ (R.start h) _ (R.start h) le_rfl)

/-- The explicit decomposition for endpoints in different runs. The
middle sum is empty for consecutive runs. -/
theorem integral_pieces (hf : IntervalIntegrable R.flux volume (R.T 0) (R.T R.M))
    {i j : ℕ} (hij : i < j) (hj : j < R.M) {s t : ℝ} (hs : s ∈ R.cell i)
    (ht : t ∈ R.cell j) :
    (∫ r in s..t, R.flux r) =
      (∫ r in s..R.T (i+1), R.θ i r * R.n i r) +
      (∑ k ∈ Finset.Ico (i+1) j, ∫ r in R.T k..R.T (k+1), R.θ k r * R.n k r) +
      (∫ r in R.T j..t, R.θ j r * R.n j r) := by
  have hi := hij.trans hj
  have hu := R.sub hi (R.finish hi)
  have hv := R.sub hj (R.start hj)
  have ha := R.integrable_sub hf (R.sub hi hs) hu hs.2
  have hb := R.integrable_sub hf hu hv (R.mono hij hj.le)
  have hc := R.integrable_sub hf hv (R.sub hj ht) ht.1
  have mid (k : ℕ) (hk : k ∈ Ico (i+1) j) :
      IntervalIntegrable R.flux volume (R.T k) (R.T (k+1)) := by
    have h := hk.2.trans hj
    exact R.integrable_sub hf (R.sub h (R.start h)) (R.sub h (R.finish h)) (R.step k h).le
  rw [← intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
    ← intervalIntegral.integral_add_adjacent_intervals ha hb,
    ← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := R.T) (m := i+1) hij mid,
    R.flux_integral hi hs (R.finish hi) hs.2, R.flux_integral hj (R.start hj) ht ht.1]
  refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
  intro k hk
  have h := (Finset.mem_Ico.mp hk).2.trans hj
  exact R.flux_integral h (R.start h) (R.finish h) (R.step k h).le

/-- Continuity is only needed within each run. Thus the supremum of the
chosen representative is finite and also bounds the omitted traces. -/
theorem sup (hc : ∀ i < R.M, ContinuousOn (R.D i) (R.cell i)) :
    IsLUB (R.width '' R.domain) R.star := by
  have hcomp : IsCompact (⋃ i ∈ Finset.range R.M, R.D i '' R.cell i) :=
    (Finset.range R.M).isCompact_biUnion fun i hi =>
      isCompact_Icc.image_of_continuousOn (hc i (Finset.mem_range.mp hi))
  refine isLUB_csSup ⟨_, R.T 0, left_mem_Icc.mpr R.time, rfl⟩ (hcomp.bddAbove.mono ?_)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hi, hm⟩ := R.index_spec ht
  exact mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hi, t, hm, rfl⟩

theorem peak_le (hc : ∀ i < R.M, ContinuousOn (R.D i) (R.cell i))
    {i : ℕ} (hi : i < R.M) : R.peak i ≤ R.star := by
  have h : ∀ t ∈ Ioo (R.T i) (R.T (i+1)), R.D i t ≤ R.star := by
    intro t ht
    have he : R.width t = R.D i t := by rw [width, R.index_eq hi ⟨ht.1, ht.2.le⟩]
    exact (R.sup hc).1 ⟨t, R.sub hi ⟨ht.1.le, ht.2.le⟩, he⟩
  have he : closure (Ioo (R.T i) (R.T (i+1))) = R.cell i := closure_Ioo (R.step i hi).ne
  refine csSup_le ⟨_, _, R.start hi, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact le_on_closure h (he.symm ▸ hc i hi) continuousOn_const (he.symm ▸ ht)

/-- Coefficient of D* in (L4). Here κ is the paper's κ-bar and ρ is
the crossing rate in the single-run estimate. -/
def factor (κ ρ C : ℝ) := R.M * (C * (ρ * κ))

/-- Bound in (L1). We allow one restart error per run, including the
unused allowance after the final run. -/
def oscillation (A η C : ℝ) := (1 + C) * R.sbar A + R.M * η

/-- Additive error in (L4), with the integrated mesh error and the
restart allowance kept separate. -/
def error (A η C : ℝ) := C * R.duration * (R.sbar A + η) + R.M * η

/-- Local inputs. The change estimate is the integrated (H1) on a
subinterval of one run, in the form of Width.Run.evolution. The two
restart bounds compare only adjacent one-sided traces. -/
structure Estimates (A κ ρ η c C : ℝ) : Prop where
  sound : A ^ 2 ≤ 1
  kappa : 0 ≤ κ
  rate : 0 ≤ ρ
  mesh : 0 ≤ η
  c_pos : 0 < c
  variation : ∀ i < R.M, 0 ≤ R.V₀ i ∧ 0 ≤ R.V₁ i ∧ R.Vw i (R.T i) ≤ R.V₀ i
  /-- Lemma 3.2(i). -/
  charges : ∀ i < R.M, ∀ x y, R.T i ≤ x → x < y → y ≤ R.T (i+1) →
    |R.n i y - R.n i x| ≤ R.S i ∧ R.Vw i y ≤ R.Vw i x + R.S i
  nonneg : ∀ i < R.M, ∀ t ∈ R.cell i, 0 ≤ R.D i t
  continuous : ∀ i < R.M, ContinuousOn (R.D i) (R.cell i)
  theta : ∀ i < R.M, ∀ t ∈ R.cell i, c ≤ R.θ i t ∧ R.θ i t ≤ C
  intN : ∀ i < R.M, IntervalIntegrable (fun t => R.θ i t * R.n i t) volume (R.T i) (R.T (i+1))
  intW : ∀ i < R.M, IntervalIntegrable (R.Vw i) volume (R.T i) (R.T (i+1))
  /-- Lemma 3.3 with the common error from Proposition 3.5(i). -/
  change : ∀ i < R.M, ∀ x y, R.T i ≤ x → x ≤ y → y ≤ R.T (i+1) →
    |R.D i y - R.D i x - (∫ r in x..y, R.θ i r * R.n i r)| ≤
      C * (ρ * κ * R.peak i + (∫ r in x..y, A^2 * R.Vw i r) + (y - x) * η)
  /-- Proposition 3.5(ii). -/
  restart : ∀ i, i+1 < R.M →
    |R.n (i+1) (R.T (i+1)) - R.n i (R.T (i+1))| ≤ C * A^2 * R.V₁ i + η ∧
    |R.D (i+1) (R.T (i+1)) - R.D i (R.T (i+1))| ≤ η

namespace Estimates

variable {R : Runs} {A κ ρ η c C : ℝ} (h : R.Estimates A κ ρ η c C)
include h

theorem c_le : c ≤ C := by
  obtain ⟨hl, hu⟩ := h.theta 0 R.pos _ (R.start R.pos)
  exact hl.trans hu

theorem C_nonneg : 0 ≤ C := h.c_pos.le.trans h.c_le

theorem source_nonneg {i : ℕ} (hi : i < R.M) : 0 ≤ R.S i :=
  (abs_nonneg _).trans (h.charges i hi _ _ le_rfl (R.step i hi) le_rfl).1

theorem charge_nonneg {i : ℕ} (hi : i < R.M) : 0 ≤ R.charge A i := by
  obtain ⟨h₀, h₁, _⟩ := h.variation i hi
  exact add_nonneg (add_nonneg (h.source_nonneg hi) (mul_nonneg (sq_nonneg A) h₀))
    (mul_nonneg (sq_nonneg A) h₁)

theorem sbar_nonneg : 0 ≤ R.sbar A :=
  Finset.sum_nonneg fun _ hi => h.charge_nonneg (Finset.mem_range.mp hi)

theorem integrable : IntervalIntegrable R.flux volume (R.T 0) (R.T R.M) := by
  apply IntervalIntegrable.trans_iterate (a := R.T)
  intro i hi
  apply (h.intN i hi).congr_uIoo
  rw [uIoo_of_le (R.step i hi).le]
  intro t ht
  simp only [flux, Runs.theta, net, R.index_eq hi
    (show t ∈ Ioc (R.T i) (R.T (i+1)) from ⟨ht.1, ht.2.le⟩)]

/-- (H2) pays for the growth of Vw using just the initial variation
and charges of run i, even for a partial run. -/
theorem weighted_le {i : ℕ} (hi : i < R.M) {t : ℝ} (ht : t ∈ R.cell i) :
    A^2 * R.Vw i t ≤ R.charge A i := by
  obtain ⟨_, h₁, h₀⟩ := h.variation i hi
  have hb : R.Vw i t ≤ R.V₀ i + R.S i := by
    rcases ht.1.eq_or_lt with he | hl
    · rw [← he]
      exact h₀.trans (le_add_of_nonneg_right (h.source_nonneg hi))
    exact (h.charges i hi _ _ le_rfl hl ht.2).2.trans (add_le_add_left h₀ _)
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg A),
    mul_le_mul_of_nonneg_right h.sound (h.source_nonneg hi), mul_nonneg (sq_nonneg A) h₁]

theorem weighted_integral_le {i : ℕ} (hi : i < R.M) {s t : ℝ}
    (hs : s ∈ R.cell i) (ht : t ∈ R.cell i) (hst : s ≤ t) :
    (∫ r in s..t, A^2 * R.Vw i r) ≤ R.duration * R.charge A i := by
  have hiW : IntervalIntegrable (R.Vw i) volume s t := (h.intW i hi).mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le (R.step i hi).le]
    exact Icc_subset_Icc hs.1 ht.2)
  calc
    _ ≤ ∫ _ in s..t, R.charge A i :=
      intervalIntegral.integral_mono_on hst (hiW.const_mul _) intervalIntegrable_const
        fun _ hr => h.weighted_le hi (Icc_subset_Icc hs.1 ht.2 hr)
    _ = (t - s) * R.charge A i := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub (R.sub hi ht).2 (R.sub hi hs).1)
      (h.charge_nonneg hi)

/-- The total contribution of the A² Vw terms in the proof of (L4). -/
theorem weighted_sum :
    (∑ i ∈ Finset.range R.M, ∫ r in R.T i..R.T (i+1), A^2 * R.Vw i r) ≤
      R.duration * R.sbar A := by
  rw [sbar, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact h.weighted_integral_le hi' (R.start hi') (R.finish hi') (R.step i hi').le

/-- (L1) for ordered run traces. In particular s and t can be the
two distinct traces at one restart time. -/
theorem osc_between {i j : ℕ} (hij : i ≤ j) (hj : j < R.M)
    {s t : ℝ} (hs : s ∈ R.cell i) (ht : t ∈ R.cell j) (hst : s ≤ t) :
    |R.n j t - R.n i s| ≤ R.oscillation A η C := by
  have piece (k : ℕ) (hk : k < R.M) (x : ℝ) (hx : x ∈ R.cell k)
      (y : ℝ) (hy : y ∈ R.cell k) (hxy : x ≤ y) :
      |R.n k y - R.n k x - (∫ _ in x..y, (0 : ℝ))| + (C * A^2 * R.V₁ k + η) ≤
        (1 + C) * R.charge A k + η := by
    rw [intervalIntegral.integral_zero, sub_zero]
    have hn : |R.n k y - R.n k x| ≤ R.S k := by
      rcases hxy.eq_or_lt with rfl | hl
      · simpa using h.source_nonneg hk
      exact (h.charges k hk x y hx.1 hl hy.2).1
    obtain ⟨h₀, h₁, _⟩ := h.variation k hk
    have ha := mul_nonneg (sq_nonneg A) h₀
    have hb := mul_nonneg (sq_nonneg A) h₁
    unfold charge
    linarith only [hn, ha, hb, mul_nonneg h.C_nonneg (add_nonneg (h.source_nonneg hk) ha)]
  have hJ (k : ℕ) (hk : k < R.M) : 0 ≤ C * A^2 * R.V₁ k + η :=
    add_nonneg (mul_nonneg (mul_nonneg h.C_nonneg (sq_nonneg _)) (h.variation k hk).2.1) h.mesh
  have he := R.glue (F := R.n) (f := fun _ => 0)
    (B := fun k => (1 + C) * R.charge A k + η) (J := fun k => C * A^2 * R.V₁ k + η)
    intervalIntegrable_const hJ piece (fun k hk => (h.restart k hk).1) hij hj hs ht hst
  simpa only [intervalIntegral.integral_zero, sub_zero, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    oscillation, sbar] using he

/-- (L4) for an arbitrary portion of a composite strip. The mesh term
inside a run scales with its length, while each restart costs at most η. -/
theorem evolution_between {i j : ℕ} (hij : i ≤ j) (hj : j < R.M)
    {s t : ℝ} (hs : s ∈ R.cell i) (ht : t ∈ R.cell j) (hst : s ≤ t) :
    |R.D j t - R.D i s - (∫ r in s..t, R.flux r)| ≤
      R.factor κ ρ C * R.star + R.error A η C := by
  let B (k : ℕ) :=
    C * (ρ * κ * R.star + R.duration * R.charge A k + (R.T (k+1) - R.T k) * η) + η
  have total : (∑ k ∈ Finset.range R.M, B k) =
      R.factor κ ρ C * R.star + R.error A η C := by
    unfold B factor error sbar duration
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum _ (R.charge A), ← Finset.sum_mul _ _ η,
      Finset.sum_range_sub]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [← total]
  refine R.glue (F := R.D) (J := fun _ => η) h.integrable (fun _ _ => h.mesh) ?_
    (fun k hk => (h.restart k hk).2) hij hj hs ht hst
  intro k hk x hx y hy hxy
  rw [R.flux_integral hk hx hy hxy]
  apply add_le_add_left _ η
  refine (h.change k hk x y hx.1 hxy hy.2).trans (mul_le_mul_of_nonneg_left ?_ h.C_nonneg)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (R.peak_le h.continuous hk) (mul_nonneg h.rate h.kappa))
    (h.weighted_integral_le hk hx hy hxy))
    (mul_le_mul_of_nonneg_right (sub_le_sub hy.2 hx.1) h.mesh)

/-- Either one-sided value can be used in (L1), in either time order. -/
theorem osc_traces {i j : ℕ} (hi : i < R.M) (hj : j < R.M)
    {s t : ℝ} (hs : s ∈ R.cell i) (ht : t ∈ R.cell j) :
    |R.n i s - R.n j t| ≤ R.oscillation A η C := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [abs_sub_comm]
    exact h.osc_between hij.le hj hs ht (R.between hij hj hs ht)
  · rcases le_total t s with hts | hst
    · exact h.osc_between le_rfl hi ht hs hts
    rw [abs_sub_comm]
    exact h.osc_between le_rfl hi hs ht hst
  exact h.osc_between hji.le hi ht hs (R.between hji hi ht hs)

theorem osc {s t : ℝ} (hs : s ∈ R.domain) (ht : t ∈ R.domain) :
    |R.net s - R.net t| ≤ R.oscillation A η C :=
  h.osc_traces (R.index_spec hs).1 (R.index_spec ht).1 (R.index_spec hs).2 (R.index_spec ht).2

theorem evolution {s t : ℝ} (hs : s ∈ R.domain) (ht : t ∈ R.domain) (hst : s < t) :
    |R.width t - R.width s - (∫ r in s..t, R.theta r * R.net r)| ≤
      R.factor κ ρ C * R.star + R.error A η C := by
  obtain ⟨hi, hx⟩ := R.index_spec hs
  obtain ⟨hj, hy⟩ := R.index_spec ht
  have hij : R.index s ≤ R.index t := le_of_not_gt fun hlt =>
    hst.not_ge (R.between hlt hi hy hx)
  exact h.evolution_between hij hj hx hy hst.le

/-- Package the composite bounds for the endpoint argument of Strip. -/
theorem control_of_absorb (ha : 4 * R.factor κ ρ C * C ≤ c) :
    StripControl R.width R.net R.theta (R.T 0) (R.T R.M) R.star c C
      (R.oscillation A η C) (R.error A η C) (R.factor κ ρ C) := by
  have hC := h.c_pos.trans_le h.c_le
  have hhalf : R.factor κ ρ C ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ hC
    linarith only [ha, h.c_le, hC]
  have hη := h.mesh
  have hS := h.sbar_nonneg
  have hd : 0 ≤ R.duration := sub_nonneg.mpr R.time
  refine ⟨R.time, ?_, R.sup h.continuous, h.c_pos, ?_, ?_, ?_, ⟨?_, hhalf⟩, ha,
    h.integrable, fun _ hs _ ht => h.osc hs ht, fun _ hs _ ht hst => h.evolution hs ht hst⟩
  · intro t ht
    exact h.nonneg _ (R.index_spec ht).1 t (R.index_spec ht).2
  · intro t ht
    exact h.theta _ (R.index_spec ht).1 t (R.index_spec ht).2
  · unfold oscillation
    positivity
  · unfold error
    positivity
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC.le (mul_nonneg h.rate h.kappa))

end Estimates

/-- An admissible η₀ independent of the number and lengths of the runs.
The extra 1 allows zero crossing rate. -/
def threshold (ρ c C : ℝ) := c / (4 * C^2 * (ρ + 1))

theorem threshold_pos {ρ c C : ℝ} (hr : 0 ≤ ρ) (hc : 0 < c) (hC : c ≤ C) :
    0 < threshold ρ c C := by
  have := hc.trans_le hC
  unfold threshold
  positivity

namespace Estimates

variable {R : Runs} {A κ ρ η c C : ℝ} (h : R.Estimates A κ ρ η c C)
include h

theorem control (hsmall : R.M * κ ≤ threshold ρ c C) :
    StripControl R.width R.net R.theta (R.T 0) (R.T R.M) R.star c C
      (R.oscillation A η C) (R.error A η C) (R.factor κ ρ C) := by
  apply h.control_of_absorb
  have hC := h.c_pos.trans_le h.c_le
  have hr := h.rate
  have hk := h.kappa
  unfold threshold at hsmall
  have he := (le_div_iff₀ (by positivity : 0 < 4 * C^2 * (ρ + 1))).mp hsmall
  unfold factor
  linarith only [he, show 0 ≤ (R.M : ℝ) * κ * C^2 by positivity]

/-- (L2) and the compression bound of (L3) at the first outgoing trace. -/
theorem left (hsmall : R.M * κ ≤ threshold ρ c C) :
    R.star ≤ 2 * (R.D 0 (R.T 0) +
      C * R.duration * (|R.n 0 (R.T 0)| + R.oscillation A η C) + R.error A η C) ∧
    R.duration * (-R.n 0 (R.T 0)) ≤ 4 / c * (R.D 0 (R.T 0) + R.error A η C) +
      3 * R.duration * R.oscillation A η C := by
  simpa only [width, net, R.index_first, duration] using oneStrip_left (h.control hsmall)

/-- (L2) and the rarefaction bound of (L3) at the final incoming trace. -/
theorem right (hsmall : R.M * κ ≤ threshold ρ c C) :
    R.star ≤ 2 * (R.D (R.M-1) (R.T R.M) +
      C * R.duration * (|R.n (R.M-1) (R.T R.M)| + R.oscillation A η C) + R.error A η C) ∧
    R.duration * R.n (R.M-1) (R.T R.M) ≤ 4 / c * (R.D (R.M-1) (R.T R.M) + R.error A η C) +
      3 * R.duration * R.oscillation A η C := by
  simpa only [width, net, R.index_last, duration] using oneStrip_right (h.control hsmall)

end Estimates
end Runs
end Composite
end PeriodicEuler
end
end
