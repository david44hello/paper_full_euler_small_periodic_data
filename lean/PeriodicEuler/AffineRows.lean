-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FrontConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace AffineRows
open FrontConvergence

set_option autoImplicit false

/-! §2.3. On each flight the states are fixed. Keep one lift of every
moving front, so that even a flight winding around the circle several
times needs just one term per jump. Adjacent flights represent the same
profile almost everywhere at their common time. -/

/-- Signed count of the translates of a jump at p passed by x, normalized
to be the usual right-continuous step for p and x in the first period. -/
def level (p x : ℝ) : ℝ := (⌊x - p⌋ : ℝ) + 1

theorem level_eq_step {p x : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    level p x = if p ≤ x then 1 else 0 := by
  unfold level
  split
  · have he : ⌊x - p⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨by linarith, by linarith [hp.1, hx.2]⟩
    simp [he]
  · have he : ⌊x - p⌋ = -1 := Int.floor_eq_iff.mpr (by
      push_cast
      constructor <;> linarith [hp.2, hx.1])
    simp [he]

private theorem level_int (p : ℝ) : IntervalIntegrable (level p) volume 0 1 := by
  apply Monotone.intervalIntegrable
  intro x y h
  exact add_le_add_left (Int.cast_le.mpr (Int.floor_mono (show x-p ≤ y-p by linarith))) _

private theorem fract_int (p : ℝ) :
    IntervalIntegrable (fun x => Int.fract (x-p)) volume 0 1 := by
  have h : (fun x => Int.fract (x-p)) = fun x => x-p+1 - level p x := by
    funext x
    unfold Int.fract level
    ring
  rw [h]
  exact ((show Continuous (fun x : ℝ => x-p+1) by fun_prop).intervalIntegrable _ _).sub
    (level_int p)

private theorem level_integral (p q : ℝ) :
    (∫ x in (0 : ℝ)..1, level p x - level q x) = q-p := by
  have shift (r : ℝ) :
      (∫ x in (0 : ℝ)..1, Int.fract (x-r)) = ∫ x in (0 : ℝ)..1, Int.fract x := by
    rw [intervalIntegral.integral_comp_sub_right, show 1-r = 0-r+1 by ring,
      (Int.fract_periodic ℝ).intervalIntegral_add_eq (0-r) 0, zero_add]
  have he (x : ℝ) : level p x - level q x =
      (q-p) - (Int.fract (x-p) - Int.fract (x-q)) := by
    unfold level Int.fract
    ring
  simp only [he]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((fract_int p).sub (fract_int q)),
    intervalIntegral.integral_sub (fract_int p) (fract_int q), shift, shift,
    intervalIntegral.integral_const]
  simp

private theorem level_abs_of_le {p q : ℝ} (h : p ≤ q) :
    (∫ x in (0 : ℝ)..1, |level p x - level q x|) = |p-q| := by
  have hn (x : ℝ) : 0 ≤ level p x - level q x := by
    apply sub_nonneg.mpr
    exact add_le_add_left (Int.cast_le.mpr (Int.floor_mono (show x-q ≤ x-p by linarith))) _
  simp only [abs_of_nonneg (hn _), level_integral, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

/-- Exact integrated displacement of one jump, with multiplicity across
the seam. The position is a lift in ℝ and may move in either direction. -/
theorem moving_jump (p q : ℝ) (d : State) :
    (∫ x in (0 : ℝ)..1, ‖level p x • d - level q x • d‖) = |p-q| * ‖d‖ := by
  simp only [← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [intervalIntegral.integral_mul_const]
  rcases le_total p q with h | h
  · rw [level_abs_of_le h]
  · simp_rw [abs_sub_comm (level p _) (level q _)]
    rw [level_abs_of_le h, abs_sub_comm q p]

variable {n : ℕ} {W : Flow} {s a b u v : ℝ}

/-- Fixed state and fixed increments, evaluated at the current lifts.
For an ordinary front the increment is its right state minus its left state. -/
def row (c : State) (d : Fin n → State) (p : Fin n → ℝ) : Profile :=
  fun x => c + ∑ i, level (p i) x • d i

/-- When the flight is cut at seam passages one may supply the usual
step profile, even when some fronts coincide at either endpoint. -/
theorem row_eq_steps (c : State) (d : Fin n → State) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    row c d p =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x => c + ∑ i, if p i ≤ x then d i else 0 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  unfold row
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [level_eq_step (hp i) hx]
  split <;> simp

private theorem term_int (p : ℝ) (d : State) :
    IntegrableOn (fun x => level p x • d) (Ioc (0 : ℝ) 1) :=
  (level_int p).1.smul_const d

/-- Sum the areas swept by the jumps. No separation or ordering of
the swept regions is needed. -/
theorem row_gap {U V : Profile} {c : State} {d : Fin n → State} {p q : Fin n → ℝ}
    (hU : U =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] row c d p)
    (hV : V =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] row c d q) :
    gap 0 1 U V ≤ ∑ i, |p i - q i| * ‖d i‖ := by
  let g (i : Fin n) (x : ℝ) := ‖level (p i) x • d i - level (q i) x • d i‖
  have hi (i : Fin n) : Integrable (g i) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((term_int _ _).sub (term_int _ _)).norm
  unfold gap
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, ∑ i, g i x := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => dist_nonneg)
        (integrable_finsetSum _ fun i _ => hi i) ?_
      filter_upwards [hU, hV] with x hx hy
      rw [hx, hy, row, row, dist_eq_norm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact moving_jump _ _ _

/-- One closed flight in absolute time. The endpoint identities are
almost everywhere in space, allowing the fronts to change at an event.
Each lifted path has its own finite Lipschitz bound. -/
structure Flight (W : Flow) (a b : ℝ) where
  ordered : a ≤ b
  m : ℕ
  c : State
  d : Fin m → State
  pos : ℝ → Fin m → ℝ
  speed : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ speed i
  travel : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ i,
    |pos u i - pos v i| ≤ speed i * |u-v|
  trace : ∀ t ∈ Icc a b, W t =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] row c d (pos t)

namespace Flight

/-- For affine motion take the actual absolute speeds. At time τ the
chosen lifts are the x coordinates of the fronts. -/
def affine (hab : a ≤ b) (τ : ℝ) (c : State) (f : Fin n → Front)
    (h : ∀ t ∈ Icc a b, W t =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      row c (fun i => (f i).right - (f i).left)
        (fun i => (f i).x + (t-τ) * (f i).speed)) : Flight W a b where
  ordered := hab
  m := n
  c := c
  d i := (f i).right - (f i).left
  pos t i := (f i).x + (t-τ) * (f i).speed
  speed i := |(f i).speed|
  nonneg _ := abs_nonneg _
  travel := by
    intro u _ v _ i
    rw [add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right, abs_mul, mul_comm]
  trace := h

variable (f : Flight W a b)

def rate : ℝ := ∑ i, f.speed i * ‖f.d i‖

theorem rate_nonneg : 0 ≤ f.rate :=
  Finset.sum_nonneg fun i _ => mul_nonneg (f.nonneg i) (norm_nonneg _)

include f in
theorem integrable (hu : u ∈ Icc a b) : IntervalIntegrable (W u) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_congr_fun_ae (f.trace u hu)]
  exact Integrable.add (integrableOn_const (C := f.c))
    (integrable_finsetSum _ fun i _ => term_int (f.pos u i) (f.d i))

theorem gap_le (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    gap 0 1 (W u) (W v) ≤ f.rate * |u-v| := by
  refine (row_gap (f.trace u hu) (f.trace v hv)).trans ?_
  rw [rate, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (f.travel u hu v hv i) (norm_nonneg _)).trans_eq
    (by ring)

end Flight

/-- Finite concatenation on a closed time interval. Both descriptions at
each event time agree almost everywhere with W there. The number of
fronts, their states and their speeds can all change at the event. -/
inductive Flights (W : Flow) (s : ℝ) : ℝ → Type where
  | single {b : ℝ} (f : Flight W s b) : Flights W s b
  | snoc {a b : ℝ} (prev : Flights W s a) (f : Flight W a b) : Flights W s b

namespace Flights

/-- Largest sum of speed bounds times jump sizes on any one flight. -/
def rate : {b : ℝ} → Flights W s b → ℝ
  | _, .single f => f.rate
  | _, .snoc prev f => max prev.rate f.rate

/-- Add the flight rates weighted by the time spent on each flight
between u and v. At a cut a, clip both arguments to each side. -/
def cost : {b : ℝ} → Flights W s b → ℝ → ℝ → ℝ
  | _, .single f, u, v => f.rate * (v-u)
  | _, .snoc (a := a) prev f, u, v =>
      prev.cost (min u a) (min v a) + f.rate * (max v a - max u a)

variable (fs : Flights W s b)

theorem rate_nonneg : 0 ≤ fs.rate := by
  cases fs with
  | single f => exact f.rate_nonneg
  | snoc prev f => exact f.rate_nonneg.trans (le_max_right _ _)

include fs in
theorem ordered : s ≤ b := by
  induction fs with
  | single f => exact f.ordered
  | snoc _ f ih => exact ih.trans f.ordered

include fs in
theorem integrable (hu : u ∈ Icc s b) : IntervalIntegrable (W u) volume 0 1 := by
  induction fs with
  | single f => exact f.integrable hu
  | @snoc a _ prev f ih =>
    rcases le_total u a with h | h
    · exact ih ⟨hu.1, h⟩
    · exact f.integrable ⟨h, hu.2⟩

private theorem split_gap (huv : u ≤ v)
    (hu : IntervalIntegrable (W u) volume 0 1)
    (ha : IntervalIntegrable (W a) volume 0 1)
    (hv : IntervalIntegrable (W v) volume 0 1) :
    gap 0 1 (W u) (W v) ≤ gap 0 1 (W (min u a)) (W (min v a)) +
      gap 0 1 (W (max u a)) (W (max v a)) := by
  rcases le_total v a with h | h
  · simp [min_eq_left h, min_eq_left (huv.trans h), max_eq_right h,
      max_eq_right (huv.trans h), gap]
  rcases le_total a u with k | k
  · simp [min_eq_right k, min_eq_right (k.trans huv), max_eq_left k,
      max_eq_left (k.trans huv), gap]
  rw [min_eq_left k, min_eq_right h, max_eq_right k, max_eq_left h]
  have hi {p q : Profile} (hp : IntervalIntegrable p volume 0 1)
      (hq : IntervalIntegrable q volume 0 1) :
      IntervalIntegrable (fun x => dist (p x) (q x)) volume 0 1 := by
    simp only [dist_eq_norm]
    exact (hp.sub hq).norm
  unfold gap
  rw [← intervalIntegral.integral_add (hi hu ha) (hi ha hv)]
  exact intervalIntegral.integral_mono_on zero_le_one (hi hu hv)
    ((hi hu ha).add (hi ha hv)) fun _ _ => dist_triangle _ _ _

/-- Sum across the events strictly between two arbitrary observation
times, then bound by the maximum rate times the total elapsed time. -/
theorem bounds (hu : u ∈ Icc s b) (hv : v ∈ Icc s b) (huv : u ≤ v) :
    gap 0 1 (W u) (W v) ≤ fs.cost u v ∧ fs.cost u v ≤ fs.rate * (v-u) := by
  induction fs generalizing u v with
  | single f =>
    exact ⟨by simpa only [cost, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] using
      f.gap_le hu hv, le_rfl⟩
  | @snoc a b prev f ih =>
    have left {t : ℝ} (ht : t ∈ Icc s b) : min t a ∈ Icc s a :=
      ⟨le_min ht.1 prev.ordered, min_le_right _ _⟩
    have right {t : ℝ} (ht : t ∈ Icc s b) : max t a ∈ Icc a b :=
      ⟨le_max_right _ _, max_le ht.2 f.ordered⟩
    have hl : min u a ≤ min v a := min_le_min huv le_rfl
    have hr : max u a ≤ max v a := max_le_max huv le_rfl
    obtain ⟨gl, cl⟩ := ih (left hu) (left hv) hl
    have gr := f.gap_le (right hu) (right hv)
    rw [abs_of_nonpos (sub_nonpos.mpr hr), neg_sub] at gr
    have h := snoc prev f
    rw [cost, rate]
    refine ⟨(split_gap huv (h.integrable hu) (f.integrable ⟨le_rfl, f.ordered⟩)
      (h.integrable hv)).trans (add_le_add gl gr), ?_⟩
    refine (add_le_add (cl.trans (mul_le_mul_of_nonneg_right (le_max_left _ f.rate)
      (sub_nonneg.mpr hl))) (mul_le_mul_of_nonneg_right (le_max_right prev.rate _)
        (sub_nonneg.mpr hr))).trans_eq ?_
    rw [← mul_add]
    congr 1
    linarith only [min_add_max u a, min_add_max v a]

theorem gap_le (hu : u ∈ Icc s b) (hv : v ∈ Icc s b) :
    gap 0 1 (W u) (W v) ≤ fs.rate * |u-v| := by
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact (fs.bounds hu hv h).1.trans (fs.bounds hu hv h).2
  · have he : gap 0 1 (W u) (W v) = gap 0 1 (W v) (W u) := by
      simp only [gap, dist_comm]
    rw [he, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (fs.bounds hv hu h).1.trans (fs.bounds hv hu h).2

/-- Cover a comparison window by N whole periods starting at its left
endpoint. Spatial integrability follows from the finite rows. -/
theorem window_gap {l r : ℝ} {N : ℕ} (hlr : l ≤ r) (hlen : r-l ≤ (N : ℝ))
    (hu : u ∈ Icc s b) (hv : v ∈ Icc s b)
    (pu : Function.Periodic (W u) 1) (pv : Function.Periodic (W v) 1) :
    gap l r (W u) (W v) ≤ (N * fs.rate) * |u-v| := by
  have per : Function.Periodic (fun x => dist (W u x) (W v x)) 1 := by
    intro x
    simp only [pu x, pv x]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => dist (W u x) (W v x)) volume a b := by
    apply per.intervalIntegrable₀ one_ne_zero
    simp only [dist_eq_norm]
    exact ((fs.integrable hu).sub (fs.integrable hv)).norm
  calc
    _ ≤ gap l (l + N) (W u) (W v) :=
      intervalIntegral.integral_mono_interval le_rfl hlr (by linarith)
        (ae_of_all _ fun _ => dist_nonneg) (hi _ _)
    _ = N * gap 0 1 (W u) (W v) := by
      have eq := per.intervalIntegral_add_zsmul_eq (N : ℤ) l hi
      rw [per.intervalIntegral_add_eq l 0] at eq
      simpa [gap, zsmul_eq_mul] using eq
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (fs.gap_le hu hv) (Nat.cast_nonneg _)

/-- Translate from absolute flight times to the elapsed time of a line
comparison starting at s. The constant is specific to this finite run. -/
theorem timeLip (flights : Flights W s (s+1))
    (periodic : ∀ t ∈ Icc s (s+1), Function.Periodic (W t) 1)
    {l r : ℝ} (hlr : l ≤ r) : TimeLip (fun τ => W (s+τ)) l r := by
  refine ⟨(⌈r-l⌉₊ : ℝ) * flights.rate, mul_nonneg (Nat.cast_nonneg _) flights.rate_nonneg, ?_⟩
  have mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : s+t ∈ Icc s (s+1) :=
    ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 _⟩
  intro u hu v hv
  simpa only [add_sub_add_left_eq_sub] using
    flights.window_gap hlr (Nat.le_ceil (r-l)) (mem hu) (mem hv)
      (periodic _ (mem hu)) (periodic _ (mem hv))

/-- The timeLip field of RunInput.Path, using only the periodicity
already provided by its small field. -/
theorem path_timeLip {G : Gas} {base : State} {L : Localize.LineSolver G base}
    {r : OneStep.Run} (flights : Flights r.profile s (s+1))
    (small : ∀ τ ∈ Icc (0 : ℝ) 1, Small base (r.profile (s+τ)) L.smallRadius) :
    TimeLip (fun τ => r.profile (s+τ)) (start L) (finish L) := by
  apply flights.timeLip _ (by unfold start finish; linarith [L.speed_nonneg])
  intro t ht
  have h : t-s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  simpa only [add_sub_cancel] using (small (t-s) h).1.1

end Flights
end AffineRows
end PeriodicEuler
end
end
