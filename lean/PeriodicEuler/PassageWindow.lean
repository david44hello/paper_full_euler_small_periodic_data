-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageCap

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Classical Topology
namespace PeriodicEuler
namespace PassageWindow
open PrefixLink.CrossingGeometry Family Diagram Crossings
open PassageCap

/-! The distance to a fixed cut decreases on each sound flight, after
orienting space by the direction of travel. Before t the test counts a
front already past the cut, including one just arriving. After t it counts
a front strictly before the cut. Their sum at t covers a neighbourhood of
every lift of the cut. -/

structure Test where
  t : ℝ
  m : ℝ
  ρ : ℝ
  v : ℝ
  B : ℝ
  speed : 0 < v
  radius : 0 < ρ
  scale : 1 ≤ B
  room : 1 ≤ v * B

variable (q : Test)
namespace Test

def window := Icc (q.t-q.B*q.ρ) (q.t+q.B*q.ρ)

def distTo (w : Bool) (x : ℝ) := if w then q.m-x else x-q.m

def back (u y : ℝ) : Prop := ∃ k : ℤ, q.v * (q.t-u) - q.ρ ≤ y - k ∧ y - k ≤ 0

def ahead (u y : ℝ) : Prop := ∃ k : ℤ, 0 < y - k ∧ y - k ≤ q.ρ - q.v * (u-q.t)

def sign (w : Bool) (u x : ℝ) : ℝ :=
  if u < q.t then -(if q.back u (q.distTo w x) then 1 else 0)
  else if q.ahead u (q.distTo w x) then 1 else 0

def payment (a T : ℝ) (f : Track) :=
  ∑ᶠ h ∈ hits T q.m f, if a + h ∈ q.window then |f.σ| else 0

def side (w : Bool) (z : ℝ) (f : Track) := q.distTo w (f.x z)

variable {q} {a T r u C : ℝ} {f : Track} {w : Bool}

theorem pay_pos (q : Test) (a T : ℝ) (f : Track) (fin : (hits T q.m f).Finite) :
    0 ≤ q.payment a T f := by
  rw [payment, finsum_mem_eq_finite_toFinset_sum _ fin]
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem pay (fin : (hits T q.m f).Finite) (hr : 0 < r) (he : r ≤ T)
    (hm : a+r ∈ q.window) {k : ℤ} (eq : q.side w r f = k) :
    |f.σ| ≤ q.payment a T f := by
  have hit : r ∈ hits T q.m f := by
    refine ⟨⟨hr,he⟩,?_⟩
    cases w with
    | true => exact (Int.fract_eq_fract.mpr ⟨k,eq⟩).symm
    | false => exact Int.fract_eq_fract.mpr ⟨k,eq⟩
  rw [payment, finsum_mem_eq_finite_toFinset_sum _ fin]
  have ht := Finset.single_le_sum (f := fun h => if a + h ∈ q.window then |f.σ| else 0)
    (fun _ _ => by split <;> positivity) (fin.mem_toFinset.mpr hit)
  rwa [ite_eq_left hm] at ht

theorem left {y : ℝ} (h : q.back u y) : q.t-q.B*q.ρ ≤ u := by
  obtain ⟨k,hk,hk'⟩ := h
  apply le_of_mul_le_mul_left _ q.speed
  linarith only [hk,hk',mul_le_mul_of_nonneg_right q.room q.radius.le]

theorem right {y : ℝ} (h : q.ahead u y) : u ≤ q.t+q.B*q.ρ := by
  obtain ⟨k,hk,hk'⟩ := h
  apply le_of_mul_le_mul_left _ q.speed
  linarith only [hk,hk',mul_le_mul_of_nonneg_right q.room q.radius.le]

theorem back_step (fin : (hits T q.m f).Finite)
    (motion : Relative q.v C T (fun z => q.side w z f))
    (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ T) (ht : a+u ≤ q.t) :
    (if q.back (a+u) (q.side w u f) then |f.σ| else 0) ≤
    (if q.back (a+r) (q.side w r f) then |f.σ| else 0) + q.payment a T f := by
  have cost := q.pay_pos a T f fin
  rcases hru.eq_or_lt with rfl | h
  · exact le_add_of_nonneg_right cost
  by_cases seen : q.back (a+u) (q.side w u f)
  · rw [ite_eq_left seen]
    obtain ⟨k,lo,hi⟩ := seen
    have ll := (motion.speed r u hr h hu).1
    have low : q.v * (q.t-(a+r)) - q.ρ ≤ q.side w r f - k := by linarith only [lo,ll]
    by_cases hx : q.side w r f ≤ k
    · rw [ite_eq_left (show q.back (a+r) (q.side w r f) from ⟨k,low,sub_nonpos.mpr hx⟩)]
      exact le_add_of_nonneg_right cost
    obtain ⟨z,hz,eq⟩ := intermediate_value_Ioc' h.le
      (motion.continuous.mono (Icc_subset_Icc hr hu))
      (show (k:ℝ) ∈ Ico (q.side w u f) (q.side w r f) from
        ⟨sub_nonpos.mp hi,lt_of_not_ge hx⟩)
    have hztime : a+z ∈ q.window := by
      have step : q.v * (u-z) ≤ q.side w z f - q.side w u f := by
        rcases hz.2.eq_or_lt with v|v
        · rw [v]; simp
        · exact (motion.speed z u (hr.trans hz.1.le) v hu).1
      have hpos := mul_nonneg (zero_le_one.trans q.scale) q.radius.le
      refine ⟨?_, by linarith only [hz.2,ht,hpos]⟩
      apply le_of_mul_le_mul_left _ q.speed
      change q.side w z f = _ at eq
      linarith only [eq,lo,step,mul_le_mul_of_nonneg_right q.room q.radius.le]
    exact (pay fin (hr.trans_lt hz.1) (hz.2.trans hu) hztime eq).trans
      (le_add_of_nonneg_left (by split <;> positivity))
  rw [ite_eq_right seen]
  split <;> positivity

theorem ahead_step (fin : (hits T q.m f).Finite)
    (motion : Relative q.v C T (fun z => q.side w z f))
    (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ T) (ht : q.t ≤ a+r) :
    (if q.ahead (a+r) (q.side w r f) then |f.σ| else 0) ≤
    (if q.ahead (a+u) (q.side w u f) then |f.σ| else 0) + q.payment a T f := by
  have cost := q.pay_pos a T f fin
  rcases hru.eq_or_lt with rfl | h
  · exact le_add_of_nonneg_right cost
  by_cases seen : q.ahead (a+r) (q.side w r f)
  · rw [ite_eq_left seen]
    obtain ⟨k,lo,hi⟩ := seen
    have ll := (motion.speed r u hr h hu).1
    have top : q.side w u f - k ≤ q.ρ - q.v * (a+u-q.t) := by linarith only [hi,ll]
    by_cases hx : k < q.side w u f
    · rw [ite_eq_left (show q.ahead (a+u) (q.side w u f) from ⟨k,sub_pos.mpr hx,top⟩)]
      exact le_add_of_nonneg_right cost
    obtain ⟨z,hz,eq⟩ := intermediate_value_Ioc' h.le
      (motion.continuous.mono (Icc_subset_Icc hr hu))
      (show (k:ℝ) ∈ Ico (q.side w u f) (q.side w r f) from
        ⟨not_lt.mp hx,sub_pos.mp lo⟩)
    have hztime : a+z ∈ q.window := by
      have step := (motion.speed r z hr hz.1 (hz.2.trans hu)).1
      have hpos := mul_nonneg (zero_le_one.trans q.scale) q.radius.le
      refine ⟨by linarith only [hz.1,ht,hpos],?_⟩
      apply le_of_mul_le_mul_left _ q.speed
      linarith only [eq,hi,step,mul_le_mul_of_nonneg_right q.room q.radius.le]
    exact (pay fin (hr.trans_lt hz.1) (hz.2.trans hu) hztime eq).trans
      (le_add_of_nonneg_left (by split <;> positivity))
  rw [ite_eq_right seen]
  split <;> positivity


theorem sign_start (q : Test) (w : Bool) {a : ℝ} (x : ℝ) (ha : a < q.t-q.B*q.ρ) :
    q.sign w a x = 0 := by
  have h : 0 ≤ q.B*q.ρ := mul_nonneg (zero_le_one.trans q.scale) q.radius.le
  simp only [sign, ite_eq_left (show a < q.t by linarith), ite_eq_right
    (show ¬ q.back a (q.distTo w x) from fun g => ha.not_ge (left g)), neg_zero]

theorem sign_end (q : Test) (w : Bool) {a : ℝ} (x : ℝ) (ha : q.t+q.B*q.ρ < a) :
    q.sign w a x = 0 := by
  have h : 0 ≤ q.B*q.ρ := mul_nonneg (zero_le_one.trans q.scale) q.radius.le
  simp only [sign, ite_eq_right (show ¬ a < q.t by linarith), ite_eq_right
    (show ¬ q.ahead a (q.distTo w x) from fun g => ha.not_ge (right g))]

theorem sign_bound (q : Test) (w : Bool) (a x : ℝ) :
    |q.sign w a x| ≤ if a ∈ q.window then (1:ℝ) else 0 := by
  split
  · unfold sign; split_ifs <;> norm_num
  next h =>
    rw [window,mem_Icc] at h
    rcases lt_or_ge a (q.t-q.B*q.ρ) with he|he
    · rw [q.sign_start w x he,abs_zero]
    rw [q.sign_end w x (lt_of_not_ge fun ha => h ⟨he,ha⟩),abs_zero]

theorem sign_pre (h : a+u < q.t) :
    q.sign w (a+u) (f.x u) * |f.σ| =
      -(if q.back (a+u) (q.side w u f) then |f.σ| else 0) := by
  simp [sign,side,h,ite_mul]; rfl

theorem sign_post (h : q.t ≤ a+u) :
    q.sign w (a+u) (f.x u) * |f.σ| =
      (if q.ahead (a+u) (q.side w u f) then |f.σ| else 0) := by
  simp [sign,side,h.not_gt,ite_mul]; rfl

theorem single (fin : (hits T q.m f).Finite)
    (motion : Relative q.v C T (fun z => q.side w z f))
    (ht : 0 ≤ T) (a : ℝ) :
    q.sign w a (f.x 0) * |f.σ| ≤ q.sign w (a+T) (f.x T) * |f.σ| + 2*q.payment a T f := by
  have cost := q.pay_pos a T f fin
  by_cases h : a < q.t
  · have h₀ := sign_pre (f := f) (w := w) (a := a) (u := 0) (q := q) (by simpa)
    rw [add_zero] at h₀
    rw [h₀]
    by_cases h' : a+T < q.t
    · have step := back_step fin motion le_rfl ht le_rfl h'.le
      rw [add_zero] at step
      rw [sign_pre h']
      linarith only [step,cost]
    rw [sign_post (not_lt.mp h')]
    split_ifs <;> linarith only [abs_nonneg f.σ,cost]
  have h₀ := sign_post (f := f) (w := w) (a := a) (u := 0) (q := q) (by simpa using not_lt.mp h)
  have step := ahead_step (a := a) fin motion le_rfl ht le_rfl (by simpa using not_lt.mp h)
  rw [add_zero] at h₀ step
  rw [h₀,sign_post ((not_lt.mp h).trans (le_add_of_nonneg_right ht))]
  linarith only [step,cost]



/-- The tested lift is free to vary. A velocity sign reversal changes
which of the two tests sees a given side of the spatial cut. -/
def observed (q : Test) (z : ℝ) (g : Front) :=
  if RunInput.liftAt z (g.x : Circle) ∈ Ioo (q.m-q.ρ) (q.m+q.ρ) then |g.σ| else 0

theorem classify {z x : ℝ} (w : Bool)
    (h : RunInput.liftAt z (x : Circle) ∈ Ioo (q.m-q.ρ) (q.m+q.ρ)) :
    q.back q.t (q.distTo w x) ∨ q.ahead q.t (q.distTo w x) := by
  let y := RunInput.liftAt z (x : Circle)
  have eq : (y : Circle) = (x : Circle) := AddCircle.coe_equivIoc (a := z)
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp eq)
  change (k:ℤ) • (1:ℝ) = -y+x at hk
  rw [zsmul_eq_mul,mul_one] at hk
  change y ∈ Ioo _ _ at h
  obtain ⟨j,hj⟩ : ∃ j : ℤ, q.distTo w x - j = q.distTo w y := by
    cases w
    · exact ⟨k,by simp only [distTo, Bool.false_eq_true, ↓reduceIte]; linarith⟩
    · exact ⟨-k,by simp only [distTo, ↓reduceIte,Int.cast_neg]; linarith⟩
  have hsmall : q.distTo w x - j ∈ Icc (-q.ρ) q.ρ := by
    rw [hj]; unfold distTo
    split <;> constructor <;> linarith only [h.1,h.2]
  rcases le_or_gt (q.distTo w x - j) 0 with hle|hlt
  · exact Or.inl ⟨j,by simpa using hsmall.1,hle⟩
  exact Or.inr ⟨j,hlt,by simpa using hsmall.2⟩

theorem single_observed (fin : (hits T q.m f).Finite)
    (motion : Relative q.v C T (fun z => q.side w z f)) (hu : u ∈ Ioo 0 T)
    (time : q.t = a+u) (z : ℝ) :
    q.sign w a (f.x 0) * |f.σ| + q.observed z (snapshot u f) ≤
    q.sign w (a+T) (f.x T) * |f.σ| + 2*q.payment a T f := by
  have early := back_step fin motion le_rfl hu.1.le hu.2.le time.ge
  have late := ahead_step fin motion hu.1.le hu.2.le le_rfl time.le
  have h₀ := sign_pre (f := f) (w := w) (a := a) (u := 0) (q := q) (by linarith only [hu.1,time])
  rw [add_zero] at h₀ early
  rw [h₀,sign_post (by linarith only [hu.2,time] : q.t ≤ a+T)]
  have hobs : q.observed z (snapshot u f) ≤
      (if q.back (a+u) (q.side w u f) then |f.σ| else 0) +
      (if q.ahead (a+u) (q.side w u f) then |f.σ| else 0) := by
    unfold observed
    split
    next h =>
      change RunInput.liftAt z (f.x u : Circle) ∈ Ioo (q.m-q.ρ) (q.m+q.ρ) at h
      change |f.σ| ≤ _
      have seen := classify w h
      rw [time] at seen
      rcases seen with hs|hs
      · rw [ite_eq_left (show q.back (a+u) (q.side w u f) from hs)]
        exact le_add_of_nonneg_right (by split <;> positivity)
      · rw [ite_eq_left (show q.ahead (a+u) (q.side w u f) from hs)]
        exact le_add_of_nonneg_left (by split <;> positivity)
    split_ifs <;> positivity
  linarith only [early,late,hobs]

theorem sign_rep (q : Test) (w : Bool) (a x : ℝ) :
    q.sign w a (Int.fract x) = q.sign w a x := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, q.distTo w (Int.fract x) = q.distTo w x + k := by
    cases w
    · exact ⟨-⌊x⌋,by simp only [distTo,Int.fract,Int.cast_neg,Bool.false_eq_true,↓reduceIte]; ring⟩
    · exact ⟨⌊x⌋,by simp only [distTo,Int.fract,↓reduceIte]; ring⟩
  have shift (P : ℝ → Prop) :
      (∃ j : ℤ, P (q.distTo w (Int.fract x) - j)) ↔ (∃ j : ℤ, P (q.distTo w x - j)) := by
    rw [hk]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j-k, by rw [Int.cast_sub]; convert h using 1; ring⟩
    · rintro ⟨j,h⟩
      exact ⟨j+k, by rw [Int.cast_add]; convert h using 1; ring⟩
  have pre : q.back a (q.distTo w (Int.fract x)) ↔ q.back a (q.distTo w x) :=
    shift (fun y => q.v * (q.t-a) - q.ρ ≤ y ∧ y ≤ 0)
  have post : q.ahead a (q.distTo w (Int.fract x)) ↔ q.ahead a (q.distTo w x) :=
    shift (fun y => 0 < y ∧ y ≤ q.ρ - q.v * (a-q.t))
  simp only [sign,pre,post]


end Test
end PassageWindow
end PeriodicEuler
end
end
