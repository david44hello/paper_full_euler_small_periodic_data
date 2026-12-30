-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LSC

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace OneStep

/-! Lemma 5.2. The parameters b and l are the initial sound and contact caps.
The same c ≥ 1 can dominate the constants in the auxiliary estimates. -/

structure Scale (b l c : ℝ) : Prop where
  pos : 0 < b
  nonneg : 0 ≤ l
  one : 1 ≤ c
  small : 132 * c * (b + l) ≤ 1

variable {b l c a k e : ℝ}

theorem Scale.size (h : Scale b l c) : b + l ≤ 1 := by
  linarith only [h.small, mul_le_mul_of_nonneg_right h.one (add_nonneg h.pos.le h.nonneg)]

theorem Scale.square (h : Scale b l c) : b ^ 2 ≤ b := by
  have hb : b ≤ 1 := (le_add_of_nonneg_right h.nonneg).trans h.size
  simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hb h.pos.le

/-- The smallness needed by Lemma 2.4 is checked at the enlarged caps. -/
theorem Scale.enlarged (h : Scale b l c) :
    3 * b + (3 * l + 2 * b ^ 2) ≤ 5 * (b + l) := by
  linarith only [h.square, h.nonneg]

/-- Both caps used below give increments bounded by these two quantities. -/
theorem Scale.gains (h : Scale b l c) :
    33 * c * (l + b ^ 2) * b ≤ b / 4 ∧ 33 * c * b ^ 3 ≤ b ^ 2 / 4 := by
  have hc : 0 ≤ c := zero_le_one.trans h.one
  have ha : 132 * c * (l + b ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [h.square] : l + b ^ 2 ≤ b + l)
      (by positivity)).trans h.small
  have hk : 132 * c * b ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.nonneg) (by positivity)).trans h.small
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha h.pos.le]
  · linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg b)]

/-- Stage zero is the sampled data. Number the interactions in execution order,
including consecutive interactions at the same physical time. Only the stage
observed at t has to correspond to the spatial profile at t. -/
structure Run where
  last : ℕ
  A : ℕ → ℝ
  K : ℕ → ℝ
  stage : ℝ → Fin (last + 1)
  profile : Flow

namespace Run

def sound (r : Run) (t : ℝ) := r.A (r.stage t)
def contacts (r : Run) (t : ℝ) := r.K (r.stage t)

def Fits (r : Run) (a k : ℝ) (j : ℕ) : Prop := r.A j ≤ a ∧ r.K j ≤ k

/-- Upper bounds for the two net increases, allowing arbitrary cancellation. -/
def Gain (r : Run) (c a k : ℝ) (i j : ℕ) : Prop :=
  r.A j ≤ r.A i + c * (k + a ^ 2) * a ∧ r.K j ≤ r.K i + c * a ^ 3

/-- The only use of the local solver estimate is at a single interaction
whose incoming state satisfies the narrow bounds. -/
def Single (r : Run) (c b l : ℝ) : Prop :=
  ∀ j < r.last, r.Fits (2*b) (2*l + b^2) j → r.Gain c (2*b) (2*l + b^2) j (j+1)

/-- The part of Lemma 2.4(ii) used here. It suffices to bound increases
up to the specified stage, with no requirement on later interactions. -/
def UnitBound (r : Run) (c a k : ℝ) : Prop :=
  ∀ j ≤ r.last, 0 < j → (∀ i ≤ j, r.Fits a k i) → r.Gain c a k 0 j

/-- The two upper estimates in Lemma 2.6(i) on one period. -/
def Sample (r : Run) (a k e : ℝ) : Prop := r.Fits (a + e) (k + e) 0

/-- Keep both the strict bootstrap and the sharper additive estimates. -/
structure Bounds (r : Run) (b l c a k e : ℝ) (j : ℕ) : Prop where
  sound : r.A j < 2*b
  contacts : r.K j < 2*l + b^2
  sharp : r.Fits (a + 33*c*(l + b^2)*b + e) (k + 33*c*b^3 + e) j

variable {r : Run} {j : ℕ}

theorem Bounds.narrow (h : r.Bounds b l c a k e j) :
    r.Fits (2*b) (2*l + b^2) j := ⟨h.sound.le, h.contacts.le⟩

theorem widen (hb : 0 ≤ b) (hl : 0 ≤ l) (h : r.Fits (2*b) (2*l + b^2) j) :
    r.Fits (3*b) (3*l + 2*b^2) j :=
  ⟨by linarith only [h.1, hb], by linarith only [h.2, hl, sq_nonneg b]⟩

/-- Even the putative first offending interaction ends inside the enlarged
bounds. No application of Lemma 2.4 is used to prove this. -/
theorem Single.enlarge (h : Single r c b l) (hs : Scale b l c) (hj : j < r.last)
    (hin : r.Fits (2*b) (2*l + b^2) j) :
    r.Fits (3*b) (3*l + 2*b^2) (j+1) := by
  obtain ⟨ha, hk⟩ := h j hj hin
  have hc := zero_le_one.trans hs.one
  have hb := hs.pos.le
  have hl := hs.nonneg
  constructor
  · linarith only [ha, hin.1, hs.gains.1, hb, mul_nonneg (mul_nonneg hc hl) hb,
      mul_nonneg hc (pow_nonneg hb 3)]
  · linarith only [hk, hin.2, hs.gains.2, hl, sq_nonneg b, mul_nonneg hc (pow_nonneg hb 3)]

/-- Apply the prefix estimate through j and add the sampling error just once. -/
theorem UnitBound.sharp (h : UnitBound r c (3*b) (3*l + 2*b^2)) (hs : Scale b l c)
    (h₀ : r.Sample a k e) (hj : j ≤ r.last)
    (pre : ∀ i ≤ j, r.Fits (3*b) (3*l + 2*b^2) i) :
    r.Fits (a + 33*c*(l + b^2)*b + e) (k + 33*c*b^3 + e) j := by
  have hc := zero_le_one.trans hs.one
  have hb := hs.pos.le
  have hl := hs.nonneg
  have h₁ := mul_nonneg (mul_nonneg hc hl) hb
  have h₂ := mul_nonneg hc (pow_nonneg hb 3)
  rcases (Nat.zero_le j).eq_or_lt with hz | hp
  · subst j
    exact ⟨by linarith only [h₀.1, h₁, h₂], by linarith only [h₀.2, h₂]⟩
  obtain ⟨ha, hk⟩ := h j hj hp pre
  exact ⟨by linarith only [ha, h₀.1, h₁], by linarith only [hk, h₀.2, h₂]⟩

/-- Finite induction on the interaction order. At a candidate first failure
all *earlier* stages satisfy the narrow bounds. Enlarge at the last event,
apply Lemma 2.4 only through that event, and recover strict inequalities.
This includes the initial stage and runs with no interactions or l = 0. -/
theorem bootstrap (hs : Scale b l c) (ha : a ≤ b) (hk : k ≤ l) (he : e ≤ b^2 / 2)
    (h₀ : r.Sample a k e) (single : r.Single c b l)
    (unit : r.UnitBound c (3*b) (3*l + 2*b^2)) :
    ∀ j ≤ r.last, r.Bounds b l c a k e j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have earlier (i : ℕ) (hi : i < j) : r.Fits (2*b) (2*l + b^2) i :=
      (ih i hi (hi.le.trans hj)).narrow
    have pre (i : ℕ) (hi : i ≤ j) : r.Fits (3*b) (3*l + 2*b^2) i := by
      rcases hi.eq_or_lt with h | h
      · subst i
        cases j with
        | zero =>
          exact widen hs.pos.le hs.nonneg
            ⟨by linarith only [h₀.1, ha, he, hs.square, hs.pos],
             by linarith only [h₀.2, hk, he, hs.nonneg, sq_nonneg b]⟩
        | succ n => exact single.enlarge hs hj (earlier n (Nat.lt_succ_self n))
      · exact widen hs.pos.le hs.nonneg (earlier i h)
    have sharp := unit.sharp hs h₀ hj pre
    exact ⟨by linarith only [sharp.1, ha, hs.gains.1, he, hs.square, hs.pos],
      by linarith only [sharp.2, hk, hs.gains.2, he, hs.nonneg, pow_pos hs.pos 2], sharp⟩

/-- Scalar consequences of the three cases of Lemma 2.1. Here x,y are
incoming magnitudes and dA,dK are the net increments in the whole period.
The simplified solver also satisfies these bounds. -/
inductive Interaction (c a k dA dK : ℝ) : Prop where
  | contact (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x ≤ a) (hk : y ≤ k)
      (sound : dA ≤ c * y * x) (contacts : dK ≤ c * y * x^3)
  | sounds (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x+y ≤ a)
      (kind : z = x+y ∨ z = x^2+y^2)
      (sound : dA ≤ c * x * y * z) (contacts : dK ≤ c * x * y * z)

/-- For a contact crossing keep the contact factor in the sound estimate.
For sound pairs even the different-family fourth order term is at most cubic. -/
theorem Single.of_interactions (hs : Scale b l c)
    (solver : ∀ i < r.last, r.Fits (2*b) (2*l + b^2) i →
      Interaction c (r.A i) (r.K i) (r.A (i+1) - r.A i) (r.K (i+1) - r.K i)) :
    r.Single c b l := by
  have hb := hs.pos.le
  have hl := hs.nonneg
  have hc := zero_le_one.trans hs.one
  have hsmall : 2*(b + l) ≤ 1 := by
    linarith only [hs.small, mul_le_mul_of_nonneg_right hs.one (add_nonneg hb hl)]
  have ha : 2*b ≤ 1 := by linarith only [hsmall, hl]
  have hk : 2*l + b^2 ≤ 1 := by linarith only [hsmall, hs.square, hb]
  intro i hi hin
  unfold Gain
  rw [← sub_le_iff_le_add', ← sub_le_iff_le_add']
  cases solver i hi hin with
  | contact x y hx hy hxa hyk hA hK =>
    have h₁ := hxa.trans hin.1
    have h₂ := hyk.trans hin.2
    refine ⟨hA.trans ?_, hK.trans ?_⟩
    · have hy' := h₂.trans (le_add_of_nonneg_right (sq_nonneg (2*b)))
      gcongr
    · calc
        _ ≤ c * 1 * (2*b)^3 := by
          have hy' := h₂.trans hk
          gcongr
        _ = _ := by rw [mul_one]
  | sounds x y z hx hy hxy kind hA hK =>
    have hsum := hxy.trans hin.1
    have hx' := (le_add_of_nonneg_right hy).trans hsum
    have hy' := (le_add_of_nonneg_left hx).trans hsum
    have hz : z ≤ 2*b := by
      rcases kind with rfl | rfl
      · exact hsum
      · exact (add_le_add (sq_le hx (hx'.trans ha)) (sq_le hy (hy'.trans ha))).trans hsum
    have bound : c * x * y * z ≤ c * (2*b)^3 := calc
      _ ≤ c * x * y * (2*b) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ c * (2*b) * (2*b) * (2*b) := by gcongr
      _ = _ := by ring
    refine ⟨(hA.trans bound).trans ?_, hK.trans bound⟩
    linarith only [mul_nonneg (mul_nonneg hc (by positivity : 0 ≤ 2*l + b^2)) hb]

/-- Telescope the net increments against majorants N,M for changes from
superposition. Only sums on prefixes satisfying the caps are needed. -/
theorem UnitBound.of_sums {N M : ℕ → ℝ}
    (event : ∀ i < r.last, r.A (i+1) - r.A i ≤ N i ∧ r.K (i+1) - r.K i ≤ M i)
    (unit : ∀ j ≤ r.last, 0 < j → (∀ i ≤ j, r.Fits a k i) →
      (∑ i ∈ Finset.range j, N i) ≤ c * (k + a^2) * a ∧
      (∑ i ∈ Finset.range j, M i) ≤ c * a^3) :
    r.UnitBound c a k := by
  intro j hj hpos caps
  have step (i : ℕ) (hi : i ∈ Finset.range j) :=
    event i ((Finset.mem_range.mp hi).trans_le hj)
  have sound := Finset.sum_le_sum (fun i hi => (step i hi).1)
  have contacts := Finset.sum_le_sum (fun i hi => (step i hi).2)
  rw [Finset.sum_range_sub r.A] at sound
  rw [Finset.sum_range_sub r.K] at contacts
  obtain ⟨ha, hk⟩ := unit j hj hpos caps
  exact ⟨by linarith only [sound, ha], by linarith only [contacts, hk]⟩

end Run

/-- Variation of any continuous observable passes to the limit. Convergence
in measure on one period suffices. Variation bounds along arbitrarily fine
meshes suffice, possibly on different subsequences for different observables. -/
theorem varLe_limit {v : ℕ → Profile} {u : Profile} {q : ℕ → ℝ} {d : ℝ}
    {X : Type*} [MetricSpace X] {f : State → X} (hf : Continuous f)
    (hu : PeriodBV u) (hp : ∀ᶠ n in atTop, Function.Periodic (v n) 1)
    (hv : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) v atTop u)
    (hq : Tendsto q atTop (𝓝 d)) (hb : ∃ᶠ n in atTop, VarLe (f ∘ v n) (q n)) :
    VarLe (f ∘ u) d := by
  obtain ⟨ψ, hψ, hgood⟩ := exists_seq_forall_of_frequently (hb.and_eventually hp)
  obtain ⟨φ, hφ, ha⟩ := (hv.comp hψ).exists_seq_tendsto_ae
  let σ := ψ ∘ φ
  have line := ae_tendsto_of_periodic_Icc (F := fun n => v (σ n))
    (Eventually.of_forall fun n => (hgood (φ n)).2) hu.1 ha
  have lim : Tendsto (fun n => q (σ n)) atTop (𝓝 d) :=
    hq.comp (hψ.comp hφ.tendsto_atTop)
  refine ⟨ge_of_tendsto lim (Eventually.of_forall fun n => (hgood (φ n)).1.1), ?_⟩
  have lsc := eVariationOn_le_liminf_of_ae_tendsto (F := fun n => f ∘ v (σ n))
    (fun n => (hgood (φ n)).2.comp f) (f := f ∘ u)
    (fun x => hf.continuousAt.comp_continuousWithinAt (hu.2.1 x))
    (line.mono fun x hx => (hf.tendsto _).comp hx)
  exact lsc.trans ((liminf_le_liminf (Eventually.of_forall fun n => (hgood (φ n)).1.2)).trans_eq
    (ENNReal.tendsto_ofReal lim).liminf_eq)

/-- Constant in the preliminary comparison with velocity and pressure. -/
def coarse (c : ℝ) := 4 * c ^ 2

/-- One common coefficient for the two increments after passage to the limit. -/
def coefficient (c : ℝ) := 33*c + c*(8 + (coarse c)^3)

theorem Scale.coarse_ge (h : Scale b l c) : 2 ≤ coarse c := by
  unfold coarse
  nlinarith only [h.one]

theorem coefficient_pos (hc : 0 < c) : 0 < coefficient c := by
  unfold coefficient coarse
  positivity

variable {r : ℕ → Run} {err : ℕ → ℝ} {u : Profile} {t : ℝ}

/-- The geometric comparison of sound with variation in the (u,p) variables,
and the spatial convergence input at one time. -/
structure Spatial (r : ℕ → Run) (err : ℕ → ℝ) (u : Profile) (a c t : ℝ) : Prop where
  periodic : ∀ᶠ n in atTop, Function.Periodic ((r n).profile t) 1
  converge : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
    (fun n => (r n).profile t) atTop u
  vel : ∃ᶠ n in atTop, VarLe (velocity ∘ (r n).profile t) (c * (r n).sound t + err n)
  pres : ∃ᶠ n in atTop, VarLe (pressure ∘ (r n).profile t) (c * (r n).sound t + err n)
  exactSound : ∀ q : ℝ, VarLe (velocity ∘ u) q → VarLe (pressure ∘ u) q → a ≤ 2*c*q

/-- The first bound on the exact sound holds even outside the good times
of Lemma 3.4. In particular, it requires no sound semicontinuity input. -/
theorem Spatial.first (h : Spatial r err u a c t) (hu : PeriodBV u)
    (hc : 0 ≤ c) (he : Tendsto err atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, (r n).sound t ≤ 2*b) : a ≤ coarse c * b := by
  have lim : Tendsto (fun n => c * (2*b) + err n) atTop (𝓝 (c * (2*b))) := by
    simpa using he.const_add (c * (2*b))
  have transfer (f : State → ℝ) (hf : Continuous f)
      (hv : ∃ᶠ n in atTop, VarLe (f ∘ (r n).profile t) (c * (r n).sound t + err n)) :
      VarLe (f ∘ u) (c * (2*b)) := by
    apply varLe_limit hf hu h.periodic h.converge lim
    refine (hv.and_eventually ha).mono ?_
    rintro n ⟨hn, hna⟩
    have le := add_le_add_left (mul_le_mul_of_nonneg_left hna hc) (err n)
    exact ⟨hn.1.trans le, hn.2.trans (ENNReal.ofReal_le_ofReal le)⟩
  rw [show coarse c * b = 2*c*(c * (2*b)) by unfold coarse; ring]
  exact h.exactSound _ (transfer velocity continuous_fst h.vel)
    (transfer pressure (continuous_fst.comp continuous_snd) h.pres)

/-- Good-time inputs. Sum the two family estimates of Lemma 3.4 on a period
with good ends, absorbing the factor two into c. An arbitrarily small error
on arbitrarily fine meshes suffices. The entropy comparisons are one-sided. -/
structure GoodLimit (r : ℕ → Run) (err : ℕ → ℝ) (u : Profile) (a k b c t : ℝ) : Prop where
  sound : ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
    a ≤ (r n).sound t + c * (coarse c * b)^2 * (r n).sound t + δ
  approx : ∃ᶠ n in atTop,
    VarLe (entropy ∘ (r n).profile t) ((r n).contacts t + c * ((r n).sound t)^3 + err n)
  exactContact : ∀ q : ℝ, VarLe (entropy ∘ u) q → k ≤ q + c * a^3

/-- The error from Lemma 3.4 is cubic in b and fits inside the sound increment. -/
theorem Scale.sound_gain (h : Scale b l c) :
    33*c*(l + b^2)*b + c*(coarse c * b)^3 ≤ coefficient c * (l + b^2)*b := by
  have hc := zero_le_one.trans h.one
  have hb := h.pos.le
  have hl := h.nonneg
  have hd := (by norm_num : (0 : ℝ) ≤ 2).trans h.coarse_ge
  unfold coefficient
  linarith only [mul_nonneg hc (pow_nonneg hb 3), mul_nonneg (mul_nonneg hc hl) hb,
    mul_nonneg (mul_nonneg (mul_nonneg hc (pow_nonneg hd 3)) hl) hb]

variable {a₀ k₀ : ℝ}

/-- The sampled data error and the good-time error are removed separately.
No choice of a simultaneous subsequence for distinct times is required. -/
theorem GoodLimit.sound_le (h : GoodLimit r err u a k b c t) (hs : Scale b l c)
    (he : Tendsto err atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, (r n).Bounds b l c a₀ k₀ (err n) ((r n).stage t)) :
    a ≤ a₀ + coefficient c * (l + b^2)*b := by
  have hc := zero_le_one.trans hs.one
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have lim : Tendsto (fun n => a₀ + coefficient c * (l + b^2)*b + δ + err n)
      atTop (𝓝 (a₀ + coefficient c * (l + b^2)*b + δ)) := by
    simpa using he.const_add (a₀ + coefficient c * (l + b^2)*b + δ)
  apply ge_of_tendsto_of_frequently lim
  refine ((h.sound δ hδ).and_eventually hb).mono ?_
  rintro n ⟨hn, hbn⟩
  have hnarrow : (r n).sound t ≤ coarse c * b :=
    hbn.sound.le.trans (mul_le_mul_of_nonneg_right hs.coarse_ge hs.pos.le)
  have corr : c * (coarse c * b)^2 * (r n).sound t ≤ c * (coarse c * b)^3 := by
    rw [pow_succ (coarse c * b) 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hnarrow (mul_nonneg hc (sq_nonneg _))
  have sharp : (r n).sound t ≤ a₀ + 33*c*(l + b^2)*b + err n := hbn.sharp.1
  linarith only [hn, corr, sharp, hs.sound_gain]

/-- Pay for the physical shocks in both the approximate and the exact entropy.
The two vanishing errors are from sampled contacts and nonphysical fronts. -/
theorem GoodLimit.contacts_le (h : GoodLimit r err u a k b c t) (hs : Scale b l c)
    (he : Tendsto err atTop (𝓝 0)) (hu : PeriodBV u) (sp : Spatial r err u a c t)
    (ha : a ≤ coarse c * b)
    (hb : ∀ᶠ n in atTop, (r n).Bounds b l c a₀ k₀ (err n) ((r n).stage t)) :
    k ≤ k₀ + coefficient c * b^3 := by
  have hc := zero_le_one.trans hs.one
  let q := k₀ + 33*c*b^3 + c*(2*b)^3
  have lim : Tendsto (fun n => q + (err n + err n)) atTop (𝓝 q) := by
    simpa using (he.add he).const_add q
  have cube : Monotone (fun x : ℝ => x^3) := (Odd.strictMono_pow (by decide : Odd 3)).monotone
  have hv : VarLe (entropy ∘ u) q := by
    refine varLe_limit (continuous_snd.comp continuous_snd) hu sp.periodic sp.converge lim ?_
    refine (h.approx.and_eventually hb).mono ?_
    rintro n ⟨hn, hbn⟩
    have sharp : (r n).contacts t ≤ k₀ + 33*c*b^3 + err n := hbn.sharp.2
    have hsnd : (r n).sound t ≤ 2*b := hbn.sound.le
    have le : (r n).contacts t + c * ((r n).sound t)^3 + err n ≤ q + (err n + err n) := by
      unfold q
      linarith only [sharp, mul_le_mul_of_nonneg_left (cube hsnd) hc]
    exact ⟨hn.1.trans le, hn.2.trans (ENNReal.ofReal_le_ofReal le)⟩
  refine (h.exactContact q hv).trans ?_
  rw [show k₀ + coefficient c * b^3 = q + c*(coarse c*b)^3 by unfold q coefficient; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (cube ha) hc) _

variable {G : Gas} {U : Flow} {A K : ℝ → ℝ} {s : ℝ}

/-- Uniform on the whole ordered run, including stages not seen at a
physical observation time. -/
def Bounded (r : ℕ → Run) (b l : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ j ≤ (r n).last, (r n).Fits (2*b) (2*l + b^2) j

/-- Hypotheses on the front tracking sequence starting at s. One error
envelope tending to zero suffices. Neither the narrow bounds on the runs
nor the preliminary exact bound are assumed. The limit inputs may use both
as soon as they have been proved. -/
structure Approximation (U : Flow) (A K : ℝ → ℝ) (s b l c : ℝ)
    (r : ℕ → Run) (err : ℕ → ℝ) : Prop where
  vanish : Tendsto err atTop (𝓝 0)
  sample : ∀ᶠ n in atTop, (r n).Sample (A s) (K s) (err n)
  single : ∀ᶠ n in atTop, (r n).Single c b l
  unit : ∀ᶠ n in atTop, (r n).UnitBound c (3*b) (3*l + 2*b^2)
  spatial : Bounded r b l → ∀ t ∈ Icc s (s+1), Spatial r err (U t) (A t) c t
  limits : Bounded r b l → (∀ t ∈ Icc s (s+1), A t ≤ coarse c * b) →
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) → GoodLimit r err (U t) (A t) (K t) b c t

namespace Approximation

variable (h : Approximation U A K s b l c r err) (hs : Scale b l c)
  (h₀ : WaveBounds A K b l s)
include h hs h₀

/-- A single sufficiently fine mesh works at all stages, independently of
the number of interactions. -/
theorem stages :
    ∀ᶠ n in atTop, ∀ j ≤ (r n).last, (r n).Bounds b l c (A s) (K s) (err n) j := by
  have hb := hs.pos
  filter_upwards [h.sample, h.single, h.unit,
    h.vanish.eventually_lt_const (by positivity : 0 < b^2 / 2)] with n h₁ h₂ h₃ he
  exact Run.bootstrap hs h₀.1 h₀.2 he.le h₁ h₂ h₃

theorem bounded : Bounded r b l :=
  (h.stages hs h₀).mono fun _ hn j hj => (hn j hj).narrow

theorem first (hu : ∀ t ∈ Icc s (s+1), PeriodBV (U t)) :
    ∀ t ∈ Icc s (s+1), A t ≤ coarse c * b := by
  intro t ht
  have bound := h.bounded hs h₀
  exact (h.spatial bound t ht).first (hu t ht) (zero_le_one.trans hs.one) h.vanish
    (bound.mono fun n hn => (hn _ (Nat.le_of_lt_succ ((r n).stage t).isLt)).1)

/-- Lemma 5.2 on a given trajectory. BV of the exact profiles suffices
for the limit argument. -/
theorem one_step (hu : ∀ t ∈ Icc s (s+1), PeriodBV (U t)) :
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      WaveBounds A K (A s + coefficient c * (l + b^2) * b) (K s + coefficient c * b^3) t := by
  have bound := h.bounded hs h₀
  have first := h.first hs h₀ hu
  filter_upwards [h.limits bound first] with t ht
  intro hmem
  have atTime := (h.stages hs h₀).mono fun n hn =>
    hn _ (Nat.le_of_lt_succ ((r n).stage t).isLt)
  exact ⟨(ht hmem).sound_le hs h.vanish atTime,
    (ht hmem).contacts_le hs h.vanish (hu t hmem) (h.spatial bound t hmem)
      (first t hmem) atTime⟩

end Approximation

variable {base : State} {ρ C R m δ : ℝ}

/-- The local theory (E2, E3), including compatibility of the extension
with the given trajectory, and availability of the sampled runs. The
radius ρ can be a common lower bound for the local and Lemma 2.4 radii. -/
structure LocalTheory (G : Gas) (U : Flow) (A K : ℝ → ℝ) (base : State) (ρ c : ℝ) : Prop where
  extend : ∀ s : ℝ, 0 ≤ s → (s = 0 ∨ RegularTime G U s) →
    (∀ x, dist (U s x) base ≤ ρ) → A s + K s ≤ ρ →
    ∀ t ∈ Icc s (s+1), RegularTime G U t
  tracking : ∀ s : ℝ, 0 ≤ s → (∀ x, dist (U s x) base ≤ ρ) →
    (∀ t ∈ Icc s (s+1), RegularTime G U t) →
    ∀ b l : ℝ, Scale b l c → 3*b + (3*l + 2*b^2) ≤ ρ →
    WaveBounds A K b l s → ∃ r err, Approximation U A K s b l c r err

/-- Restart at a fixed scale. Closeness is needed only at eligible starts.
A larger common constant C can be used for the other continuation estimates. -/
theorem restart (theory : LocalTheory G U A K base ρ c) (hs : Scale b l c)
    (hr : 3*b + (3*l + 2*b^2) ≤ ρ) (hC : coefficient c ≤ C)
    (near : ∀ s : ℝ, 0 ≤ s → (s = 0 ∨ RegularTime G U s) → WaveBounds A K b l s →
      ∀ x, dist (U s x) base ≤ ρ) :
    Restart G U A K b l C := by
  intro s hpos hv h₀
  have close := near s hpos hv h₀
  have small : A s + K s ≤ ρ := by
    linarith only [h₀.1, h₀.2, hr, hs.pos, hs.nonneg, sq_nonneg b]
  have ext := theory.extend s hpos hv close small
  obtain ⟨r, err, h⟩ := theory.tracking s hpos close ext b l hs hr h₀
  refine ⟨ext, ?_⟩
  filter_upwards [h.one_step hs h₀ (fun t ht => (ext t ht).1)] with t ht
  intro hmem
  have hb := hs.pos.le
  have hl := hs.nonneg
  exact ⟨(ht hmem).1.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) hb) _),
    (ht hmem).2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hb 3)) _)⟩

/-- Uniform form for the localStep field of the continuation estimates.
The initial closeness and Lemma 2.2 at regular times are separate inputs. -/
theorem localStep (theory : LocalTheory G U A K base ρ c) (hc : 1 ≤ c)
    (hC : coefficient c ≤ C) (hr : 5*R ≤ ρ) (hsmall : 132*c*R ≤ 1)
    (initial : ∀ x, dist (U 0 x) base ≤ ρ)
    (hm : 0 ≤ m) (hnear : m * (δ + R) ≤ ρ)
    (mean : ∀ s : ℝ, 0 ≤ s → RegularTime G U s → A s + K s ≤ R →
      ∀ x, dist (U s x) base ≤ m * (δ + (A s + K s))) :
    ∀ b l : ℝ, 0 < b → 0 ≤ l → b + l ≤ R → Restart G U A K b l C := by
  intro b l hb hl hbl
  have hc₀ := zero_le_one.trans hc
  have hs : Scale b l c := ⟨hb, hl, hc,
    (mul_le_mul_of_nonneg_left hbl (by positivity)).trans hsmall⟩
  refine restart theory hs (hs.enlarged.trans (by linarith only [hbl, hr])) hC ?_
  rintro s hs₀ (rfl | hv) h₀ x
  · exact initial x
  · have size := (add_le_add h₀.1 h₀.2).trans hbl
    exact (mean s hs₀ hv size x).trans ((mul_le_mul_of_nonneg_left
      (add_le_add_right size δ) hm).trans hnear)

/-- A common radius for the initial deviation and b+l, independent of the
starting time and of the individual caps. Here m is the mean estimate constant. -/
def radius (ρ c m : ℝ) := min (ρ / 5) (min (1 / (132*c)) (ρ / (2*(m+1))))

theorem radius_pos (hρ : 0 < ρ) (hc : 0 < c) (hm : 0 ≤ m) : 0 < radius ρ c m := by
  unfold radius
  positivity

/-- With this choice no extra scalar margins need to be supplied. -/
theorem small_data (theory : LocalTheory G U A K base ρ c) (hρ : 0 < ρ) (hc : 1 ≤ c)
    (hm : 0 ≤ m) (hδ : δ ≤ radius ρ c m)
    (initial : ∀ x, dist (U 0 x) base ≤ δ)
    (mean : ∀ s : ℝ, 0 ≤ s → RegularTime G U s → A s + K s ≤ radius ρ c m →
      ∀ x, dist (U s x) base ≤ m * (δ + (A s + K s))) :
    ∀ b l : ℝ, 0 < b → 0 ≤ l → b + l ≤ radius ρ c m →
      Restart G U A K b l (coefficient c) := by
  have hc₀ := zero_lt_one.trans_le hc
  have hr := radius_pos hρ hc₀ hm
  have hr₁ : radius ρ c m ≤ ρ / 5 := min_le_left _ _
  have hr₂ : radius ρ c m ≤ 1 / (132*c) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃ : radius ρ c m ≤ ρ / (2*(m+1)) := (min_le_right _ _).trans (min_le_right _ _)
  exact localStep theory hc le_rfl (by linarith only [hr₁])
    (by linarith only [(le_div_iff₀ (by positivity)).mp hr₂])
    (fun x => (initial x).trans (by linarith only [hδ, hr₁, hρ])) hm
    (by linarith only [(le_div_iff₀ (by positivity)).mp hr₃,
      mul_le_mul_of_nonneg_left hδ hm, hr]) mean

end OneStep
end PeriodicEuler
end
end
