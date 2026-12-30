-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Bootstrap

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler
set_option autoImplicit false

/-! Proposition 5.3 on a finite interval. All exceptional sets are for
Lebesgue measure. The input for a single run can depend on its start. -/

namespace Sound

/-- A nonempty chain of runs. The relation records the conditions at
the start and the choice of a good endpoint for that particular start. -/
inductive Runs (edge : ℝ → ℝ → Prop) : ℝ → ℝ → ℕ → Prop
  | single {u t : ℝ} (ht : t ∈ Ioc u (u + 1)) (h : edge u t) : Runs edge u t 1
  | cons {u v t : ℝ} {n : ℕ} (hv : v ∈ Ioc u (u + 1)) (h : edge u v)
      (tail : Runs edge v t n) : Runs edge u t (n + 1)

variable {s u t T a : ℝ} {ok : ℝ → Prop} {edge : ℝ → ℝ → Prop}

/-- Good times from a fixed start. Advance the horizon by half a unit
in the induction. The new start is picked before the final time. -/
theorem runs_ae (hs : s ∈ Icc 0 T) (start : ok s)
    (bounds : ∀ᵐ v : ℝ, v ∈ Icc s T → ok v)
    (step : ∀ v ∈ Icc 0 T, ok v → ∀ᵐ t : ℝ, t ∈ Ioc v (v + 1) → t ≤ T → edge v t) :
    ∀ᵐ t : ℝ, t ∈ Ioc s T → ∃ M : ℕ, Runs edge s t M ∧ (M : ℝ) ≤ 2 * (t - s) + 1 := by
  have reach (n : ℕ) (u : ℝ) (hu : u ∈ Icc s T) (h : ok u) :
      ∀ᵐ t : ℝ, t ∈ Ioc u T → t ≤ u + (n : ℝ) / 2 →
        ∃ M : ℕ, Runs edge u t M ∧ (M : ℝ) ≤ 2 * (t - u) + 1 := by
    induction n generalizing u with
    | zero =>
      filter_upwards with t
      rintro ⟨hut, _⟩ ht
      simp only [Nat.cast_zero, zero_div, add_zero] at ht
      exact (hut.not_ge ht).elim
    | succ n ih =>
      have first := step u ⟨hs.1.trans hu.1, hu.2⟩ h
      by_cases hT : T ≤ u + 1
      · filter_upwards [first] with t ht
        rintro ⟨hut, htT⟩ _
        have hmem : t ∈ Ioc u (u + 1) := ⟨hut, htT.trans hT⟩
        exact ⟨1, .single hmem (ht hmem htT), by push_cast; linarith only [hut]⟩
      obtain ⟨v, ⟨hv, hv'⟩, he, hb⟩ := exists_good_time
        (show u + 1/2 < u + 1 by linarith) (first.and bounds)
      have hvu : v ∈ Ioc u (u + 1) := ⟨by linarith only [hv], hv'.le⟩
      have hvT : v ∈ Icc s T := ⟨hu.1.trans hvu.1.le, hv'.le.trans (not_le.mp hT).le⟩
      filter_upwards [first, ih v hvT (hb hvT)] with t ht htail
      rintro ⟨hut, htT⟩ hn
      rcases le_or_gt t (u + 1) with hshort | hlong
      · exact ⟨1, .single ⟨hut, hshort⟩ (ht ⟨hut, hshort⟩ htT), by push_cast; linarith only [hut]⟩
      rw [Nat.cast_succ] at hn
      obtain ⟨M, hm, hM⟩ := htail ⟨hv'.trans hlong, htT⟩ (by linarith only [hv, hn])
      exact ⟨M + 1, .cons hvu (he hvu hvT.2) hm, by rw [Nat.cast_succ]; linarith only [hv, hM]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (T - s))
  filter_upwards [reach n s ⟨le_rfl, hs.2⟩ start] with t ht
  exact fun h => ht h (by linarith only [h.2, hn])

/-- For each rational q pick a good start in (q - a/4, q). Countable
intersection lets the choice of q depend on t after all null sets have
been discarded. No bounds at s itself are needed. -/
theorem window_ae (hs : 0 ≤ s) (ha : 0 < a)
    (bounds : ∀ᵐ v : ℝ, v ∈ Icc s T → ok v)
    (step : ∀ v ∈ Icc 0 T, ok v → ∀ᵐ t : ℝ, t ∈ Ioc v (v + 1) → t ≤ T → edge v t) :
    ∀ᵐ t : ℝ, t ∈ Icc (s + a) T →
      ∃ u : ℝ, ∃ M : ℕ, s ≤ u ∧ a / 2 ≤ t - u ∧ t - u ≤ a ∧
        Runs edge u t M ∧ (M : ℝ) ≤ 2 * a + 1 := by
  have cover (q : ℚ) : ∀ᵐ t : ℝ, t ∈ Icc (s + a) T →
      (q : ℝ) ∈ Ioo (t - 3*a/4) (t - a/2) →
      ∃ u : ℝ, ∃ M : ℕ, s ≤ u ∧ a / 2 ≤ t - u ∧ t - u ≤ a ∧
        Runs edge u t M ∧ (M : ℝ) ≤ 2 * a + 1 := by
    obtain ⟨u, ⟨hu, hu'⟩, hb⟩ := exists_good_time
      (show (q : ℝ) - a/4 < q by linarith) bounds
    by_cases hm : u ∈ Icc s T
    · have hb' : ∀ᵐ v : ℝ, v ∈ Icc u T → ok v :=
        bounds.mono fun _ h hv => h ⟨hm.1.trans hv.1, hv.2⟩
      filter_upwards [runs_ae ⟨hs.trans hm.1, hm.2⟩ (hb hm) hb' step] with t ht
      rintro ⟨_, htT⟩ ⟨hq, hq'⟩
      obtain ⟨M, h, hM⟩ := ht ⟨by linarith only [hu', hq', ha], htT⟩
      exact ⟨u, M, hm.1, by linarith only [hu', hq'], by linarith only [hu, hq], h,
        by linarith only [hM, hu, hq]⟩
    filter_upwards with t
    rintro ⟨ht, ht'⟩ ⟨hq, hq'⟩
    exact (hm ⟨by linarith only [hu, hq, ht], by linarith only [hu', hq', ha, ht']⟩).elim
  filter_upwards [ae_all_iff.mpr cover] with t ht
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show t - 3*a/4 < t - a/2 by linarith)
  exact fun h => ht q h ⟨hq, hq'⟩

/-- Telescope the one-step growth along the selected runs. -/
theorem Runs.growth {A : ℝ → ℝ} {d : ℝ} {M : ℕ}
    (h : Runs (fun x y => A y ≤ A x + d) u t M) :
    A t ≤ A u + M * d := by
  induction h with
  | single _ h => simpa using h
  | cons _ h _ ih => rw [Nat.cast_succ]; linarith only [h, ih]

variable {A K : ℝ → ℝ} {b k B ρ η : ℝ} {M : ℕ}

/-- The runs use sound cap 2b and contact cap 2k + b². -/
def runScale (b k : ℝ) : ℝ := (2 * k + b^2) + (2 * b)^2

/-- The composite source, summed over strips j and runs i. L and R
are the two one-sided endpoint strengths in each run. -/
def sources {M N : ℕ} (b : ℝ) (S L R : Fin M → Fin N → ℝ) : ℝ :=
  ∑ j, ∑ i, (S i j + (2*b)^2 * L i j + (2*b)^2 * R i j)

/-- The disjoint-strip estimates in a single run. -/
def Charges {M N : ℕ} (b k B : ℝ) (S L R : Fin M → Fin N → ℝ) : Prop :=
  ∀ i, (∑ j, S i j) ≤ B * runScale b k * (2*b) ∧
    (∑ j, L i j) ≤ B * (2*b) ∧ (∑ j, R i j) ≤ B * (2*b)

/-- Sum first in each run. The charges cost at most 10 B times
(k + b²)b, and each endpoint costs at most 8 B times (k + b²)b. -/
theorem sources_le {N : ℕ} {S L R : Fin M → Fin N → ℝ}
    (hB : 0 ≤ B) (hb : 0 ≤ b) (hk : 0 ≤ k) (h : Charges b k B S L R) :
    sources b S L R ≤ 26 * B * ((M : ℝ) * (k + b^2)) * b := by
  unfold sources
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin M, 26 * B * (k + b^2) * b := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      obtain ⟨hS, hL, hR⟩ := h i
      refine (add_le_add (add_le_add hS (mul_le_mul_of_nonneg_left hL (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hR (sq_nonneg _))).trans ?_
      unfold runScale
      linarith only [show 0 ≤ B * k * b by positivity]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Local decay on one period together with the disjoint-source bounds.
The family of strips can change with ε and with the wave family. -/
def LocalDecay (p d b k B : ℝ) (M : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (S L R : Fin M → Fin N → ℝ),
    Charges b k B S L R ∧ p ≤ B / d + B * sources b S L R + ε

/-- Signed period masses are positive mass minus negative mass in
each family. The bound on their absolute values is the balance lemma. -/
def PeriodBalance (x y w z B : ℝ) : Prop :=
  0 ≤ x ∧ ∃ wm zm : ℝ, x = (w + wm) + (z + zm) ∧
    |w - wm| + |z - zm| ≤ B * (y + x^2) * x

theorem PeriodBalance.le {x y w z : ℝ} (h : PeriodBalance x y w z B)
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hx : x ≤ b) (hy : y ≤ k) :
    x ≤ 2 * (w + z) + B * (k + b^2) * b := by
  obtain ⟨hx0, wm, zm, he, hm⟩ := h
  have hscale := add_le_add hy (pow_le_pow_left₀ hx0 hx 2)
  have herr := hm.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hscale hB) hx0).trans
    (mul_le_mul_of_nonneg_left hx (by positivity)))
  linarith only [he, herr, neg_le_abs (w - wm), neg_le_abs (z - zm)]

/-- Inputs on the finite interval [0,T] for the two positive masses w,z.
Only starts satisfying the bounds need good endpoints. The decay input
is invoked only for chains where the enlarged run scale is small. -/
structure Waves (A K : ℝ → ℝ) (b k T B ρ : ℝ) where
  w : ℝ → ℝ
  z : ℝ → ℝ
  good : ℝ → ℝ → Prop
  balance : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds A K b k t →
    PeriodBalance (A t) (K t) (w t) (z t) B
  endpoints : ∀ u ∈ Icc 0 T, WaveBounds A K b k u →
    ∀ᵐ t : ℝ, t ∈ Ioc u (u + 1) → t ≤ T → good u t
  decay : ∀ u t : ℝ, ∀ M : ℕ, 0 ≤ u → t ≤ T →
    (∀ᵐ r : ℝ, r ∈ Icc u t → WaveBounds A K b k r) →
    Runs (fun x y => WaveBounds A K b k x ∧ good x y) u t M →
    M * runScale b k ≤ ρ →
    LocalDecay (w t) (t - u) b k B M ∧ LocalDecay (z t) (t - u) b k B M

/-- A single smallness threshold for the step and strip lemmas. -/
def etaMax (ρ : ℝ) : ℝ := min (ρ / 5) ((ρ / 4)^2)

/-- Common constant for both conclusions, with B a common upper bound
on the positive constants in the earlier estimates. -/
def constant (B : ℝ) : ℝ := 32 * B + 104 * B^2

theorem etaMax_pos (hr : 0 < ρ) : 0 < etaMax ρ := by unfold etaMax; positivity

theorem constant_pos (hB : 0 < B) : 0 < constant B := by unfold constant; positivity

theorem le_constant (hB : 0 ≤ B) : B ≤ constant B := by
  unfold constant
  linarith [sq_nonneg B]

/-- The cap on k + b² implies the size hypotheses even for the runs. -/
theorem run_small (hr : 0 < ρ) (hk : 0 ≤ k) (he : η ≤ etaMax ρ)
    (hκ : k + b^2 ≤ 1/2 * η) : 2*b + (2*k + b^2) ≤ ρ := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp he
  have hb : b ≤ ρ / 4 := by
    by_contra! h
    nlinarith only [h₂, hκ, hk, hr, h]
  linarith only [h₁, hκ, hb, sq_nonneg b, hr]

theorem steps_le (hpos : 0 < k + b^2)
    (hκ : k + b^2 ≤ 1/2 * η) (hM : (M : ℝ) ≤ 2 * (η / (4 * (k + b^2))) + 1) :
    (M : ℝ) * (k + b^2) ≤ η := by
  calc
    _ ≤ (2 * (η / (4 * (k + b^2))) + 1) * (k + b^2) :=
      mul_le_mul_of_nonneg_right hM hpos.le
    _ = η / 2 + (k + b^2) := by field_simp; ring
    _ ≤ η := by linarith only [hκ]

theorem steps_small (hk : 0 ≤ k) (he : η ≤ etaMax ρ)
    (hM : (M : ℝ) * (k + b^2) ≤ η) : M * runScale b k ≤ ρ := by
  have hscale : runScale b k ≤ 5 * (k + b^2) := by unfold runScale; linarith only [hk]
  linarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α := ℝ) M), hM,
    (le_min_iff.mp he).1]

/-- Remove the arbitrary error after summing the composite sources.
The actual elapsed time d need only be at least half the window. -/
theorem LocalDecay.le {p d : ℝ} (h : LocalDecay p d b k B M)
    (hB : 0 ≤ B) (hb : 0 ≤ b) (hk : 0 ≤ k) (hη : 0 < η) (hpos : 0 < k + b^2)
    (hd : η / (4 * (k + b^2)) / 2 ≤ d) (hM : (M : ℝ) * (k + b^2) ≤ η) :
    p ≤ 8 * B / η * (k + b^2) + 26 * B^2 * η * b := by
  have htime : B / d ≤ 8 * B / η * (k + b^2) := by
    calc
      _ ≤ B / (η / (4 * (k + b^2)) / 2) :=
        div_le_div_of_nonneg_left hB (by positivity) hd
      _ = _ := by field_simp; ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, S, L, R, hc, hp⟩ := h ε hε
  have hsum := (sources_le hB hb hk hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) hb)
  refine hp.trans (add_le_add_left (add_le_add htime ?_) ε)
  exact (mul_le_mul_of_nonneg_left hsum hB).trans_eq (by ring)

/-- Part (ii) for fixed caps with the earlier wave lemmas available.
In particular the starting time s need not be a good time. -/
theorem Waves.after (W : Waves A K b k T B ρ)
    {C : ℝ} (hB : 0 < B) (hC : constant B ≤ C)
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hη : 0 < η) (he : η ≤ etaMax ρ)
    (hpos : 0 < k + b^2) (hκ : k + b^2 ≤ 1/2 * η) (hs : 0 ≤ s)
    (bounds : ∀ᵐ r : ℝ, r ∈ Icc s T → WaveBounds A K b k r) :
    ∀ᵐ t : ℝ, t ∈ Icc (s + η / (4 * (k + b^2))) T →
      A t ≤ C / η * (k + b^2) + C * η * b := by
  let a := η / (4 * (k + b^2))
  have ha : 0 < a := by unfold a; positivity
  have step : ∀ v ∈ Icc 0 T, WaveBounds A K b k v →
      ∀ᵐ t : ℝ, t ∈ Ioc v (v + 1) → t ≤ T → WaveBounds A K b k v ∧ W.good v t := by
    intro v hv hvb
    filter_upwards [W.endpoints v hv hvb] with t ht
    exact fun ht' htT => ⟨hvb, ht ht' htT⟩
  filter_upwards [window_ae hs ha bounds step, bounds, W.balance] with t hwin hbnd hbal
  intro ht
  have hst : s ≤ t := (le_add_of_nonneg_right ha.le).trans ht.1
  have hbt := hbnd ⟨hst, ht.2⟩
  have hmean := hbal ⟨hs.trans hst, ht.2⟩ hbt
  obtain ⟨u, M, hu, hd, _, runs, hM⟩ := hwin ht
  have hsteps := steps_le hpos hκ hM
  have hsub : ∀ᵐ r : ℝ, r ∈ Icc u t → WaveBounds A K b k r :=
    bounds.mono fun _ hr h => hr ⟨hu.trans h.1, h.2.trans ht.2⟩
  obtain ⟨hw, hz⟩ := W.decay u t M (hs.trans hu) ht.2 hsub runs (steps_small hk he hsteps)
  have hw' := hw.le hB.le hb hk hη hpos hd hsteps
  have hz' := hz.le hB.le hb hk hη hpos hd hsteps
  have herr : B * (k + b^2) * b ≤ B * η * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hκ, hη]) hB.le) hb
  have h₁ : 32 * B ≤ C := le_trans (by unfold constant; linarith [sq_nonneg B]) hC
  have h₂ : 104 * B^2 + B ≤ C := le_trans (by unfold constant; linarith only [hB]) hC
  calc
    A t ≤ 2 * (W.w t + W.z t) + B * (k + b^2) * b :=
      hmean.le hB.le hk hbt.1 hbt.2
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hw' hz') (by norm_num)) herr
    _ = 32 * B / η * (k + b^2) + (104 * B^2 + B) * η * b := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ hη.le) hpos.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hη.le) hb)

variable {G : Gas} {U : Flow} {C : ℝ}

/-- Only the sound inequality of Lemma 5.2 is needed, up to time T. -/
def Growth (A K : ℝ → ℝ) (b k T C : ℝ) : Prop :=
  ∀ v ∈ Icc 0 T, WaveBounds A K b k v →
    ∀ᵐ t : ℝ, t ∈ Ioc v (v + 1) → t ≤ T → A t ≤ A v + C * (k + b^2) * b

theorem Growth.of_restart (run : Controlled G U A K b k T) (step : Restart G U A K b k C) :
    Growth A K b k T C := by
  intro v hv hvb
  filter_upwards [(step v hv.1 (Or.inr (run.valid v hv)) hvb).2] with t ht
  exact fun ht' _ => (ht ⟨ht'.1.le, ht'.2⟩).1

theorem Growth.mono (h : Growth A K b k T B) (hb : 0 ≤ b) (hk : 0 ≤ k) (hC : B ≤ C) :
    Growth A K b k T C := by
  intro v hv hvb
  filter_upwards [h v hv hvb] with t ht
  intro hm htT
  exact (ht hm htT).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hb) _)

/-- Growth before the first window ends. -/
theorem before (hC : 0 ≤ C) (hb : 0 ≤ b) (hT : 0 < T)
    (hpos : 0 < k + b^2) (hκ : k + b^2 ≤ 1/2 * η)
    (run : Controlled G U A K b k T) (step : Growth A K b k T C) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → t < η / (4 * (k + b^2)) →
      A t ≤ A 0 + C * η * b := by
  filter_upwards [runs_ae ⟨le_rfl, hT.le⟩ run.start run.bounds step] with t hchain
  rintro ⟨ht, htT⟩ hearly
  rcases ht.eq_or_lt with h | h
  · subst t
    have hη : 0 < η := by linarith only [hpos, hκ]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨M, runs, hM⟩ := hchain ⟨h, htT⟩
  have hsteps := steps_le (M := M) hpos hκ (by linarith only [hM, hearly])
  calc
    A t ≤ A 0 + M * (C * (k + b^2) * b) := runs.growth
    _ = A 0 + C * (M * (k + b^2)) * b := by ring
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsteps hC) hb) _

/-- The remaining wave inputs for a regular trajectory. The threshold
ρ applies to the enlarged caps and to the cumulative strip scale. -/
def WaveInputs (G : Gas) (U : Flow) (A K : ℝ → ℝ) (B ρ b k T : ℝ) : Prop :=
  0 < b → 0 ≤ k → 2*b + (2*k + b^2) ≤ ρ → 0 < T →
    (∀ r ∈ Icc 0 T, RegularTime G U r) → Nonempty (Waves A K b k T B ρ)

end Sound

open Sound

variable {G : Gas} {U : Flow} {A K : ℝ → ℝ} {b k B ρ η C T s : ℝ}

/-- Proposition 5.3(ii). The a.e. bounds are needed only on [s,T]. -/
theorem sound_ii (hB : 0 < B) (hr : 0 < ρ) (hC : constant B ≤ C)
    (waves : WaveInputs G U A K B ρ b k T)
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hT : 0 < T) (hη : 0 < η) (he : η ≤ etaMax ρ)
    (hpos : 0 < k + b^2) (hκ : k + b^2 ≤ 1/2 * η)
    (valid : ∀ r ∈ Icc 0 T, RegularTime G U r) (hs : 0 ≤ s)
    (bounds : ∀ᵐ r : ℝ, r ∈ Icc s T → WaveBounds A K b k r) :
    ∀ᵐ t : ℝ, t ∈ Icc (s + η / (4 * (k + b^2))) T →
      A t ≤ C / η * (k + b^2) + C * η * b := by
  rcases hb.eq_or_lt with h | h
  · have hC' := (constant_pos hB).trans_le hC
    filter_upwards [bounds] with t ht
    intro hm
    have hst : s ≤ t := (le_add_of_nonneg_right (by positivity)).trans hm.1
    exact (ht ⟨hst, hm.2⟩).1.trans (h.symm.le.trans (by positivity))
  obtain ⟨W⟩ := waves h hk (run_small hr hk he hκ) hT valid
  exact W.after hB hC hb hk hη he hpos hκ hs bounds

/-- Proposition 5.3(i). The sound cap may vanish, in which case no
one-step estimate or rarefaction bound is needed. -/
theorem sound_i (hB : 0 < B) (hr : 0 < ρ) (hC : constant B ≤ C)
    (hA : 0 ≤ A 0) (waves : WaveInputs G U A K B ρ b k T)
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hT : 0 < T) (hη : 0 < η) (he : η ≤ etaMax ρ)
    (hpos : 0 < k + b^2) (hκ : k + b^2 ≤ 1/2 * η)
    (step : 0 < b → Growth A K b k T C) (run : Controlled G U A K b k T) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → A t ≤ A 0 + C / η * (k + b^2) + C * η * b := by
  have hC' := (constant_pos hB).trans_le hC
  rcases hb.eq_or_lt with h | h
  · filter_upwards [run.bounds] with t ht
    exact fun hm => (ht hm).1.trans (h.symm.le.trans (by positivity))
  have early := before hC'.le hb hT hpos hκ run (step h)
  have late := sound_ii hB hr hC waves hb hk hT hη he hpos hκ run.valid le_rfl run.bounds
  rw [zero_add] at late
  filter_upwards [early, late] with t ht ht'
  intro hm
  rcases lt_or_ge t (η / (4 * (k + b^2))) with hlt | hge
  · exact (ht hm hlt).trans (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)
  · linarith only [ht' ⟨hge, hm.2⟩, hA]

/-- Proposition 5.3. The three constants are uniform in the trajectory,
the finite horizon, the wave caps and the initial time. In (i) the
smallness condition for one-step growth is discharged here as well. -/
theorem sound (hB : 0 < B) (hr : 0 < ρ) :
    ∃ η₀ κ₀ C : ℝ, 0 < η₀ ∧ 0 < κ₀ ∧ 0 < C ∧
      ∀ (G : Gas) (U : Flow) (A K : ℝ → ℝ) (b k T η : ℝ),
        WaveInputs G U A K B ρ b k T → 0 ≤ b → 0 ≤ k → 0 < T → 0 < η → η ≤ η₀ →
        0 < k + b^2 → k + b^2 ≤ κ₀ * η →
        (0 ≤ A 0 → Controlled G U A K b k T →
          (0 < b → b + k ≤ ρ → Growth A K b k T B) →
          ∀ᵐ t : ℝ, t ∈ Icc 0 T →
            A t ≤ A 0 + C / η * (k + b^2) + C * η * b) ∧
        ((∀ r ∈ Icc 0 T, RegularTime G U r) →
          ∀ s : ℝ, 0 ≤ s → (∀ᵐ r : ℝ, r ∈ Icc s T → WaveBounds A K b k r) →
          ∀ᵐ t : ℝ, t ∈ Icc (s + η / (4 * (k + b^2))) T →
            A t ≤ C / η * (k + b^2) + C * η * b) := by
  refine ⟨etaMax ρ, 1/2, constant B, etaMax_pos hr, by norm_num, constant_pos hB, ?_⟩
  intro G U A K b k T η waves hb hk hT hη he hpos hκ
  constructor
  · intro hA run step
    have hsize : b + k ≤ ρ := by
      linarith only [run_small hr hk he hκ, hb, hk, sq_nonneg b]
    exact sound_i hB hr le_rfl hA waves hb hk hT hη he hpos hκ
      (fun h => (step h hsize).mono hb hk (le_constant hB.le)) run
  · intro valid s hs bounds
    exact sound_ii hB hr le_rfl waves hb hk hT hη he hpos hκ valid hs bounds

/-- Directly supplies the sound field of Estimates with the common
bootstrap constant C and any smaller admissible thresholds. -/
theorem sound_for_bootstrap {η₀ r : ℝ} (hB : 0 < B) (hr : 0 < ρ)
    (hC : constant B ≤ C) (he₀ : η₀ ≤ etaMax ρ) (hr' : r ≤ 1/2)
    (hA : 0 ≤ A 0) (waves : ∀ b k T : ℝ, WaveInputs G U A K B ρ b k T)
    (step : ∀ b l : ℝ, 0 < b → 0 ≤ l → b + l ≤ r → Restart G U A K b l C) :
    ∀ b k T η : ℝ, 0 < b → 0 ≤ k → b + k ≤ r → 0 < T →
      0 < η → η ≤ η₀ → k + b^2 ≤ r * η → Controlled G U A K b k T →
      ∀ᵐ t : ℝ, t ∈ Icc 0 T → A t ≤ A 0 + C / η * (k + b^2) + C * η * b := by
  intro b k T η hb hk hsize hT hη he hκ run
  exact sound_i hB hr hC hA (waves b k T) hb.le hk hT hη (he.trans he₀) (by positivity)
    (hκ.trans (mul_le_mul_of_nonneg_right hr' hη.le))
    (fun _ => Growth.of_restart run (step _ _ hb hk hsize)) run

/-- Assemble the bootstrap inputs with Proposition 5.3(i) proved from
the wave lemmas and the same local step used for continuation. -/
theorem Estimates.of_wave_inputs {u : Profile} {δ L η₀ r : ℝ}
    (hB : 0 < B) (hr : 0 < ρ) (hC : constant B ≤ C) (he₀ : η₀ ≤ etaMax ρ)
    (hr' : r ≤ 1/2) (hA : 0 ≤ A 0) (waves : ∀ b k T : ℝ, WaveInputs G U A K B ρ b k T)
    (data : U 0 = u) (init : WaveBounds A K (L * δ) (L * δ) 0)
    (step : ∀ b l : ℝ, 0 < b → 0 ≤ l → b + l ≤ r → Restart G U A K b l C)
    (contacts : ∀ b k T : ℝ, 0 < b → 0 ≤ k → b + k ≤ r → 0 < T →
      Controlled G U A K b k T →
      ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ K 0 + C * (δ^2 + b^3))
    (size : ∀ b k t : ℝ, 0 < b → 0 ≤ k → b + k ≤ r → 0 ≤ t → RegularTime G U t →
      WaveBounds A K b k t → VarLe (U t) (C * (b + k)))
    (lower : (∀ t ≥ 0, PeriodBV (U t)) → LowerVariation U) :
    Estimates G u U A K δ L C η₀ r :=
  ⟨data, init, step, contacts, sound_for_bootstrap hB hr hC he₀ hr' hA waves step, size, lower⟩

end PeriodicEuler
end
end
