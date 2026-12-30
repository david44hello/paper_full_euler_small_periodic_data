-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace PeriodicEuler
namespace LongSources

set_option autoImplicit false

variable {ι α : Type*} {I : Finset ι} {J T : Finset α} {D S v : α → ℝ}
  {b ε R M : ℝ}

/-- A short-step estimate on every subfamily passing both tests. The width
is the maximum over the composite strip and ε can be the largest square
root of a mesh size over all the runs. -/
def RowBudget (J : Finset α) (D v : α → ℝ) (b ε R : ℝ) : Prop :=
  ∀ U ⊆ J, (∀ j ∈ U, b * D j ≤ v j ∧ ε ≤ v j) → ∑ j ∈ U, v j ^ 3 ≤ R

theorem RowBudget.nonneg (h : RowBudget J D v b ε R) : 0 ≤ R := by
  simpa using h ∅ (empty_subset _) (by simp)

/-- Lemma 4.5, finite scalar estimate. At a dense column the largest entry
passes the width test. Either it also passes the cutoff, or the entire column
costs at most (M ε)³. A tie needs no choice of a common maximizing row. -/
theorem sum_cubes_le {y : ι → α → ℝ} {r : ι → ℝ}
    (hM : (I.card : ℝ) ≤ M) (hε : 0 ≤ ε)
    (hy : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ y i j)
    (hs : ∀ j ∈ J, S j = ∑ i ∈ I, y i j)
    (hr : ∀ i ∈ I, RowBudget J D (y i) b ε (r i))
    (hT : T ⊆ J) (hd : ∀ j ∈ T, M * b * D j ≤ S j) :
    ∑ j ∈ T, S j ^ 3 ≤ M ^ 3 * (∑ i ∈ I, r i) + T.card * (M * ε) ^ 3 := by
  have hm : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  let keep (i : ι) (j : α) := b * D j ≤ y i j ∧ ε ≤ y i j
  let z (i : ι) (j : α) := if keep i j then y i j ^ 3 else 0
  have hz (i) (hi : i ∈ I) (j) (hj : j ∈ T) : 0 ≤ z i j := by
    unfold z
    split
    · exact pow_nonneg (hy i hi j (hT hj)) _
    · exact le_rfl
  have row (i) (hi : i ∈ I) : ∑ j ∈ T, z i j ≤ r i := by
    unfold z
    rw [← sum_filter]
    exact hr i hi _ ((filter_subset _ _).trans hT) fun _ hj => (mem_filter.mp hj).2
  have col (j) (hj : j ∈ T) :
      S j ^ 3 ≤ M ^ 3 * (∑ i ∈ I, z i j) + (M * ε) ^ 3 := by
    have hs₀ : 0 ≤ S j := by
      rw [hs j (hT hj)]
      exact sum_nonneg fun i hi => hy i hi j (hT hj)
    by_cases tiny : S j ≤ M * ε
    · exact (pow_le_pow_left₀ hs₀ tiny 3).trans (le_add_of_nonneg_left
        (mul_nonneg (pow_nonneg hm _) (sum_nonneg fun i hi => hz i hi j hj)))
    have hI : I.Nonempty := by
      by_contra! h
      apply tiny
      rw [hs j (hT hj), h, sum_empty]
      exact mul_nonneg hm hε
    obtain ⟨i, hi, hmax⟩ := exists_max_image I (fun k => y k j) hI
    have hpos : 0 < M := lt_of_lt_of_le (by exact_mod_cast card_pos.mpr hI) hM
    have htop : S j ≤ M * y i j := calc
      _ = ∑ k ∈ I, y k j := hs j (hT hj)
      _ ≤ ∑ _k ∈ I, y i j := sum_le_sum hmax
      _ = (I.card : ℝ) * y i j := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (hy i hi j (hT hj))
    have hk : keep i j := by
      constructor
      · exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact (hd j hj).trans htop) hpos
      · exact le_of_mul_le_mul_left ((le_of_not_ge tiny).trans htop) hpos
    refine (pow_le_pow_left₀ hs₀ htop 3).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm _)
    simpa [z, hk] using
      (single_le_sum (f := fun k => z k j) (fun k hk' => hz k hk' j hj) hi)
  refine (sum_le_sum col).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := T), sum_const, nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum row) (pow_nonneg hm _)) _

/-- Each step has one source row and four rows indexed by time side
(initial or terminal) and sound family. -/
abbrev Row (N : ℕ) := Fin N × Option (Bool × Bool)

theorem card_row (N : ℕ) : Fintype.card (Row N) = 5 * N := by
  simp [Row, Fintype.card_prod, Fintype.card_option, Nat.mul_comm]

/-- The scalar data furnished by a chain. M is a uniform upper bound for
5N, so the constants do not depend on the choice of good times. -/
structure Rows (J : Finset α) (D S : α → ℝ) (M b ε R : ℝ) where
  N : ℕ
  count : 5 * (N : ℝ) ≤ M
  y : Row N → α → ℝ
  nonneg : ∀ i, ∀ j ∈ J, 0 ≤ y i j
  mass : ∀ j ∈ J, S j = ∑ i, y i j
  budget : ∀ i, RowBudget J D (y i) b ε R

theorem Rows.mass_nonneg (h : Rows J D S M b ε R) (j : α) (hj : j ∈ J) :
    0 ≤ S j := by
  rw [h.mass j hj]
  exact sum_nonneg fun i _ => h.nonneg i j hj

/-- The error is uniform over subfamilies of the fixed finite family J.
The first part propagates the error e in each row budget. -/
def error (J : Finset α) (M ε e : ℝ) : ℝ :=
  M ^ 4 * e + J.card * (M * ε) ^ 3

variable {C κ G e : ℝ}

/-- Lemma 4.5 in the form used by the rarefaction and compression estimates.
Take G to be any common upper bound for the step concentrations, in particular
their maximum. The threshold constant is M b and the cubic constant is M⁴ C. -/
theorem Rows.long_sources
    (h : Rows J D S M (b * κ) ε (C * κ ^ 3 * G + e))
    (hε : 0 ≤ ε) (hR : 0 ≤ C * κ ^ 3 * G + e)
    (hT : T ⊆ J) (hd : ∀ j ∈ T, M * b * κ * D j ≤ S j) :
    ∑ j ∈ T, S j ^ 3 ≤ M ^ 4 * C * κ ^ 3 * G + error J M ε e := by
  have hm : ((univ : Finset (Row h.N)).card : ℝ) ≤ M := by
    rw [card_univ, card_row, Nat.cast_mul, Nat.cast_ofNat]
    exact h.count
  have hm₀ := (Nat.cast_nonneg _).trans hm
  refine (sum_cubes_le (y := h.y) (r := fun _ => C * κ ^ 3 * G + e) hm hε
    (fun i _ => h.nonneg i) h.mass (fun i _ => h.budget i) hT
    (fun j hj => by rw [← mul_assoc M b κ]; exact hd j hj)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have ht : (T.card : ℝ) ≤ J.card := by exact_mod_cast card_le_card hT
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hR) (pow_nonneg hm₀ 3))
    (mul_le_mul_of_nonneg_right ht (show 0 ≤ (M * ε) ^ 3 by positivity))).trans_eq ?_
  unfold error
  ring

variable {τ : Type*} {l : Filter τ}

theorem tendsto_error (J : Finset α) (M : ℝ) {cut err : τ → ℝ}
    (hc : Tendsto cut l (𝓝 0)) (he : Tendsto err l (𝓝 0)) :
    Tendsto (fun t => error J M (cut t) (err t)) l (𝓝 0) := by
  simpa [error] using (he.const_mul (M ^ 4)).add
    (((hc.const_mul M).pow 3).const_mul (J.card : ℝ))

/-- The dense subfamily, the entries, widths and even the number of steps
can change along the filter. No convergence of individual strips is needed. -/
theorem limsup_long_sources [NeBot l] {cut err : τ → ℝ}
    {width mass : τ → α → ℝ} {family : τ → Finset α}
    (hc : Tendsto cut l (𝓝 0)) (he : Tendsto err l (𝓝 0))
    (h : ∀ᶠ t in l, 0 ≤ cut t ∧ 0 ≤ C * κ ^ 3 * G + err t ∧
      Nonempty (Rows J (width t) (mass t) M (b * κ) (cut t) (C * κ ^ 3 * G + err t)) ∧
      family t ⊆ J ∧ (∀ j ∈ family t, M * b * κ * width t j ≤ mass t j)) :
    limsup (fun t => ∑ j ∈ family t, mass t j ^ 3) l ≤ M ^ 4 * C * κ ^ 3 * G := by
  have ht : Tendsto (fun t => M ^ 4 * C * κ ^ 3 * G + error J M (cut t) (err t)) l
      (𝓝 (M ^ 4 * C * κ ^ 3 * G)) := by
    simpa using (tendsto_error J M hc he).const_add (M ^ 4 * C * κ ^ 3 * G)
  refine (limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  · filter_upwards [h] with t ht'
    obtain ⟨hε, hR, ⟨rows⟩, hT, hd⟩ := ht'
    exact rows.long_sources hε hR hT hd
  · apply isCoboundedUnder_le_of_eventually_le l (x := (0 : ℝ))
    filter_upwards [h] with t ht'
    obtain ⟨_, _, ⟨rows⟩, hT, _⟩ := ht'
    exact sum_nonneg fun j hj => pow_nonneg (rows.mass_nonneg j (hT hj)) _

/-! ## Inputs from the short runs

Only this part uses the five particular terms in the definition of the
composite source. Disjointness, the cross-sections at the ends of a run,
and the estimates on the sampled data enter through Step.Estimates.
-/

theorem RowBudget.mono {D' : α → ℝ} {b' ε' R' : ℝ} (h : RowBudget J D v b ε R)
    (hd : ∀ j ∈ J, b * D j ≤ b' * D' j) (hc : ε ≤ ε') (hr : R ≤ R') :
    RowBudget J D' v b' ε' R' := by
  intro U hU htest
  exact (h U hU fun j hj => ⟨(hd j (hU hj)).trans (htest j hj).1,
    hc.trans (htest j hj).2⟩).trans hr

/-- Transfer both tests to the unweighted endpoint strength. A zero
coefficient gives a zero row independently of the endpoint tests. -/
theorem RowBudget.scale {a b' ε' : ℝ} (h : RowBudget J D v b ε R)
    (hD : ∀ j ∈ J, 0 ≤ D j) (ha : 0 ≤ a) (hb : a * b ≤ b') (hc : a * ε ≤ ε') :
    RowBudget J D (fun j => a * v j) b' ε' (a ^ 3 * R) := by
  intro U hU htest
  simp only [mul_pow, ← mul_sum]
  rcases ha.eq_or_lt with hz | hp
  · simp [← hz]
  refine mul_le_mul_of_nonneg_left (h U hU ?_) (pow_nonneg hp.le _)
  intro j hj
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (hD j (hU hj))).trans (htest j hj).1
  · exact le_of_mul_le_mul_left (hc.trans (htest j hj).2) hp

/-- One short run. The weight a is A². In V the first index is the time
side (false for initial, true for terminal), the second is the sound family.
The cutoff is the square root of the mesh size. The last two fields are
the sampled concentration at 2B and the exact concentration at B. -/
structure Step (α : Type*) where
  a : ℝ
  src : α → ℝ
  V : Bool → Bool → α → ℝ
  cutoff : ℝ
  W : ℝ
  sample : ℝ
  conc : ℝ

def Step.mass (u : Step α) (j : α) : ℝ :=
  u.src j + u.a * (∑ f, u.V false f j) + u.a * (∑ f, u.V true f j)

def Step.entry (u : Step α) : Option (Bool × Bool) → α → ℝ
  | none => u.src
  | some (s, f) => fun j => u.a * u.V s f j

theorem Step.mass_eq (u : Step α) (j : α) : u.mass j = ∑ k, u.entry k j := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Step.mass, Step.entry, ← mul_sum]
  ring

variable {B : ℝ} {u : Step α}

/-- Geometric inputs for one step. B here denotes B_* in the width tests.
The source budget is Lemma 4.3. The terminal budget uses disjoint strips of
kind (a), and the initial budget uses the split into open sections and jump
shares. Lemma 4.4 and restart compare W and the sampled concentration to G. -/
structure Step.Estimates (u : Step α) (J : Finset α) (D : α → ℝ)
    (B κ C G ε e : ℝ) : Prop where
  weight : 0 ≤ u.a
  small : u.a ≤ 4 * κ
  mesh : u.cutoff ≤ ε
  src_nonneg : ∀ j ∈ J, 0 ≤ u.src j
  V_nonneg : ∀ s f, ∀ j ∈ J, 0 ≤ u.V s f j
  source : RowBudget J D u.src (C * κ * B) (u.cutoff / 2) (C * κ ^ 3 * u.W)
  terminal : ∀ f, RowBudget J D (u.V true f) B u.cutoff u.W
  initial : ∀ f, RowBudget J D (u.V false f) B 0 (C * u.sample)
  dense : u.W ≤ C * u.sample
  restart : u.sample ≤ u.conc + e
  peak : u.conc ≤ G

theorem Step.Estimates.entry_nonneg (h : u.Estimates J D B κ C G ε e)
    (k : Option (Bool × Bool)) (j : α) (hj : j ∈ J) : 0 ≤ u.entry k j := by
  rcases k with _ | ⟨s, f⟩
  · exact h.src_nonneg j hj
  · exact mul_nonneg h.weight (h.V_nonneg s f j hj)

/-- One common test and one common budget for all five rows. The factor 64
comes from cubing the inequality A² ≤ 4κ. -/
theorem Step.Estimates.entry_budget (h : u.Estimates J D B κ C G ε e)
    (hD : ∀ j ∈ J, 0 ≤ D j) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hκ : 0 ≤ κ) (hsmall : 4 * κ ≤ 1) (hε : 0 ≤ ε) (k : Option (Bool × Bool)) :
    RowBudget J D (u.entry k) (max C 4 * B * κ) ε
      (max C 64 * C * κ ^ 3 * (G + e)) := by
  have hs : C * u.sample ≤ C * (G + e) :=
    mul_le_mul_of_nonneg_left (h.restart.trans (add_le_add_left h.peak e)) hC
  have hw := h.dense.trans hs
  have hn := (h.terminal true).nonneg.trans hw
  have bound {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ max C 64 * κ ^ 3)
      (ht : t ≤ C * (G + e)) :
      r * t ≤ max C 64 * C * κ ^ 3 * (G + e) := by
    exact ((mul_le_mul_of_nonneg_left ht hr).trans
      (mul_le_mul_of_nonneg_right hr' hn)).trans_eq (by ring)
  rcases k with _ | ⟨s, f⟩
  · have hb : C * κ * B ≤ max C 4 * B * κ := by
      rw [mul_right_comm C κ B]
      gcongr
      exact le_max_left _ _
    exact h.source.mono (fun j hj => mul_le_mul_of_nonneg_right hb (hD j hj))
      (by linarith only [h.mesh, hε])
      (bound (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hw)
  · have hv : RowBudget J D (u.V s f) B ε (C * (G + e)) := by
      cases s
      · exact (h.initial f).mono (fun _ _ => le_rfl) hε hs
      · exact (h.terminal f).mono (fun _ _ => le_rfl) h.mesh hw
    have hb : u.a * B ≤ max C 4 * B * κ := calc
      _ ≤ 4 * κ * B := mul_le_mul_of_nonneg_right h.small hB
      _ ≤ max C 4 * κ * B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hκ) hB
      _ = _ := mul_right_comm _ _ _
    have ha : u.a ^ 3 ≤ max C 64 * κ ^ 3 := calc
      _ ≤ (4 * κ) ^ 3 := pow_le_pow_left₀ h.weight h.small _
      _ = 64 * κ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (hv.scale hD h.weight hb (mul_le_of_le_one_left hε (h.small.trans hsmall))).mono
      (fun _ _ => le_rfl) le_rfl (bound (pow_nonneg h.weight _) ha le_rfl)

/-- Assemble the rows directly from the defining sum of the composite
source. The sampled concentration error e contributes to each row budget
with the same coefficient as the exact concentration. -/
def Rows.ofSteps {N : ℕ} {steps : Fin N → Step α}
    (hM : 5 * (N : ℝ) ≤ M) (hD : ∀ j ∈ J, 0 ≤ D j)
    (hS : ∀ j ∈ J, S j = ∑ i, (steps i).mass j)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hsmall : 4 * κ ≤ 1) (hε : 0 ≤ ε)
    (h : ∀ i, (steps i).Estimates J D B κ C G ε e) :
    Rows J D S M (max C 4 * B * κ) ε
      (max C 64 * C * κ ^ 3 * G + max C 64 * C * κ ^ 3 * e) where
  N := N
  count := hM
  y i := (steps i.1).entry i.2
  nonneg i := (h i.1).entry_nonneg i.2
  mass j hj := by
    rw [hS j hj, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (steps i).mass_eq j
  budget i := by
    rw [← mul_add]
    exact (h i.1).entry_budget hD hB hC hκ hsmall hε i.2

/-- Lemma 4.5 with only the short-run estimates as inputs. With ε the
square root of the largest mesh size, the last term is O(ε³) for fixed J. -/
theorem long_sources_of_steps {N : ℕ} {steps : Fin N → Step α}
    (hM : 5 * (N : ℝ) ≤ M) (hD : ∀ j ∈ J, 0 ≤ D j)
    (hS : ∀ j ∈ J, S j = ∑ i, (steps i).mass j)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hsmall : 4 * κ ≤ 1)
    (hε : 0 ≤ ε) (hG : 0 ≤ G + e) (h : ∀ i, (steps i).Estimates J D B κ C G ε e)
    (hT : T ⊆ J) (hd : ∀ j ∈ T, M * (max C 4 * B) * κ * D j ≤ S j) :
    ∑ j ∈ T, S j ^ 3 ≤
      M ^ 4 * (max C 64 * C) * κ ^ 3 * (G + e) + J.card * (M * ε) ^ 3 := by
  have rows := Rows.ofSteps hM hD hS hB hC hκ hsmall hε h
  refine (rows.long_sources hε ?_ hT hd).trans_eq ?_
  · rw [← mul_add]
    positivity
  · unfold error
    ring

end LongSources
end PeriodicEuler
end
end
