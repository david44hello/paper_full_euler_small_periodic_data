-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Merges

set_option autoImplicit false

/-! The same-family term of Lemma 4.8. A multiset records the signed
strengths in one strip. We keep track of both the interaction cost and the
source, i.e. the absolute change of the signed sum at each interaction. -/

def cost (x y : ℝ) : ℝ := |x * y| * (|x| + |y|)

def shockCube (x : ℝ) : ℝ := max (-x) 0 ^ 3

def mass (s : Multiset ℝ) : ℝ := (s.map abs).sum

def shocks (s : Multiset ℝ) : ℝ := (s.map shockCube).sum

/-- Insert an outgoing wave, omitting a zero strength. -/
def emit (x : ℝ) (r : Multiset ℝ) : Multiset ℝ := if x = 0 then r else x ::ₘ r

variable {x y z M : ℝ} {s t u : Multiset ℝ} {c d p q : ℝ}

@[simp] theorem mass_cons (x : ℝ) (r : Multiset ℝ) :
    mass (x ::ₘ r) = |x| + mass r := by simp [mass]

@[simp] theorem shocks_cons (x : ℝ) (r : Multiset ℝ) :
    shocks (x ::ₘ r) = shockCube x + shocks r := by simp [shocks]

@[simp] theorem mass_emit (x : ℝ) (r : Multiset ℝ) :
    mass (emit x r) = |x| + mass r := by
  by_cases h : x = 0 <;> simp [emit, h]

@[simp] theorem shocks_emit (x : ℝ) (r : Multiset ℝ) :
    shocks (emit x r) = shockCube x + shocks r := by
  by_cases h : x = 0 <;> simp [emit, h, shockCube]

theorem mass_nonneg (s : Multiset ℝ) : 0 ≤ mass s := by
  induction s using Multiset.induction_on with
  | empty => simp [mass]
  | cons x r ih => rw [mass_cons]; exact add_nonneg (abs_nonneg x) ih

theorem shocks_nonneg (s : Multiset ℝ) : 0 ≤ shocks s := by
  induction s using Multiset.induction_on with
  | empty => simp [shocks]
  | cons x r ih =>
    rw [shocks_cons]
    exact add_nonneg (pow_nonneg (le_max_right _ _) _) ih

theorem shocks_le_cube (s : Multiset ℝ) : shocks s ≤ mass s ^ 3 := by
  induction s using Multiset.induction_on with
  | empty => simp [shocks, mass]
  | cons x r ih =>
    rw [shocks_cons, mass_cons]
    have hx : shockCube x ≤ |x| ^ 3 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (neg_le_abs x) (abs_nonneg x)) _
    have hr := mass_nonneg r
    linarith only [hx, ih, show 0 ≤ |x| * mass r * (|x| + mass r) by positivity]

/-- One-sided cubic growth, allowing an overestimate of the increment. -/
private theorem cube_diff_le {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (he : 0 ≤ e) (hd : a - b ≤ e) :
    a ^ 3 - b ^ 3 ≤ 3 * M ^ 2 * e := by
  rcases le_total a b with h | h
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ ha h 3)).trans (by positivity)
  have hfac : a ^ 2 + a * b + b ^ 2 ≤ 3 * M ^ 2 := by
    linarith only [pow_le_pow_left₀ ha haM 2, pow_le_pow_left₀ hb h 2,
      mul_le_mul_of_nonneg_left h ha]
  calc
    _ = (a ^ 2 + a * b + b ^ 2) * (a - b) := by ring
    _ ≤ _ := mul_le_mul hfac hd (sub_nonneg.mpr h) (by positivity)

private theorem split_cube (x : ℝ) : |x| ^ 3 = shockCube x + max x 0 ^ 3 := by
  rcases le_total x 0 with h | h
  · simp [shockCube, abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [shockCube, abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

/-- An admissible merge cannot increase the sum of rarefaction cubes. -/
private theorem rarefaction_le (h : ¬ (0 < x ∧ 0 < y)) :
    max (x + y) 0 ^ 3 ≤ max x 0 ^ 3 + max y 0 ^ 3 := by
  by_cases hx : 0 < x
  · have hy := le_of_not_gt (fun hy => h ⟨hx, hy⟩)
    exact (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (add_le_of_nonpos_right hy) le_rfl) 3).trans
        (le_add_of_nonneg_right (pow_nonneg (le_max_right _ _) _))
  · exact (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (add_le_of_nonpos_left (le_of_not_gt hx)) le_rfl) 3).trans
        (le_add_of_nonneg_left (pow_nonneg (le_max_right _ _) _))

/-- For two shocks the cube gain is exactly three times the cost.
For opposite signs the drop in total strength pays the deficit. -/
theorem merge_le (h : ¬ (0 < x ∧ 0 < y)) (hm : |x| + |y| ≤ M) :
    3 * cost x y ≤ shockCube (x + y) - shockCube x - shockCube y +
      3 * M ^ 2 * (|x| + |y| - |x + y|) := by
  have hg := cube_diff_le (add_nonneg (abs_nonneg x) (abs_nonneg y))
    (abs_nonneg (x + y)) hm (sub_nonneg.mpr (abs_add_le x y)) le_rfl
  unfold cost
  rw [abs_mul]
  linarith only [hg, split_cube x, split_cube y, split_cube (x + y), rarefaction_le h]

private theorem abs_le_source (x z : ℝ) : |z| ≤ |x| + |z - x| := by
  simpa using abs_add_le x (z - x)

/-- Perturb a single signed strength. The decrease of its negative part
is at most half the mass loss plus half the source. -/
theorem change_le (hm : |x| ≤ M) (z : ℝ) :
    shockCube x - shockCube z ≤ 3 * M ^ 2 * (|x| + |z - x| - |z|) := by
  have htri := abs_le_source x z
  refine cube_diff_le (le_max_right _ _) (le_max_right _ _)
    ((max_le (neg_le_abs x) (abs_nonneg x)).trans hm) (sub_nonneg.mpr htri) ?_
  have hpart (a : ℝ) : 2 * max (-a) 0 = |a| - a := by
    rcases le_total a 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
      ring
  linarith only [htri, hpart x, hpart z, le_abs_self (z - x)]

/-- A step records the interaction cost first and the source second.
The arbitrary remainder `r` permits any pair, including two equal entries.
A change with initial or final strength zero models a birth or death. -/
inductive Move : Multiset ℝ → Multiset ℝ → ℝ → ℝ → Prop where
  | merge (r : Multiset ℝ) (x y z : ℝ) (h : ¬ (0 < x ∧ 0 < y)) :
      Move (x ::ₘ y ::ₘ r) (emit z r) (cost x y) |z - (x + y)|
  | change (r : Multiset ℝ) (x z : ℝ) :
      Move (emit x r) (emit z r) 0 |z - x|

/-- A finite sequence with the sums of its costs and its sources. -/
inductive Chain : Multiset ℝ → Multiset ℝ → ℝ → ℝ → Prop where
  | refl (s : Multiset ℝ) : Chain s s 0 0
  | cons {s t u : Multiset ℝ} {c d p q : ℝ} :
      Move s t c p → Chain t u d q → Chain s u (c + d) (p + q)

theorem Move.exactMerge (r : Multiset ℝ) (h : ¬ (0 < x ∧ 0 < y)) :
    Move (x ::ₘ y ::ₘ r) (emit (x + y) r) (cost x y) 0 := by
  simpa using Move.merge r x y (x + y) h

/-- Prepend the exact move of T2 without changing the source. -/
theorem Chain.merge (h : ¬ (0 < x ∧ 0 < y)) (tail : Chain (emit (x + y) s) t c q) :
    Chain (x ::ₘ y ::ₘ s) t (cost x y + c) q := by
  simpa using Chain.cons (Move.exactMerge s h) tail

theorem Chain.trans (a : Chain s t c p) (b : Chain t u d q) :
    Chain s u (c + d) (p + q) := by
  induction a with
  | refl => simpa
  | cons step _ ih => simpa only [add_assoc] using Chain.cons step (ih b)

theorem Move.source_nonneg (a : Move s t c p) : 0 ≤ p := by
  cases a <;> exact abs_nonneg _

theorem Chain.source_nonneg (a : Chain s t c p) : 0 ≤ p := by
  induction a with
  | refl => exact le_rfl
  | cons step _ ih => exact add_nonneg step.source_nonneg ih

/-- A perturbed merge factors into exact superposition and a change.
The same source controls both the mass increase and the cube error. -/
theorem Move.estimate (a : Move s t c p) (hm : mass s ≤ M) :
    mass t ≤ mass s + p ∧
    3 * c ≤ shocks t - shocks s + 3 * M ^ 2 * (mass s + p - mass t) := by
  cases a with
  | merge r x y z h =>
    simp only [mass_cons, mass_emit, shocks_cons, shocks_emit] at hm ⊢
    have hxy : |x| + |y| ≤ M := by linarith only [hm, mass_nonneg r]
    constructor
    · linarith only [abs_le_source (x + y) z, abs_add_le x y]
    · linarith only [merge_le h hxy, change_le ((abs_add_le x y).trans hxy) z]
  | change r x z =>
    simp only [mass_emit, shocks_emit] at hm ⊢
    have hx : |x| ≤ M := by linarith only [hm, mass_nonneg r]
    constructor
    · linarith only [abs_le_source x z]
    · linarith only [change_le hx z]

/-- The mass and shock-cube ledger, with a fixed upper bound on initial
mass plus the total source. Keeping the endpoint terms allows continuation. -/
theorem Chain.telescope (a : Chain s t c p) (hm : mass s + p ≤ M) :
    mass t ≤ mass s + p ∧
    3 * c ≤ shocks t - shocks s + 3 * M ^ 2 * (mass s + p - mass t) := by
  induction a with
  | refl => simp
  | cons step tail ih =>
    have hq := tail.source_nonneg
    obtain ⟨hstep, hc⟩ := step.estimate (M := M)
      (by linarith only [hm, step.source_nonneg, hq])
    obtain ⟨ht, hd⟩ := ih (by linarith only [hm, hstep])
    exact ⟨by linarith only [ht, hstep], by linarith only [hc, hd]⟩

/-- Same-family estimate in a strip of Lemma 4.8, before its terminal
time. The source is the sum of the absolute net strength changes. -/
theorem Chain.cost_le_cube (a : Chain s t c p) (hm : mass s + p ≤ M) :
    c ≤ M ^ 3 := by
  obtain ⟨htp, hc⟩ := a.telescope hm
  have ht := htp.trans hm
  have ht₀ := mass_nonneg t
  have hz : shocks t ≤ M ^ 2 * mass t := calc
    shocks t ≤ mass t ^ 3 := shocks_le_cube t
    _ = mass t ^ 2 * mass t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀ ht 2) ht₀
  linarith only [hc, shocks_nonneg s, hz, mul_le_mul_of_nonneg_left hm (sq_nonneg M),
    mul_nonneg (sq_nonneg M) ht₀]

/-- T2. Starting at the empty chain and prepending arbitrary exact merges
with `Chain.merge` leaves source zero. Zero entries are allowed. -/
theorem Chain.t2 (a : Chain s t c 0) : c ≤ (4 / 3 : ℝ) * mass s ^ 3 := by
  have h := a.cost_le_cube (M := mass s) (by simp)
  linarith only [h, pow_nonneg (mass_nonneg s) 3]

/-- The final pair is charged for its incoming strengths only. Append a
formal exact merge so its cost is included with no extra source. -/
theorem Chain.with_terminal (a : Chain s (x ::ₘ y ::ₘ t) c p)
    (hm : mass s + p ≤ M) (h : ¬ (0 < x ∧ 0 < y)) :
    c + cost x y ≤ M ^ 3 := by
  have last : Chain (x ::ₘ y ::ₘ t) (emit (x + y) t) (cost x y) 0 := by
    simpa using Chain.merge h (Chain.refl (emit (x + y) t))
  exact (a.trans last).cost_le_cube (by simpa using hm)

/-- Sum the same-family term of (created) over finitely many strips.
A final cancellation may be included as a formal exact merge in its strip. -/
theorem sum_cost_le {ι : Type*} (I : Finset ι) (C B : ι → ℝ)
    (h : ∀ i ∈ I, ∃ s t p, Chain s t (C i) p ∧ mass s + p ≤ B i) :
    ∑ i ∈ I, C i ≤ ∑ i ∈ I, B i ^ 3 := by
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨_, _, _, a, hm⟩ := h i hi
  exact a.cost_le_cube hm

end Merges
end PeriodicEuler
end
end
