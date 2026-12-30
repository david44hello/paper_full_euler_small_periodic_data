-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Euler

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Width

set_option autoImplicit false

/-! The second front estimate of the width lemma. Read the states from
left to right, including every intervening wave. Only w waves advance the
argument of the coefficient frozen at the left boundary. -/

/-- In the coordinates (φ,S), write √c as `g S φ`. Only the derivative in
φ is needed. Both Lipschitz bounds are local to the chart. -/
structure SqrtChart (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  lip : ∀ {x y s r : ℝ}, (x,s) ∈ Ω → (y,r) ∈ Ω →
    |g s x - g r y| ≤ M * (|x - y| + |s - r|)
  diff : ∀ {x s : ℝ}, (x,s) ∈ Ω → DifferentiableAt ℝ (g s) x
  slope : ∀ {x y s r : ℝ}, (x,s) ∈ Ω → (y,r) ∈ Ω →
    |deriv (g s) x - deriv (g r) y| ≤ M * (|x - y| + |s - r|)

variable {Ω : Set (ℝ × ℝ)} {g : ℝ → ℝ → ℝ} {M : ℝ}

/-- Comparing two horizontal increments of the same signed length costs
the distance between their starting points times that length. Apply the
mean value theorem to the difference, using a common parameter. -/
theorem SqrtChart.translate (h : SqrtChart Ω g M) {x y s r σ : ℝ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, (x + t * σ,s) ∈ Ω)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, (y + t * σ,r) ∈ Ω) :
    |(g s (x + σ) - g s x) - (g r (y + σ) - g r y)| ≤
      M * (|x - y| + |s - r|) * |σ| := by
  let f := fun t : ℝ => g s (x + t * σ) - g r (y + t * σ)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f ((deriv (g s) (x + t * σ) - deriv (g r) (y + t * σ)) * σ) t := by
    have ha (a : ℝ) : HasDerivAt (fun u : ℝ => a + u * σ) σ t := by
      simpa using (((hasDerivAt_id' t).mul_const σ).const_add a)
    rw [sub_mul]
    exact ((h.diff (hx t ht)).hasDerivAt.comp t (ha x)).sub
      ((h.diff (hy t ht)).hasDerivAt.comp t (ha y))
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have ht' := Ioo_subset_Icc_self ht
  rw [(hd t ht').deriv, sub_zero, div_one] at he
  have hs := h.slope (hx t ht') (hy t ht')
  rw [add_sub_add_right_eq_sub] at hs
  calc
    _ = |f 1 - f 0| := by simp only [f, one_mul, zero_mul, add_zero]; ring_nf
    _ ≤ _ := by rw [← he, abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

inductive WaveKind
  | w | z | contact | nonphysical
  deriving DecidableEq

/-- Front i separates states i and i+1 for i < size. Values after the
last state are immaterial. The row can be empty. -/
structure WaveRow where
  size : ℕ
  state : ℕ → State
  kind : ℕ → WaveKind

namespace WaveRow

variable (p : WaveRow)

def jump (f : State → ℝ) (i : ℕ) := f (p.state (i+1)) - f (p.state i)

def own (i : ℕ) := if p.kind i = .w then p.jump velocity i else 0
def other (i : ℕ) := if p.kind i = .z then |p.jump velocity i| else 0
def contact (i : ℕ) := if p.kind i = .contact then |p.jump entropy i| else 0
def extra (i : ℕ) := if p.kind i = .nonphysical then dist (p.state i) (p.state (i+1)) else 0

def partialNet (j : ℕ) := ∑ i ∈ Finset.range j, p.own i
def net := p.partialNet p.size
def Vw := ∑ i ∈ Finset.range p.size, |p.own i|
def Vz := ∑ i ∈ Finset.range p.size, p.other i
def Kp := ∑ i ∈ Finset.range p.size, p.contact i

/-- Pointwise wave laws for the chosen invariant. The two sound errors
are cubic, with the opposite sign for the linear part of a z wave. -/
def WaveLaw (φ : State → ℝ) (A B : ℝ) (i : ℕ) : Prop :=
  let σ := p.jump velocity i
  let d := p.jump φ i
  let e := |p.jump entropy i|
  match p.kind i with
  | .w => |σ| ≤ A ∧ |d - σ| + e ≤ B * |σ| ^ 3
  | .z => |σ| ≤ A ∧ |d + σ| + e ≤ B * |σ| ^ 3
  | .contact => |d| + e ≤ B * e
  | .nonphysical => |d| + e ≤ B * dist (p.state i) (p.state (i+1))

/-- A common bound on all coordinate errors except for the signed w
strength. The z variation pays for its full linear term. -/
def cost (A : ℝ) (i : ℕ) :=
  p.other i + p.contact i + A ^ 2 * (|p.own i| + p.other i) + p.extra i

variable {p} {φ : State → ℝ} {A B ε : ℝ} {i : ℕ}

private theorem cubic_le {σ : ℝ} (hB : 0 ≤ B) (hσ : |σ| ≤ A) :
    B * |σ| ^ 3 ≤ B * (A ^ 2 * |σ|) := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hσ 2) (abs_nonneg _)) hB

theorem WaveLaw.cost_le (h : p.WaveLaw φ A B i) (hB : 1 ≤ B) :
    |p.jump φ i - p.own i| + |p.jump entropy i| ≤ B * p.cost A i := by
  have hB₀ := zero_le_one.trans hB
  cases hk : p.kind i <;>
    simp [WaveLaw, cost, own, other, contact, extra, hk] at h ⊢
  · exact h.2.trans (cubic_le hB₀ h.1)
  · have ht : |p.jump φ i| ≤ |p.jump φ i + p.jump velocity i| + |p.jump velocity i| := by
      simpa using abs_sub (p.jump φ i + p.jump velocity i) (p.jump velocity i)
    linarith only [ht, h.2.trans (cubic_le hB₀ h.1),
      le_mul_of_one_le_left (abs_nonneg (p.jump velocity i)) hB]
  · exact h
  · exact h

theorem sum_jump (p : WaveRow) (f : State → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, p.jump f i = f (p.state j) - f (p.state 0) :=
  Finset.sum_range_sub (fun i => f (p.state i)) j

theorem partialNet_step_le (hi : i < p.size) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |p.partialNet i + t * p.own i| ≤ p.Vw := by
  calc
    _ ≤ |p.partialNet i| + |t * p.own i| := abs_add_le _ _
    _ ≤ (∑ j ∈ Finset.range i, |p.own j|) + |p.own i| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact add_le_add (Finset.abs_sum_le_sum_abs ..)
        (mul_le_of_le_one_left (abs_nonneg _) ht.2)
    _ ≤ p.Vw := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun _ _ _ => abs_nonneg _)

theorem own_le (hi : i < p.size) : |p.own i| ≤ p.Vw :=
  Finset.single_le_sum (f := fun j => |p.own j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr hi)

/-- All hypotheses here concern individual fronts except the usual
mesh bound on the total size of nonphysical jumps. -/
structure Increments (p : WaveRow) (φ : State → ℝ) (A B ε : ℝ) : Prop where
  one : 1 ≤ B
  waves : ∀ i < p.size, p.WaveLaw φ A B i
  mesh : ∑ i ∈ Finset.range p.size, p.extra i ≤ ε

theorem Increments.total (h : p.Increments φ A B ε) :
    (∑ i ∈ Finset.range p.size, p.cost A i) ≤
      p.Vz + p.Kp + A ^ 2 * (p.Vw + p.Vz) + ε := by
  simp only [cost, Vz, Kp, Vw, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl h.mesh

/-- Accumulated error at the left state of any front (or at the last
state), relative to transport by just the signed w strengths. -/
theorem Increments.drift (h : p.Increments φ A B ε) (hi : i ≤ p.size) :
    |φ (p.state i) - (φ (p.state 0) + p.partialNet i)| +
      |entropy (p.state i) - entropy (p.state 0)| ≤
        B * (p.Vz + p.Kp + A ^ 2 * (p.Vw + p.Vz) + ε) := by
  let err := fun j => |p.jump φ j - p.own j| + |p.jump entropy j|
  calc
    _ = |∑ j ∈ Finset.range i, (p.jump φ j - p.own j)| +
        |∑ j ∈ Finset.range i, p.jump entropy j| := by
      rw [Finset.sum_sub_distrib, sum_jump, sum_jump, sub_add_eq_sub_sub]
      rfl
    _ ≤ ∑ j ∈ Finset.range i, err j := by
      unfold err
      rw [Finset.sum_add_distrib]
      exact add_le_add (Finset.abs_sum_le_sum_abs ..) (Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ j ∈ Finset.range p.size, err j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ ∑ j ∈ Finset.range p.size, B * p.cost A j :=
      Finset.sum_le_sum fun j hj => (h.waves j (Finset.mem_range.mp hj)).cost_le h.one
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h.total (zero_le_one.trans h.one)

variable {c : State → ℝ} {cMax L : ℝ}

/-- A horizontal margin of Vw suffices for both paths in the mean value
argument. No values of the physical sound speed off the row are needed. -/
structure InChart (p : WaveRow) (φ c : State → ℝ) (Ω : Set (ℝ × ℝ))
    (g : ℝ → ℝ → ℝ) : Prop where
  margin : ∀ i ≤ p.size, ∀ u : ℝ, |u| ≤ p.Vw →
    (φ (p.state i) + u, entropy (p.state i)) ∈ Ω
  value : ∀ i ≤ p.size, g (entropy (p.state i)) (φ (p.state i)) = Real.sqrt (c (p.state i))

def frozen (p : WaveRow) (φ : State → ℝ) (g : ℝ → ℝ → ℝ) (u : ℝ) :=
  g (entropy (p.state 0)) (φ (p.state 0) + u)

def term (p : WaveRow) (c : State → ℝ) (i : ℕ) :=
  if p.kind i = .w then p.jump (Real.sqrt ∘ c) i else 0

theorem InChart.actual (h : p.InChart φ c Ω g) (hi : i ≤ p.size) :
    (φ (p.state i), entropy (p.state i)) ∈ Ω := by
  have hV : 0 ≤ p.Vw := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simpa using h.margin i hi 0 (by simpa using hV)

/-- Move the left endpoint of the ideal w increment back to the frozen
path. The right endpoint here has not yet been corrected for shock errors. -/
theorem InChart.shift (v : p.InChart φ c Ω g) (hg : SqrtChart Ω g M)
    (hi : i < p.size) :
    |(g (entropy (p.state i)) (φ (p.state i) + p.own i) - g (entropy (p.state i)) (φ (p.state i))) -
      (p.frozen φ g (p.partialNet (i+1)) - p.frozen φ g (p.partialNet i))| ≤
        M * (|φ (p.state i) - (φ (p.state 0) + p.partialNet i)| +
          |entropy (p.state i) - entropy (p.state 0)|) * |p.own i| := by
  have hs : p.partialNet (i+1) = p.partialNet i + p.own i := Finset.sum_range_succ _ _
  unfold frozen
  rw [hs, ← add_assoc]
  apply hg.translate
  · intro t ht
    apply v.margin i hi.le
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (own_le hi)
  · intro t ht
    rw [add_assoc]
    exact v.margin 0 (Nat.zero_le _) _ (partialNet_step_le hi ht)

/-- At a w wave the true right state differs from horizontal translation
by the two cubic errors. The Lipschitz bound on g controls this step. -/
theorem InChart.correct (v : p.InChart φ c Ω g) (hg : SqrtChart Ω g M)
    (h : p.Increments φ A B ε) (hi : i < p.size) (hw : p.kind i = .w) :
    |p.term c i - (g (entropy (p.state i)) (φ (p.state i) + p.own i) -
      g (entropy (p.state i)) (φ (p.state i)))| ≤ M * (B * (A ^ 2 * |p.own i|)) := by
  have hwave := h.waves i hi
  simp only [WaveLaw, hw] at hwave
  have hcubic : |p.jump φ i - p.own i| + |p.jump entropy i| ≤ B * (A ^ 2 * |p.own i|) := by
    rw [own, ite_eq_left hw]
    exact hwave.2.trans (cubic_le (zero_le_one.trans h.one) hwave.1)
  have hl := hg.lip (v.actual hi) (v.margin i hi.le _ (own_le hi))
  rw [sub_add_eq_sub_sub] at hl
  rw [term, ite_eq_left hw, v.value i hi.le]
  unfold jump
  rw [Function.comp_apply, Function.comp_apply, sub_sub_sub_cancel_right, ← v.value (i+1) hi]
  exact hl.trans (mul_le_mul_of_nonneg_left hcubic hg.nonneg)

/-- Only w fronts incur error, even when the strip contains many contacts
and nonphysical fronts. On all other fronts the frozen step is zero. -/
theorem term_error (hg : SqrtChart Ω g M) (v : p.InChart φ c Ω g)
    (h : p.Increments φ A B ε) (hi : i < p.size) :
    |p.term c i - (p.frozen φ g (p.partialNet (i+1)) - p.frozen φ g (p.partialNet i))| ≤
      M * B * ((p.Vz + p.Kp + A ^ 2 * (p.Vw + p.Vz) + ε) * |p.own i| +
        A ^ 2 * |p.own i|) := by
  by_cases hw : p.kind i = .w
  · have hs := (v.shift hg hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.drift hi.le) hg.nonneg)
        (abs_nonneg (p.own i)))
    exact (abs_sub_le _ _ _).trans
      ((add_le_add (v.correct hg h hi hw) hs).trans_eq (by ring))
  · simp [term, own, hw, partialNet, Finset.sum_range_succ]

/-- Telescoping along the frozen path works for either sign of the net
strength and allows arbitrary changes of sign in the partial sums. -/
theorem telescope (hg : SqrtChart Ω g M) (v : p.InChart φ c Ω g)
    (h : p.Increments φ A B ε) :
    |(∑ i ∈ Finset.range p.size, p.term c i) - (p.frozen φ g p.net - p.frozen φ g 0)| ≤
      M * B * ((p.Vz + p.Kp + A ^ 2 * (p.Vw + p.Vz) + ε) * p.Vw + A ^ 2 * p.Vw) := by
  let f := fun j => p.frozen φ g (p.partialNet j)
  have hf : (∑ i ∈ Finset.range p.size, (f (i+1) - f i)) =
      p.frozen φ g p.net - p.frozen φ g 0 := by
    rw [Finset.sum_range_sub]
    simp [f, net, partialNet]
  rw [← hf, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun i hi => term_error hg v h (Finset.mem_range.mp hi))).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact le_rfl

/-- The jump sum and the coefficient have the same normalization as in
the weighted width differential estimate. -/
def J (p : WaveRow) (cMax : ℝ) (c : State → ℝ) :=
  2 * Real.sqrt cMax * ∑ i ∈ Finset.range p.size, p.term c i

def F (p : WaveRow) (cMax : ℝ) (φ : State → ℝ) (g : ℝ → ℝ → ℝ) (u : ℝ) :=
  2 * Real.sqrt cMax * p.frozen φ g u

theorem hsum (hg : SqrtChart Ω g M) (v : p.InChart φ c Ω g)
    (h : p.Increments φ A B ε) (hL : 2 * Real.sqrt cMax * (M * B) ≤ L) :
    |p.J cMax c - (p.F cMax φ g p.net - p.F cMax φ g 0)| ≤
      L * ((p.Vz + p.Kp + A ^ 2 * (p.Vw + p.Vz) + ε) * p.Vw + A ^ 2 * p.Vw) := by
  have hV : 0 ≤ p.Vw := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE : 0 ≤ p.Vz + p.Kp + A ^ 2 * (p.Vw + p.Vz) + ε := by
    apply le_trans _ h.total
    refine Finset.sum_nonneg fun i _ => ?_
    unfold cost other contact extra
    split_ifs <;> positivity
  have hscale : 0 ≤ 2 * Real.sqrt cMax := by positivity
  unfold J F
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg hscale]
  apply (mul_le_mul_of_nonneg_left (telescope hg v h) hscale).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

end WaveRow

/-- The `hsum` input to `Width.piece_of_front_errors`. The row may vary
with time. Its net strength and the function frozen at its left boundary
must agree with the same N and F throughout the piece. -/
theorem hsum_of_wave_rows {I : Set ℝ} {J F w z k : ℝ → ℝ} {N A ε B L cMax : ℝ}
    {φ c : State → ℝ} (hg : SqrtChart Ω g M) (hL : 2 * Real.sqrt cMax * (M * B) ≤ L)
    (rows : ∀ t ∈ I, ∃ p : WaveRow, p.Increments φ A B ε ∧ p.InChart φ c Ω g ∧
      p.net = N ∧ p.Vw = w t ∧ p.Vz = z t ∧ p.Kp = k t ∧
      p.J cMax c = J t ∧ p.F cMax φ g = F) :
    ∀ t ∈ I, |J t - (F N - F 0)| ≤
      L * ((z t + k t + A ^ 2 * (w t + z t) + ε) * w t + A ^ 2 * w t) := by
  intro t ht
  obtain ⟨p, h, v, hn, hw, hz, hk, hj, hf⟩ := rows t ht
  rw [← hj, ← hf, ← hn, ← hw, ← hz, ← hk]
  exact WaveRow.hsum hg v h hL

end Width
end PeriodicEuler
