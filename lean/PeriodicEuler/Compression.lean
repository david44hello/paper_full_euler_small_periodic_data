-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Restart

@[expose] public section
noncomputable section
open Finset
namespace PeriodicEuler
namespace Compression

set_option autoImplicit false

/-! Theorem 4.1, finite estimates at one pair of times. The two strip
families have separate source budgets. No injectivity of the assignment
from the initial intervals to the final strips is assumed. -/

variable {ι κ α : Type*}

/-- A bound available on every subfamily meeting a density test. In the
long-strip estimate, d is the maximum width and b is C'_B κ̂. -/
def Budget (s : Finset ι) (d x : ι → ℝ) (b P : ℝ) : Prop :=
  ∀ t ⊆ s, (∀ i ∈ t, b * d i ≤ x i) → ∑ i ∈ t, x i ^ 3 ≤ P

variable {s : Finset ι} {d x y : ι → ℝ} {b P M e : ℝ}

/-- Obtain the budget on a disjoint family from its concentration. -/
theorem budget_of_concentration {U : ι → Set α}
    (hs : (s : Set ι).PairwiseDisjoint U) (hx : ∀ i, 0 ≤ x i)
    (hm : ∀ t : Finset ι, (t : Set ι).PairwiseDisjoint U → ∑ i ∈ t, x i ≤ M)
    (hp : cubeConcentration U d x b ≤ P) : Budget s d x b P := by
  intro t ht hd
  exact (sum_cubes_le_cubeConcentration hx hm (hs.subset ht) hd).trans hp

/-- Transfer the budget at half the density to the sampled rarefactions.
The error is uniform in the number of strips. -/
theorem Budget.restart (hp : Budget s d y (b / 2) P) (he : 0 ≤ e)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hm : ∑ i ∈ s, x i ≤ M) (hxy : ∀ i ∈ s, x i ≤ y i + e) :
    Budget s d x b (P + 3 * e * M ^ 2) := by
  intro t ht hd
  have hm' : ∑ i ∈ t, x i ≤ M :=
    (sum_le_sum_of_subset_of_nonneg ht (fun i hi _ => hx i hi)).trans hm
  refine (restart_sum_cubes_le he (fun i hi => hx i (ht hi)) (fun i hi => hy i (ht hi))
    hm' (fun i hi => hxy i (ht hi)) hd).trans (add_le_add ?_ le_rfl)
  exact hp _ (Subset.trans (filter_subset _ _) ht) (fun i hi => (mem_filter.mp hi).2)

/-- Discarding entries below √ζ costs at most ζ times the total mass. -/
theorem discard_small {ζ : ℝ} (hz : 0 ≤ ζ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hm : ∑ i ∈ s, x i ≤ M) :
    ∑ i ∈ s, x i ^ 3 ≤ ζ * M + ∑ i ∈ s with Real.sqrt ζ ≤ x i, x i ^ 3 := by
  calc
    _ ≤ ∑ i ∈ s, (ζ * x i + if Real.sqrt ζ ≤ x i then x i ^ 3 else 0) := by
      refine sum_le_sum fun i hi => ?_
      split
      · exact le_add_of_nonneg_left (mul_nonneg hz (hx i hi))
      · next h =>
        rw [add_zero, pow_succ]
        apply mul_le_mul_of_nonneg_right _ (hx i hi)
        exact (pow_le_pow_left₀ (hx i hi) (le_of_not_ge h) 2).trans_eq (Real.sq_sqrt hz)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_filter]
      exact add_le_add (mul_le_mul_of_nonneg_left hm hz) le_rfl

theorem sum_cubes_le_cube (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 3 ≤ (∑ i ∈ s, x i) ^ 3 := by
  rw [pow_succ _ 2, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hx i hi) (single_le_sum hx hi) 2) (hx i hi)

/-- Sum only the chosen lifted parts, even when two lifts have the same
index on the circle. -/
def grouped [DecidableEq ι] (J : Finset κ) (pick : κ → ι) (v : κ → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ J with pick j = i, v j

/-- Step 2, first inequality. Many intervals may choose the same strip. -/
theorem group_cubes [DecidableEq ι] {J : Finset κ} {I : Finset ι}
    {pick : κ → ι} {n v : κ → ℝ} (hmap : ∀ j ∈ J, pick j ∈ I)
    (hn : ∀ j ∈ J, 0 ≤ n j) (hv : ∀ j ∈ J, n j / 3 ≤ v j) :
    ∑ j ∈ J, n j ^ 3 ≤ 27 * ∑ i ∈ I, grouped J pick v i ^ 3 := by
  calc
    _ ≤ ∑ j ∈ J, 27 * v j ^ 3 := by
      refine sum_le_sum fun j hj => ?_
      have h : n j ≤ 3 * v j := by linarith only [hv j hj]
      simpa only [mul_pow, show (3 : ℝ) ^ 3 = 27 by norm_num] using
        pow_le_pow_left₀ (hn j hj) h 3
    _ ≤ _ := by
      rw [← mul_sum, ← sum_fiberwise_of_maps_to hmap (fun j => v j ^ 3)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_cubes_le_cube ?_) (by norm_num)
      intro j hj
      have hj' := (mem_filter.mp hj).1
      exact (div_nonneg (hn j hj') (by norm_num)).trans (hv j hj')

/-- Summation on any one branch of the argument. -/
theorem charge {a : ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∀ i ∈ s, x i ≤ a * y i)
    (ha : 0 ≤ a) (hp : ∑ i ∈ s, y i ^ 3 ≤ P) :
    ∑ i ∈ s, x i ^ 3 ≤ a ^ 3 * P := by
  calc
    _ ≤ ∑ i ∈ s, (a * y i) ^ 3 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (hx i hi) (h i hi) 3
    _ = a ^ 3 * ∑ i ∈ s, y i ^ 3 := by simp only [mul_pow, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (pow_nonneg ha 3)

/-- C dominates the constants in (XP), (L2), (L3) and (Xwidth).
K = 1/c₁, A = C₆, Bτ = C₄ and ρ = C'_B κ̂. The common local error ε
can be chosen after ζ. -/
structure Scale where
  C : ℝ
  K : ℝ
  A : ℝ
  B : ℝ
  τ : ℝ
  ρ : ℝ
  ζ : ℝ
  ε : ℝ
  hC : 1 ≤ C
  hK : 8 * C ≤ K
  hA : 1 ≤ A
  hτ : 0 < τ
  short : τ ≤ 1
  hB : 32 * C ≤ B * τ
  hρ : 0 ≤ ρ
  smallY : ρ * (C * (K + 1) + K) ≤ 1
  smallX : ρ * (C * (16 * A + 1)) ≤ 1
  hζ : 0 ≤ ζ
  mesh : Real.sqrt ζ ≤ τ
  hε : 0 ≤ ε
  netErr : 24 * ε ≤ Real.sqrt ζ
  widthErr : ε ≤ τ * Real.sqrt ζ

variable {p : Scale}

theorem Scale.Cpos (p : Scale) : 0 < p.C := by linarith only [p.hC]
theorem Scale.Kpos (p : Scale) : 0 < p.K := by linarith only [p.hC, p.hK]

/-- B/C₅ with C₅ = 3(5C²+1)C₄. -/
def Scale.density (p : Scale) : ℝ := 1 / (3 * (5 * p.C ^ 2 + 1) * p.τ)

/-- Data of Iⱼ, including the two lifted ends and the middle block Yⱼ.
The two end indices may coincide. -/
structure Initial (ι : Type*) where
  len : ℝ
  q : ℝ
  plus : ℝ
  first : ι
  last : ι
  left : ℝ
  right : ℝ
  middle : ℝ
  S : ℝ
  D : ℝ

namespace Initial

variable {u : Initial ι} {I : Finset ι}

def net (u : Initial ι) : ℝ := u.q - 2 * u.plus
def pick (u : Initial ι) : ι := if u.left ≤ u.right then u.last else u.first
def part (u : Initial ι) : ℝ := max u.left u.right

structure Dense (p : Scale) (u : Initial ι) : Prop where
  length : 0 ≤ u.len
  mass : 0 ≤ u.q
  rare : 0 ≤ u.plus
  dense : p.B / 2 * u.len ≤ u.q

/-- Needed only on retained compression intervals. The middle estimate
comes from (L3), the width bound from (L2). Empty middle blocks can use
zero middle, source and width. -/
structure Geometry (p : Scale) (I : Finset ι) (u : Initial ι) : Prop where
  fst_mem : u.first ∈ I
  lst_mem : u.last ∈ I
  source : 0 ≤ u.S
  ends : u.net ≤ u.left + u.right + u.middle + p.ε
  mid : u.middle ≤ p.C / p.τ * u.len + p.C * u.S + p.ε
  width : u.D ≤ p.C * (u.net + u.S) + p.ε

theorem pick_mem (g : Geometry p I u) : u.pick ∈ I := by
  unfold pick
  split
  · exact g.lst_mem
  · exact g.fst_mem

theorem twice_net (hr : ¬ u.q / 4 ≤ u.plus) : u.q ≤ 2 * u.net := by
  unfold net
  linarith only [hr]

/-- Case (a). The two errors cost at most 1/12 of n, leaving at
least 2n/3 at the ends. -/
theorem case_a (hd : Dense p u) (g : Geometry p I u)
    (hr : ¬ u.q / 4 ≤ u.plus) (hn : Real.sqrt p.ζ ≤ u.net)
    (ha : p.K * u.S ≤ u.net) : u.net / 3 ≤ u.part := by
  have hlen : p.C / p.τ * u.len ≤ u.net / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ p.hτ]
    linarith only [mul_le_mul_of_nonneg_right p.hB hd.length,
      mul_le_mul_of_nonneg_right (hd.dense.trans (twice_net hr)) p.hτ.le]
  have hsrc := mul_le_mul_of_nonneg_right p.hK g.source
  unfold part
  linarith only [hlen, hsrc, ha, g.mid, g.ends, p.netErr, hn,
    le_max_left u.left u.right, le_max_right u.left u.right]

/-- Case (b). A large source forces the width test for the long-strip
budget, even with the additive width error. -/
theorem case_b (g : Geometry p I u) (hn : Real.sqrt p.ζ ≤ u.net)
    (hb : ¬ p.K * u.S ≤ u.net) : u.net ≤ p.K * u.S ∧ p.ρ * u.D ≤ u.S := by
  have h := le_of_not_ge hb
  have hw : u.D ≤ (p.C * (p.K + 1) + p.K) * u.S := by
    linarith only [g.width, mul_le_mul_of_nonneg_left h p.Cpos.le, p.netErr, p.hε, hn, h]
  refine ⟨h, (mul_le_mul_of_nonneg_left hw p.hρ).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_of_le_one_left g.source p.smallY

end Initial


/-- Data of Xᵢ and its final interval Jᵢ. T is signed, σ is the
distinguished shock, and minus and plus refer to the sampled data. -/
structure Strip where
  len : ℝ
  minus : ℝ
  plus : ℝ
  T : ℝ
  σ : ℝ
  S : ℝ
  D : ℝ

namespace Strip

variable {v : Strip} {h : ℝ}

/-- Local estimates from the partition at t', (XP), (L1) and (Xwidth). -/
structure Geometry (p : Scale) (v : Strip) : Prop where
  shock : 0 ≤ v.σ
  source : 0 ≤ v.S
  rare : 0 ≤ v.plus
  approx : |v.T - v.σ| ≤ p.ζ
  net : v.minus - v.plus ≤ v.T + p.A * v.S + p.ε
  width : v.D ≤ p.C * (p.ζ + p.τ * v.σ + p.τ * v.S) + p.ε
  length : v.len ≤ p.C * v.D + p.ε

/-- Case (c), with the full partition error. -/
theorem case_c (g : Geometry p v) (hh : 0 ≤ h) (hc : h / 4 ≤ v.T) :
    h ^ 3 ≤ 256 * (v.σ ^ 3 + p.ζ ^ 3) := by
  have hle : h ≤ 4 * (v.σ + p.ζ) := by
    linarith only [hc, (abs_le.mp g.approx).2]
  have hconv := mul_nonneg (add_nonneg g.shock p.hζ) (sq_nonneg (v.σ - p.ζ))
  linarith only [pow_le_pow_left₀ hh hle 3, hconv]

/-- Common width reduction in (d) and (e). -/
theorem width_of_small_terminal (g : Geometry p v) (hh : Real.sqrt p.ζ ≤ h)
    (hc : ¬ h / 4 ≤ v.T) :
    v.D ≤ 4 * p.C * p.τ * h + p.C * p.τ * v.S := by
  have hz : p.ζ ≤ p.τ * h := by
    calc
      _ = Real.sqrt p.ζ * Real.sqrt p.ζ := (Real.mul_self_sqrt p.hζ).symm
      _ ≤ _ := mul_le_mul p.mesh hh (Real.sqrt_nonneg _) p.hτ.le
  have hs : v.σ ≤ h / 4 + p.ζ := by linarith only [hc, (abs_le.mp g.approx).1]
  have he := p.widthErr.trans (mul_le_mul_of_nonneg_left hh p.hτ.le)
  have hsum : p.ζ + p.τ * v.σ + p.τ * v.S ≤ 3 * (p.τ * h) + p.τ * v.S := by
    linarith only [mul_le_mul_of_nonneg_left hs p.hτ.le, hz, p.hζ,
      mul_le_of_le_one_left p.hζ p.short]
  linarith only [g.width, he, mul_le_mul_of_nonneg_left hsum p.Cpos.le,
    le_mul_of_one_le_left (p.hζ.trans hz) p.hC]

/-- Case (d). This gives both the cubic charge factor and eligibility
for the long-strip estimate. -/
theorem case_d (g : Geometry p v) (hh : Real.sqrt p.ζ ≤ h)
    (hc : ¬ h / 4 ≤ v.T) (hd : h / 4 ≤ p.A * v.S) :
    h ≤ 4 * p.A * v.S ∧ p.ρ * v.D ≤ v.S := by
  have hA : h ≤ 4 * p.A * v.S := by linarith only [hd]
  have ht := (mul_le_of_le_one_left ((Real.sqrt_nonneg _).trans hh) p.short).trans hA
  have hw : v.D ≤ p.C * (16 * p.A + 1) * v.S := by
    linarith only [width_of_small_terminal g hh hc, mul_le_mul_of_nonneg_left ht p.Cpos.le,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left g.source p.short) p.Cpos.le]
  refine ⟨hA, (mul_le_mul_of_nonneg_left hw p.hρ).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_of_le_one_left g.source p.smallX

/-- Case (e). The missing net compression forces a rarefaction, and
(XP) makes it dense at the sampled threshold B/C₅. -/
theorem case_e (g : Geometry p v) (hh : Real.sqrt p.ζ ≤ h) (hm : h ≤ v.minus)
    (hc : ¬ h / 4 ≤ v.T) (hd : ¬ h / 4 ≤ p.A * v.S) :
    h / 3 ≤ v.plus ∧ p.density * v.len ≤ v.plus := by
  have hv : h / 3 ≤ v.plus := by
    linarith only [g.net, hm, hc, hd, p.netErr, hh, p.hε]
  have hs : v.S ≤ h := by
    linarith only [hd, le_mul_of_one_le_left g.source p.hA, g.source]
  have hw : v.D ≤ 5 * p.C * p.τ * h := by
    linarith only [width_of_small_terminal g hh hc,
      mul_le_mul_of_nonneg_left hs (mul_nonneg p.Cpos.le p.hτ.le)]
  have hl : v.len ≤ (5 * p.C ^ 2 + 1) * p.τ * h := by
    linarith only [g.length, mul_le_mul_of_nonneg_left hw p.Cpos.le,
      p.widthErr.trans (mul_le_mul_of_nonneg_left hh p.hτ.le)]
  refine ⟨hv, le_trans ?_ hv⟩
  unfold Scale.density
  have ht := p.hτ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hl]

end Strip

variable {I : Finset ι} {J : Finset κ} {X : ι → Strip} {U : κ → Initial ι}
    {Sigma L P₀ PY PX PR N H : ℝ}

/-- Step 2 summed over all strips. L bounds the product of the number
of strips with ζ. PX is the long-strip budget, PR the sampled rarefaction
budget. The hᵢ may vanish. -/
theorem sum_cde {h : ι → ℝ}
    (geom : ∀ i ∈ I, Strip.Geometry p (X i))
    (hh : ∀ i ∈ I, 0 ≤ h i) (hm : ∀ i ∈ I, h i ≤ (X i).minus)
    (mass : ∑ i ∈ I, h i ≤ H)
    (shocks : ∑ i ∈ I, (X i).σ ^ 3 ≤ Sigma) (count : (I.card : ℝ) * p.ζ ≤ L)
    (src : Budget I (fun i => (X i).D) (fun i => (X i).S) p.ρ PX)
    (rare : Budget I (fun i => (X i).len) (fun i => (X i).plus) p.density PR) :
    ∑ i ∈ I, h i ^ 3 ≤ p.ζ * H +
      (256 * (Sigma + L * p.ζ ^ 2) + ((4 * p.A) ^ 3 * PX + 27 * PR)) := by
  let big := I.filter fun i => Real.sqrt p.ζ ≤ h i
  let c := fun i => h i / 4 ≤ (X i).T
  let dcase := fun i => h i / 4 ≤ p.A * (X i).S
  let rest := big.filter fun i => ¬ c i
  have sub : big ⊆ I := filter_subset _ _
  have sub' : rest ⊆ I := Subset.trans (filter_subset _ _) sub
  refine (discard_small p.hζ hh mass).trans (add_le_add le_rfl ?_)
  rw [← sum_filter_add_sum_filter_not big c]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ i ∈ big with c i, 256 * ((X i).σ ^ 3 + p.ζ ^ 3) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hb, hc⟩ := mem_filter.mp hi
        exact Strip.case_c (geom i (sub hb)) (hh i (sub hb)) hc
      _ ≤ ∑ i ∈ I, 256 * ((X i).σ ^ 3 + p.ζ ^ 3) := by
        refine sum_le_sum_of_subset_of_nonneg (Subset.trans (filter_subset _ _) sub) ?_
        intro i hi _
        have hσ := (geom i hi).shock
        have := p.hζ
        positivity
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add shocks ?_) (by norm_num)
        linarith only [mul_le_mul_of_nonneg_right count (sq_nonneg p.ζ)]
  · rw [← sum_filter_add_sum_filter_not rest dcase]
    refine add_le_add ?_ ?_
    · have hd (i) (hi : i ∈ rest.filter dcase) :
          h i ≤ 4 * p.A * (X i).S ∧ p.ρ * (X i).D ≤ (X i).S := by
        obtain ⟨hr, hdi⟩ := mem_filter.mp hi
        obtain ⟨hb, hc⟩ := mem_filter.mp hr
        exact Strip.case_d (geom i (sub hb)) (mem_filter.mp hb).2 hc hdi
      have ht : rest.filter dcase ⊆ I := Subset.trans (filter_subset _ _) sub'
      exact charge (fun i hi => hh i (ht hi)) (fun i hi => (hd i hi).1)
        (by linarith only [p.hA]) (src _ ht (fun i hi => (hd i hi).2))
    · let E := rest.filter fun i => ¬ dcase i
      have ht : E ⊆ I := Subset.trans (filter_subset _ _) sub'
      have he (i) (hi : i ∈ E) :
          h i / 3 ≤ (X i).plus ∧ p.density * (X i).len ≤ (X i).plus := by
        obtain ⟨hr, hdi⟩ := mem_filter.mp hi
        obtain ⟨hb, hc⟩ := mem_filter.mp hr
        exact Strip.case_e (geom i (sub hb)) (mem_filter.mp hb).2 (hm i (sub hb)) hc hdi
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num]
      exact charge (fun i hi => hh i (ht hi))
        (fun i hi => by linarith only [(he i hi).1]) (by norm_num)
        (rare _ ht (fun i hi => (he i hi).2))

/-- Intervals with less than one quarter rarefaction. -/
def compressing (J : Finset κ) (U : κ → Initial ι) : Finset κ :=
  J.filter fun j => ¬ (U j).q / 4 ≤ (U j).plus

/-- Only these intervals require a middle block and a choice of ends. -/
def retained (p : Scale) (J : Finset κ) (U : κ → Initial ι) : Finset κ :=
  (compressing J U).filter fun j => Real.sqrt p.ζ ≤ (U j).net

/-- Initial split of the total variation, followed by discarding small nⱼ. -/
theorem sum_initial (dense : ∀ j ∈ J, Initial.Dense p (U j))
    (mass : ∑ j ∈ J, (U j).q ≤ N)
    (rare : Budget J (fun j => (U j).len) (fun j => (U j).plus) (p.B / 8) P₀) :
    ∑ j ∈ J, (U j).q ^ 3 ≤
      64 * P₀ + 8 * (p.ζ * N + ∑ j ∈ retained p J U, (U j).net ^ 3) := by
  let r := fun j => (U j).q / 4 ≤ (U j).plus
  rw [← sum_filter_add_sum_filter_not J r]
  refine add_le_add ?_ ?_
  · rw [show (64 : ℝ) = 4 ^ 3 by norm_num]
    have sub : J.filter r ⊆ J := filter_subset _ _
    have hr (j) (hj : j ∈ J.filter r) : (U j).q / 4 ≤ (U j).plus :=
      (mem_filter.mp hj).2
    refine charge (fun j hj => (dense j (sub hj)).mass) ?_ (by norm_num) (rare _ sub ?_)
    · intro j hj
      linarith only [hr j hj]
    · intro j hj
      linarith only [(dense j (sub hj)).dense, hr j hj]
  · have sub : compressing J U ⊆ J := filter_subset _ _
    have hn (j) (hj : j ∈ compressing J U) : (U j).q ≤ 2 * (U j).net :=
      Initial.twice_net (mem_filter.mp hj).2
    have hn0 (j) (hj : j ∈ compressing J U) : 0 ≤ (U j).net := by
      linarith only [hn j hj, (dense j (sub hj)).mass]
    have hm : ∑ j ∈ compressing J U, (U j).net ≤ N := by
      calc
        _ ≤ ∑ j ∈ compressing J U, (U j).q := by
          refine sum_le_sum fun j hj => ?_
          unfold Initial.net
          linarith only [(dense j (sub hj)).rare]
        _ ≤ _ := (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => (dense j hj).mass)).trans mass
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
    exact charge (fun j hj => (dense j (sub hj)).mass) hn (by norm_num)
      (discard_small p.hζ hn0 hm)

/-- Case (a) of the retained family. -/
def assigned (p : Scale) (J : Finset κ) (U : κ → Initial ι) : Finset κ :=
  (retained p J U).filter fun j => p.K * (U j).S ≤ (U j).net

/-- The hᵢ of Step 2. -/
def collected [DecidableEq ι] (p : Scale) (J : Finset κ) (U : κ → Initial ι) : ι → ℝ :=
  grouped (assigned p J U) (fun j => (U j).pick) (fun j => (U j).part)

theorem part_bound (dense : ∀ j ∈ J, Initial.Dense p (U j))
    (geom : ∀ j ∈ retained p J U, Initial.Geometry p I (U j))
    (j) (hj : j ∈ assigned p J U) : 0 ≤ (U j).net ∧ (U j).net / 3 ≤ (U j).part := by
  obtain ⟨hr, ha⟩ := mem_filter.mp hj
  have g := geom j hr
  obtain ⟨hc, hn⟩ := mem_filter.mp hr
  obtain ⟨hj', hq⟩ := mem_filter.mp hc
  exact ⟨(Real.sqrt_nonneg _).trans hn, Initial.case_a (dense j hj') g hq hn ha⟩

theorem collected_nonneg [DecidableEq ι] (dense : ∀ j ∈ J, Initial.Dense p (U j))
    (geom : ∀ j ∈ retained p J U, Initial.Geometry p I (U j)) (i : ι) :
    0 ≤ collected p J U i := by
  refine sum_nonneg fun j hj => ?_
  obtain ⟨hn, hv⟩ := part_bound dense geom j (mem_filter.mp hj).1
  exact (div_nonneg hn (by norm_num)).trans hv

/-- Step 1 and the grouping in Step 2. PY bounds cubes of sources
on eligible middle blocks, independently of the chosen ends. -/
theorem sum_ab [DecidableEq ι] (dense : ∀ j ∈ J, Initial.Dense p (U j))
    (geom : ∀ j ∈ retained p J U, Initial.Geometry p I (U j))
    (src : Budget (retained p J U) (fun j => (U j).D) (fun j => (U j).S) p.ρ PY) :
    ∑ j ∈ retained p J U, (U j).net ^ 3 ≤
      27 * (∑ i ∈ I, collected p J U i ^ 3) + p.K ^ 3 * PY := by
  let a := fun j => p.K * (U j).S ≤ (U j).net
  rw [← sum_filter_add_sum_filter_not (retained p J U) a]
  refine add_le_add ?_ ?_
  · exact group_cubes (J := assigned p J U) (pick := fun j => (U j).pick)
      (v := fun j => (U j).part) (n := fun j => (U j).net)
      (fun j hj => Initial.pick_mem (geom j (mem_filter.mp hj).1))
      (fun j hj => (part_bound dense geom j hj).1) (fun j hj => (part_bound dense geom j hj).2)
  · let F := (retained p J U).filter fun j => ¬ a j
    have sub : F ⊆ retained p J U := filter_subset _ _
    have large (j) (hj : j ∈ F) : Real.sqrt p.ζ ≤ (U j).net := (mem_filter.mp (sub hj)).2
    have hb (j) (hj : j ∈ F) := Initial.case_b (geom j (sub hj)) (large j hj)
      (mem_filter.mp hj).2
    exact charge (fun j hj => (Real.sqrt_nonneg _).trans (large j hj)) (fun j hj => (hb j hj).1)
      p.Kpos.le (src _ sub (fun j hj => (hb j hj).2))

open MeasureTheory in
/-- A sufficient geometric condition for hᵢ ≤ V⁻(Xᵢ). Each chosen piece
lies in its assigned strip on the circle. Only the pieces themselves need
be disjoint, and there is no restriction on how often an index occurs. -/
theorem collected_le_measure [DecidableEq ι] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {piece : κ → Set α} {cell : ι → Set α}
    (disj : (assigned p J U : Set κ).PairwiseDisjoint piece)
    (meas : ∀ j ∈ assigned p J U, MeasurableSet (piece j))
    (inside : ∀ j ∈ assigned p J U, piece j ⊆ cell (U j).pick)
    (weight : ∀ j ∈ assigned p J U, (U j).part ≤ μ.real (piece j)) (i : ι) :
    collected p J U i ≤ μ.real (cell i) := by
  let F := (assigned p J U).filter fun j => (U j).pick = i
  have sub : F ⊆ assigned p J U := filter_subset _ _
  calc
    _ ≤ ∑ j ∈ F, μ.real (piece j) := sum_le_sum fun j hj => weight j (sub hj)
    _ = μ.real (⋃ j ∈ F, piece j) :=
      (measureReal_biUnion_finset (disj.subset sub) (fun j hj => meas j (sub hj))).symm
    _ ≤ _ := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      refine Set.iUnion_subset fun j => Set.iUnion_subset fun hj => ?_
      simpa only [(mem_filter.mp hj).2] using inside j (sub hj)

/-- Finite version of (tprime) for one family of intervals and one run.
P₀ and PR are rarefaction budgets in the original data at B/8 and
B/(2C₅). PY and PX are the two long-strip source budgets, including
their errors. N, H and M bound total variation on the initial intervals,
sampled compressions, and sampled rarefactions, respectively.
The remaining terms track the two small-mass cutoffs, the final mesh,
and the restart error e. -/
theorem finite [DecidableEq ι] {y : ι → ℝ}
    (dense : ∀ j ∈ J, Initial.Dense p (U j))
    (mid : ∀ j ∈ retained p J U, Initial.Geometry p I (U j))
    (geom : ∀ i ∈ I, Strip.Geometry p (X i))
    (cover : ∀ i ∈ I, collected p J U i ≤ (X i).minus)
    (total : ∑ j ∈ J, (U j).q ≤ N)
    (minus : ∑ i ∈ I, (X i).minus ≤ H)
    (plus : ∑ i ∈ I, (X i).plus ≤ M)
    (shocks : ∑ i ∈ I, (X i).σ ^ 3 ≤ Sigma) (count : (I.card : ℝ) * p.ζ ≤ L)
    (srcY : Budget (retained p J U) (fun j => (U j).D) (fun j => (U j).S) p.ρ PY)
    (srcX : Budget I (fun i => (X i).D) (fun i => (X i).S) p.ρ PX)
    (rare₀ : Budget J (fun j => (U j).len) (fun j => (U j).plus) (p.B / 8) P₀)
    (rare : Budget I (fun i => (X i).len) y (p.density / 2) PR)
    (he : 0 ≤ e) (hy : ∀ i ∈ I, 0 ≤ y i) (restart : ∀ i ∈ I, (X i).plus ≤ y i + e) :
    ∑ j ∈ J, (U j).q ^ 3 ≤
      55296 * Sigma + 64 * P₀ + 8 * p.K ^ 3 * PY + 13824 * p.A ^ 3 * PX + 5832 * PR +
      (8 * N + 216 * H) * p.ζ + 55296 * L * p.ζ ^ 2 + 17496 * e * M ^ 2 := by
  have sampled := rare.restart he (fun i hi => (geom i hi).rare) hy plus restart
  have mass := (sum_le_sum cover).trans minus
  have h₂ := sum_cde geom (fun i _ => collected_nonneg dense mid i) cover mass
    shocks count srcX sampled
  have h₁ := sum_ab dense mid srcY
  linarith only [sum_initial dense total rare₀, h₁, h₂]

/-- Data at precision δ for one fixed test family. Endpoint motion can
lose δ in each original mass q. First choose the partition with ζ = δ,
then take a run fine enough for the local inequalities in Scale, for a
restart error at most δ and for an extra δ in each source budget.
V bounds the three total masses. R is a common bound, typically C_B κ̂³ G. -/
structure Run (ι : Type*) [DecidableEq ι] (J : Finset κ) (q : κ → ℝ)
    (B K A Sigma R V L δ : ℝ) where
  p : Scale
  I : Finset ι
  U : κ → Initial ι
  X : ι → Strip
  y : ι → ℝ
  threshold : p.B = B
  factorY : p.K = K
  factorX : p.A = A
  precision : p.ζ = δ
  move : ∀ j ∈ J, q j ≤ (U j).q + δ
  dense : ∀ j ∈ J, Initial.Dense p (U j)
  mid : ∀ j ∈ retained p J U, Initial.Geometry p I (U j)
  geom : ∀ i ∈ I, Strip.Geometry p (X i)
  cover : ∀ i ∈ I, collected p J U i ≤ (X i).minus
  total : ∑ j ∈ J, (U j).q ≤ V
  minus : ∑ i ∈ I, (X i).minus ≤ V
  plus : ∑ i ∈ I, (X i).plus ≤ V
  shocks : ∑ i ∈ I, (X i).σ ^ 3 ≤ Sigma
  count : (I.card : ℝ) * p.ζ ≤ L
  srcY : Budget (retained p J U) (fun j => (U j).D) (fun j => (U j).S) p.ρ (R + δ)
  srcX : Budget I (fun i => (X i).D) (fun i => (X i).S) p.ρ (R + δ)
  rare₀ : Budget J (fun j => (U j).len) (fun j => (U j).plus) (p.B / 8) R
  rare : Budget I (fun i => (X i).len) y (p.density / 2) R
  nonneg : ∀ i ∈ I, 0 ≤ y i
  restart : ∀ i ∈ I, (X i).plus ≤ y i + δ

variable {q : κ → ℝ} {B K A R V δ : ℝ}

/-- The endpoint perturbation adds at most 3δ times the squared original
mass, without a factor for the number of test intervals. -/
theorem Run.bound [DecidableEq ι] (r : Run ι J q B K A Sigma R V L δ)
    (hq : ∀ j ∈ J, 0 ≤ q j) :
    ∑ j ∈ J, q j ^ 3 ≤ 55296 * Sigma + 5896 * R +
      (8 * K ^ 3 + 13824 * A ^ 3) * (R + δ) +
      (224 * V + 17496 * V ^ 2 + 3 * (∑ j ∈ J, q j) ^ 2) * δ + 55296 * L * δ ^ 2 := by
  have hδ : 0 ≤ δ := r.precision ▸ r.p.hζ
  have hm := restart_sum_cubes_le (B := 0) (d := fun _ => 0) hδ hq
    (fun j hj => (r.dense j hj).mass) le_rfl r.move (by simpa using hq)
  have hq' : ∑ j ∈ J, q j ^ 3 ≤
      (∑ j ∈ J, (r.U j).q ^ 3) + 3 * δ * (∑ j ∈ J, q j) ^ 2 := by
    refine hm.trans (add_le_add ?_ le_rfl)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j hj _ => pow_nonneg (r.dense j hj).mass 3)
  have h := finite r.dense r.mid r.geom r.cover r.total r.minus r.plus
    r.shocks r.count r.srcY r.srcX r.rare₀ r.rare hδ r.nonneg r.restart
  rw [r.factorY, r.factorX, r.precision] at h
  linarith only [h, hq']

open Filter
open scoped Topology

/-- (tprime) for one family of waves. The approximation hypothesis is
per finite family, so the partition, lifts and run can all vary. -/
theorem tprime [DecidableEq ι] {sets : κ → Set α} {len : κ → ℝ}
    (hq : ∀ j, 0 ≤ q j)
    (runs : ∀ J : Finset κ, (J : Set κ).PairwiseDisjoint sets →
      (∀ j ∈ J, B * len j ≤ q j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), Nonempty (Run ι J q B K A Sigma R V L δ)) :
    cubeConcentration sets len q B ≤
      55296 * Sigma + (5896 + 8 * K ^ 3 + 13824 * A ^ 3) * R := by
  refine csSup_le ⟨0, ∅, by simp⟩ ?_
  rintro _ ⟨J, hdisj, hd, rfl⟩
  let f (z : ℝ) := 55296 * Sigma + 5896 * R +
    (8 * K ^ 3 + 13824 * A ^ 3) * (R + z) +
    (224 * V + 17496 * V ^ 2 + 3 * (∑ j ∈ J, q j) ^ 2) * z + 55296 * L * z ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  have hlim : f 0 = 55296 * Sigma + (5896 + 8 * K ^ 3 + 13824 * A ^ 3) * R := by
    unfold f
    ring
  rw [← hlim]
  apply ge_of_tendsto ht
  filter_upwards [runs J hdisj hd] with z hz
  obtain ⟨r⟩ := hz
  exact r.bound fun j _ => hq j

end Compression
end PeriodicEuler
end
end
