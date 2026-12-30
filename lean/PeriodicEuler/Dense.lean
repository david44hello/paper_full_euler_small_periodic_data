-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cubic
public import PeriodicEuler.Restart

@[expose] public section
noncomputable section
open Finset
open scoped Classical Topology
namespace PeriodicEuler
namespace Dense

set_option autoImplicit false

/-! Lemma 4.4. A strip label includes its family. The disjointness predicate
on finite sets of labels includes the one-family restriction and translates.
All source and jump assignments below are allowed to be many-to-one. -/

variable {ι α β γ : Type*}

/-- Subdividing one jump (or one incoming front) cannot increase its cube. -/
theorem share_cubes_le {J : Finset ι} {v : ι → ℝ} {m : ℝ}
    (hv : ∀ j ∈ J, 0 ≤ v j) (h : ∑ j ∈ J, v j ≤ m) :
    ∑ j ∈ J, v j ^ 3 ≤ m ^ 3 := by
  calc
    _ ≤ ∑ j ∈ J, m ^ 2 * v j := by
      refine sum_le_sum fun j hj => ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hv j hj) ((single_le_sum hv hj).trans h) 2) (hv j hj)
    _ ≤ m ^ 3 := by
      rw [← mul_sum, pow_succ m 2]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg m)

/-- Zero parts need no assignment to a jump or to an incoming front. -/
private theorem sum_by_owner {J : Finset ι} {A : Finset α} {p : ι → α} {v : ι → ℝ}
    (hv : ∀ j ∈ J, 0 ≤ v j) (hp : ∀ j ∈ J, 0 < v j → p j ∈ A) :
    (∑ j ∈ J, v j ^ 3) = ∑ a ∈ A, ∑ j ∈ J with p j = a, v j ^ 3 := by
  rw [sum_fiberwise_eq_sum_filter (g := p) (f := fun i => v i ^ 3)]
  symm
  refine sum_subset (filter_subset _ _) fun j hj hj' => ?_
  have hz : v j = 0 := le_antisymm
    (le_of_not_gt fun hpos => hj' (mem_filter.mpr ⟨hj, hp j hj hpos⟩)) (hv j hj)
  simp [hz]

/-- Left and right endpoint parts use a common allowance at each jump,
even when the same jump occurs on both sides of different strips. -/
theorem endpoint_cubes_le {J : Finset ι} {A : Finset α} {p q : ι → α}
    {l r : ι → ℝ} {x : α → ℝ}
    (hp : ∀ j ∈ J, 0 < l j → p j ∈ A) (hq : ∀ j ∈ J, 0 < r j → q j ∈ A)
    (hl : ∀ j ∈ J, 0 ≤ l j) (hr : ∀ j ∈ J, 0 ≤ r j)
    (cap : ∀ a ∈ A, (∑ j ∈ J with p j = a, l j) + (∑ j ∈ J with q j = a, r j) ≤ x a) :
    ∑ j ∈ J, (l j ^ 3 + r j ^ 3) ≤ ∑ a ∈ A, x a ^ 3 := by
  rw [sum_add_distrib, sum_by_owner hl hp, sum_by_owner hr hq, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have h₁ : ∀ j ∈ J.filter (fun j => p j = a), 0 ≤ l j :=
    fun j hj => hl j (mem_filter.mp hj).1
  have h₂ : ∀ j ∈ J.filter (fun j => q j = a), 0 ≤ r j :=
    fun j hj => hr j (mem_filter.mp hj).1
  refine (add_le_add (share_cubes_le h₁ le_rfl) (share_cubes_le h₂ le_rfl)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg (sum_nonneg h₁) (sum_nonneg h₂)) (cap a ha) 3)
  linarith only [mul_nonneg (sq_nonneg (∑ j ∈ J with p j = a, l j)) (sum_nonneg h₂),
    mul_nonneg (sum_nonneg h₁) (sq_nonneg (∑ j ∈ J with q j = a, r j))]

/-- The three smallness conditions are independent of B. Here L is the
short-width constant and C dominates both constants in the source split. -/
structure Scale where
  B : ℝ
  L : ℝ
  c₀ : ℝ
  Cstar : ℝ
  C₁ : ℝ
  C : ℝ
  κ : ℝ
  ε : ℝ
  hB : 0 < B
  hL : 0 ≤ L
  hc : 0 ≤ c₀
  hstar : 0 < Cstar
  hC : 0 ≤ C
  hk : 0 ≤ κ
  he : 0 < ε
  he' : ε ≤ 1
  narrow : 12 * L * (1 / Cstar + 2 * c₀) ≤ 1
  trigger : C₁ * Cstar * κ ≤ 6
  absorb : 32 * C ^ 6 * κ ^ 3 ≤ 1

/-- The end size d, maximum width D, initial strength V and sources S.
The mass cap is the linear disjoint-strip estimate before Lemma 4.3. -/
structure Run (ι : Type*) extends Scale where
  d : ι → ℝ
  D : ι → ℝ
  V : ι → ℝ
  S : ι → ℝ
  disjoint : Finset ι → Prop
  empty : disjoint ∅
  mass : ∃ A : ℝ, ∀ J, disjoint J → ∑ j ∈ J, (V j + S j) ≤ A
  width_nonneg : ∀ j, 0 ≤ D j
  short : ∀ j, D j ≤ L * (d j + c₀ / B * (V j + S j + ε))

namespace Run

variable (u : Run ι)

def M (j : ι) : ℝ := u.V j + u.S j

def Eligible (J : Finset ι) : Prop :=
  u.disjoint J ∧ ∀ j ∈ J, u.Cstar * u.B * u.d j ≤ u.M j ∧ Real.sqrt u.ε ≤ u.M j

def totals : Set ℝ := {z | ∃ J, u.Eligible J ∧ ∑ j ∈ J, u.M j ^ 3 = z}

def W : ℝ := sSup u.totals

theorem zero_mem : 0 ∈ u.totals := ⟨∅, ⟨u.empty, by simp⟩, sum_empty⟩

variable {u} {J : Finset ι}

theorem Eligible.pos (h : u.Eligible J) {j : ι} (hj : j ∈ J) : 0 < u.M j :=
  (Real.sqrt_pos_of_pos u.he).trans_le (h.2 j hj).2

theorem bounded (u : Run ι) : BddAbove u.totals := by
  obtain ⟨A, hA⟩ := u.mass
  refine ⟨A ^ 3, ?_⟩
  rintro _ ⟨J, hJ, rfl⟩
  exact share_cubes_le (fun j hj => (hJ.pos hj).le) (hA J hJ.1)

theorem nonneg (u : Run ι) : 0 ≤ u.W := le_csSup u.bounded u.zero_mem

theorem Eligible.cubes (h : u.Eligible J) : ∑ j ∈ J, u.M j ^ 3 ≤ u.W :=
  le_csSup u.bounded ⟨J, h, rfl⟩

/-- The short-width estimate and both tests defining W give the width bound in Lemma 4.4. -/
theorem Eligible.width (h : u.Eligible J) {j : ι} (hj : j ∈ J) :
    12 * u.B * u.D j ≤ u.M j := by
  obtain ⟨hd, he⟩ := h.2 j hj
  have he' : u.ε ≤ u.M j := by
    refine le_trans ?_ he
    nlinarith only [u.he, Real.sqrt_nonneg u.ε, Real.sq_sqrt u.he.le,
      mul_le_mul_of_nonneg_left u.he' u.he.le]
  have hB := u.hB
  have hs := u.hstar
  have hd' : u.B * u.d j ≤ u.M j / u.Cstar :=
    (le_div_iff₀ hs).mpr (by linarith only [hd])
  calc
    _ ≤ 12 * u.B * (u.L * (u.d j + u.c₀ / u.B * (u.M j + u.ε))) :=
      mul_le_mul_of_nonneg_left (u.short j) (by positivity)
    _ = 12 * u.L * (u.B * u.d j + u.c₀ * (u.M j + u.ε)) := by field_simp
    _ ≤ 12 * u.L * (u.M j / u.Cstar + u.c₀ * (u.M j + u.M j)) :=
      mul_le_mul_of_nonneg_left (add_le_add hd'
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl he') u.hc)) (mul_nonneg (by norm_num) u.hL)
    _ = 12 * u.L * (1 / u.Cstar + 2 * u.c₀) * u.M j := by ring
    _ ≤ u.M j := by simpa using mul_le_mul_of_nonneg_right u.narrow (h.pos hj).le

/-- Each positive contribution for one source index is assigned to a strip
in one of two eligible families. A single family suffices for interior
passages and for the larger front at a two-wave interaction. -/
def Covered (u : Run ι) (J : Finset ι) (y : ι → ℝ) : Prop :=
  ∃ (T U : Finset ι) (p : ι → ι), u.Eligible T ∧ u.Eligible U ∧
    (∀ j ∈ J, 0 < y j → p j ∈ T ∪ U) ∧
    ∀ i ∈ T ∪ U, ∑ j ∈ J with p j = i, y j ≤ u.M i

theorem Covered.cubes {y : ι → ℝ} (h : u.Covered J y) (hy : ∀ j ∈ J, 0 ≤ y j) :
    ∑ j ∈ J, y j ^ 3 ≤ 2 * u.W := by
  obtain ⟨T, U, p, hT, hU, hmap, hsum⟩ := h
  calc
    _ ≤ ∑ i ∈ T ∪ U, u.M i ^ 3 := by
      rw [sum_by_owner hy hmap]
      exact sum_le_sum fun i hi =>
        share_cubes_le (fun j hj => hy j (mem_filter.mp hj).1) (hsum i hi)
    _ ≤ 2 * u.W := by
      have hn : 0 ≤ ∑ i ∈ T ∩ U, u.M i ^ 3 :=
        sum_nonneg fun i hi => pow_nonneg (hT.pos (mem_inter.mp hi).1).le _
      have hsplit : (∑ i ∈ T ∪ U, u.M i ^ 3) + (∑ i ∈ T ∩ U, u.M i ^ 3) =
          (∑ i ∈ T, u.M i ^ 3) + ∑ i ∈ U, u.M i ^ 3 := sum_union_inter
      linarith only [hn, hsplit, hT.cubes, hU.cubes]

/-- Inputs from Lemma 4.3 after dropping small terms. Only subfamilies
passing both source tests need a decomposition. The weights are common
to all strips in the subfamily. -/
def SourceData (u : Run ι) (γ : Type*) : Prop :=
  ∀ J, u.Eligible J → ∀ T ⊆ J,
    (∀ j ∈ T, u.C₁ * u.κ * (u.Cstar * u.B) * u.D j ≤ u.S j ∧
      Real.sqrt u.ε / 2 ≤ u.S j) →
    ∃ (G : Finset γ) (w : γ → ℝ) (y : γ → ι → ℝ),
      (∀ g ∈ G, 0 ≤ w g) ∧ (∑ g ∈ G, w g ≤ u.C * u.κ) ∧
      (∀ g ∈ G, ∀ j ∈ T, 0 ≤ y g j) ∧
      (∀ j ∈ T, u.S j ≤ u.C * ∑ g ∈ G, w g * y g j) ∧
      ∀ g ∈ G, u.Covered T (y g)

def initial (u : Run ι) (J : Finset ι) := J.filter (fun j => u.M j ≤ 2 * u.V j)

def sources (u : Run ι) (J : Finset ι) := J.filter (fun j => ¬ u.M j ≤ 2 * u.V j)

theorem Eligible.source_tests (h : u.Eligible J) {j : ι} (hj : j ∈ u.sources J) :
    u.M j ≤ 2 * u.S j ∧ u.C₁ * u.κ * (u.Cstar * u.B) * u.D j ≤ u.S j ∧
      Real.sqrt u.ε / 2 ≤ u.S j := by
  obtain ⟨hj', hv⟩ := mem_filter.mp hj
  have hs : u.M j ≤ 2 * u.S j := by unfold M at *; linarith only [hv]
  refine ⟨hs, ?_, by linarith only [hs, (h.2 j hj').2]⟩
  have ht := mul_le_mul_of_nonneg_right u.trigger (mul_nonneg u.hB.le (u.width_nonneg j))
  linarith only [ht, h.width hj', hs]

/-- The small-initial subfamily costs eight times its source cubes. -/
theorem Eligible.source_bound (h : u.Eligible J) (g : u.SourceData γ) :
    ∑ j ∈ u.sources J, u.M j ^ 3 ≤ 16 * u.C ^ 6 * u.κ ^ 3 * u.W := by
  obtain ⟨G, w, y, hw, mass, hy, hb, cover⟩ := g J h (u.sources J)
    (filter_subset _ _) (fun _ hj => (h.source_tests hj).2)
  have hS : ∀ j ∈ u.sources J, 0 ≤ u.S j := fun j hj =>
    (div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans (h.source_tests hj).2.2
  have hc := source_cubes G (u.sources J) w y u.S u.hC u.hk u.nonneg hw hy hS hb mass
    (fun i hi => (cover i hi).cubes (hy i hi))
  calc
    _ ≤ ∑ j ∈ u.sources J, (2 * u.S j) ^ 3 :=
      sum_le_sum fun j hj =>
        pow_le_pow_left₀ (h.pos (mem_filter.mp hj).1).le (h.source_tests hj).1 3
    _ = 8 * ∑ j ∈ u.sources J, u.S j ^ 3 := by
      simp only [mul_pow, ← mul_sum]
      norm_num
    _ ≤ _ := by linarith only [hc]

end Run

/-- Interval labels, their underlying sets and lengths, and the two
wave masses. The two values of f distinguish w and z. -/
structure Sample (α β : Type*) where
  I : α → Set β
  len : α → ℝ
  x : Bool → α → ℝ
  nonneg : ∀ f i, 0 ≤ x f i
  support : ∀ f i, 0 < x f i → (I i).Nonempty
  mass : ∀ f, ∃ A : ℝ, ∀ t : Finset α, (t : Set α).PairwiseDisjoint I → ∑ i ∈ t, x f i ≤ A

namespace Sample

variable (s : Sample α β)

def CC (b : ℝ) : ℝ :=
  cubeConcentration s.I s.len (s.x true) b + cubeConcentration s.I s.len (s.x false) b

theorem component (f : Bool) {b : ℝ} {A : Finset α}
    (ha : (A : Set α).PairwiseDisjoint s.I) (hd : ∀ i ∈ A, b * s.len i ≤ s.x f i) :
    ∑ i ∈ A, s.x f i ^ 3 ≤ cubeConcentration s.I s.len (s.x f) b := by
  obtain ⟨_, hmass⟩ := s.mass f
  exact sum_cubes_le_cubeConcentration (s.nonneg f) hmass ha hd

theorem component_le (f : Bool) (b : ℝ) :
    cubeConcentration s.I s.len (s.x f) b ≤ s.CC b := by
  have h0 (g : Bool) : 0 ≤ cubeConcentration s.I s.len (s.x g) b := by
    simpa using s.component g (b := b) (A := ∅) (by simp) (by simp)
  cases f
  · exact le_add_of_nonneg_left (h0 true)
  · exact le_add_of_nonneg_right (h0 false)

/-- Passing from strip labels to interval labels loses no positive mass. -/
theorem component_image (f : Bool) {b : ℝ} {J : Finset ι} {p : ι → α}
    (sep : (J : Set ι).PairwiseDisjoint (fun j => s.I (p j)))
    (pos : ∀ j ∈ J, 0 < s.x f (p j)) (dense : ∀ j ∈ J, b * s.len (p j) ≤ s.x f (p j)) :
    ∑ j ∈ J, s.x f (p j) ^ 3 ≤ cubeConcentration s.I s.len (s.x f) b := by
  have inj : Set.InjOn p (J : Set ι) := by
    intro i hi j hj he
    by_contra hne
    obtain ⟨z, hz⟩ := s.support _ _ (pos i hi)
    exact Set.disjoint_left.mp (sep hi hj hne) hz (show z ∈ s.I (p j) by rw [← he]; exact hz)
  have disj : (↑(J.image p) : Set α).PairwiseDisjoint s.I := by
    rw [coe_image]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    exact sep hi hj fun he => hne (congrArg p he)
  refine le_trans ?_ (s.component f disj ?_)
  · rw [sum_image inj]
  intro a ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
  exact dense j hj

end Sample

/-- Geometry at time s, needed only on the large-initial subfamily.
The interval labels in A surround the distinct jumps. They may be
singletons of length zero or disjoint sufficiently short intervals. -/
structure Sections (u : Run ι) (s : Sample α β) (T : Finset ι) where
  f : Bool
  inside : ι → α
  p : ι → α
  q : ι → α
  l : ι → ℝ
  r : ι → ℝ
  A : Finset α
  separate : (T : Set ι).PairwiseDisjoint (fun j => s.I (inside j))
  width : ∀ j ∈ T, s.len (inside j) ≤ u.D j
  split : ∀ j ∈ T, u.V j ≤ s.x f (inside j) + l j + r j
  left : ∀ j ∈ T, 0 ≤ l j
  right : ∀ j ∈ T, 0 ≤ r j
  lp : ∀ j ∈ T, 0 < l j → p j ∈ A
  rq : ∀ j ∈ T, 0 < r j → q j ∈ A
  jumps : (A : Set α).PairwiseDisjoint s.I
  short : ∀ a ∈ A, 2 * u.B * s.len a ≤ s.x f a
  shares : ∀ a ∈ A, (∑ j ∈ T with p j = a, l j) + (∑ j ∈ T with q j = a, r j) ≤ s.x f a

namespace Sections

variable {u : Run ι} {s : Sample α β} {J : Finset ι}
  (g : Sections u s (u.initial J))

/-- A sufficiently large open part meets the doubled density test.
Empty cross-sections cannot occur in this selection. -/
theorem interior_cubes (h : u.Eligible J) :
    ∑ j ∈ u.initial J with u.M j ≤ 6 * s.x g.f (g.inside j),
      s.x g.f (g.inside j) ^ 3 ≤ s.CC (2 * u.B) := by
  let R := (u.initial J).filter (fun j => u.M j ≤ 6 * s.x g.f (g.inside j))
  have sub : R ⊆ u.initial J := filter_subset _ _
  refine (s.component_image g.f (g.separate.subset (show (R : Set ι) ⊆ u.initial J from sub))
    ?_ ?_).trans (s.component_le _ _)
  · intro i hi
    linarith only [h.pos (mem_filter.mp (sub hi)).1, (mem_filter.mp hi).2]
  intro j hj
  have hw := mul_le_mul_of_nonneg_left (g.width j (sub hj)) u.hB.le
  linarith only [hw, h.width (mem_filter.mp (sub hj)).1, (mem_filter.mp hj).2]

/-- At least one of the open part and the two endpoint parts is ≥ M/6. -/
theorem one_large {j : ι} (hj : j ∈ u.initial J) :
    u.M j ≤ 6 * s.x g.f (g.inside j) ∨ u.M j ≤ 6 * g.l j ∨ u.M j ≤ 6 * g.r j := by
  by_contra! h
  linarith only [(mem_filter.mp hj).2, g.split j hj, h.1, h.2.1, h.2.2]

include g in
theorem initial_bound (h : u.Eligible J) :
    ∑ j ∈ u.initial J, u.M j ^ 3 ≤ 432 * s.CC (2 * u.B) := by
  have he := (endpoint_cubes_le g.lp g.rq g.left g.right g.shares).trans
    ((s.component g.f g.jumps g.short).trans (s.component_le _ _))
  calc
    _ ≤ ∑ j ∈ u.initial J, 216 *
        ((if u.M j ≤ 6 * s.x g.f (g.inside j) then s.x g.f (g.inside j) ^ 3 else 0) +
          (g.l j ^ 3 + g.r j ^ 3)) := by
      refine sum_le_sum fun j hj => ?_
      have scale {v : ℝ} (hv : u.M j ≤ 6 * v) : u.M j ^ 3 ≤ 216 * v ^ 3 := by
        simpa only [mul_pow, show (6 : ℝ) ^ 3 = 216 by norm_num] using
          pow_le_pow_left₀ (h.pos (mem_filter.mp hj).1).le hv 3
      have hl := pow_nonneg (g.left j hj) 3
      have hr := pow_nonneg (g.right j hj) 3
      split
      · next hi => linarith only [scale hi, hl, hr]
      · next hi =>
        rcases (g.one_large hj).resolve_left hi with hp | hq
        · linarith only [scale hp, hr]
        · linarith only [scale hq, hl]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]
      linarith only [he, g.interior_cubes h]

end Sections

namespace Run

variable {u : Run ι} {s : Sample α β} {J : Finset ι}

theorem partition (u : Run ι) (J : Finset ι) :
    (∑ j ∈ u.initial J, u.M j ^ 3) + (∑ j ∈ u.sources J, u.M j ^ 3) =
      ∑ j ∈ J, u.M j ^ 3 :=
  sum_filter_add_sum_filter_not J (fun j => u.M j ≤ 2 * u.V j) _

/-- A uniform estimate before taking the supremum, with the coefficient
of W displayed. -/
theorem Eligible.family_bound (h : u.Eligible J) (g : Sections u s (u.initial J))
    (src : u.SourceData γ) :
    ∑ j ∈ J, u.M j ^ 3 ≤ 432 * s.CC (2 * u.B) + 16 * u.C ^ 6 * u.κ ^ 3 * u.W := by
  rw [← u.partition J]
  exact add_le_add (g.initial_bound h) (h.source_bound src)

/-- Lemma 4.4, finite estimate. No maximizer is needed. A common
upper bound passes to the real supremum and the last term is absorbed. -/
theorem dense_strips (src : u.SourceData γ)
    (geom : ∀ J, u.Eligible J → Nonempty (Sections u s (u.initial J))) :
    u.W ≤ 864 * s.CC (2 * u.B) := by
  have hsup : u.W ≤ 432 * s.CC (2 * u.B) + 16 * u.C ^ 6 * u.κ ^ 3 * u.W := by
    refine csSup_le ⟨0, u.zero_mem⟩ ?_
    rintro _ ⟨J, hJ, rfl⟩
    obtain ⟨g⟩ := geom J hJ
    exact hJ.family_bound g src
  linarith only [hsup, mul_le_mul_of_nonneg_right u.absorb u.nonneg]

end Run

namespace Sample

/-- The restart comparison is needed only for large sampled intervals in
each finite disjoint family. Their endpoints may move before applying
Lemma 2.6(i). The added length times B and the mass error are at most e. -/
def Restart (s t : Sample α β) (B e A : ℝ) : Prop :=
  0 ≤ e ∧ ∀ (f : Bool) (J : Finset α), (J : Set α).PairwiseDisjoint s.I →
    (∀ i ∈ J, 2 * B * s.len i ≤ s.x f i) →
    (∑ i ∈ J, s.x f i ≤ A) ∧
    let R := J.filter (fun i => 4 * e < s.x f i)
    ∃ p : α → α, (R : Set α).PairwiseDisjoint (fun i => t.I (p i)) ∧
      ∀ i ∈ R, s.x f i ≤ t.x f (p i) + e ∧ B * t.len (p i) ≤ B * s.len i + e

variable {s t : Sample α β} {B e A : ℝ}

theorem Restart.component (h : s.Restart t B e A) (f : Bool) :
    cubeConcentration s.I s.len (s.x f) (2 * B) ≤
      cubeConcentration t.I t.len (t.x f) B + 12 * e * A ^ 2 := by
  refine csSup_le ⟨0, ∅, by simp⟩ ?_
  rintro _ ⟨J, hd, ht, rfl⟩
  obtain ⟨hm, p, hsep, hmove⟩ := h.2 f J hd ht
  let R := J.filter (fun i => 4 * e < s.x f i)
  have hc : ∑ i ∈ R, t.x f (p i) ^ 3 ≤ cubeConcentration t.I t.len (t.x f) B := by
    refine t.component_image f hsep ?_ ?_
    · intro i hi
      linarith only [h.1, (mem_filter.mp hi).2, (hmove i hi).1]
    intro i hi
    obtain ⟨h₁, h₂⟩ := hmove i hi
    linarith only [ht i (mem_filter.mp hi).1, (mem_filter.mp hi).2, h₁, h₂]
  let y (i : α) := if 4 * e < s.x f i then t.x f (p i) else 0
  have hy (i : α) (_ : i ∈ J) : 0 ≤ y i := by
    unfold y
    split
    · exact t.nonneg _ _
    · exact le_rfl
  have hxy (i : α) (hi : i ∈ J) : s.x f i ≤ y i + 4 * e := by
    unfold y
    split
    · next h' => linarith only [h.1, (hmove i (mem_filter.mpr ⟨hi, h'⟩)).1]
    · next h' => linarith only [h']
  have hr := restart_sum_cubes_le (d := s.len) (B := 2 * B)
    (show 0 ≤ 4 * e by linarith only [h.1]) (fun i _ => s.nonneg f i) hy hm hxy ht
  have hsub := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => 2 * B / 2 * s.len i ≤ y i) J)
    (fun i hi _ => pow_nonneg (hy i hi) 3)
  have heq : (∑ i ∈ J, y i ^ 3) = ∑ i ∈ R, t.x f (p i) ^ 3 := by
    simp [y, R, sum_filter, ite_pow]
  linarith only [hr, hsub, heq, hc]

theorem Restart.cc (h : s.Restart t B e A) :
    s.CC (2 * B) ≤ t.CC B + 24 * e * A ^ 2 := by
  unfold CC
  linarith only [h.component true, h.component false]

end Sample

open Filter

/-- Lemma 4.4, second assertion. Strip labels may change along the
approximations. A common mass cap and vanishing restart error suffice. -/
theorem limsup_dense_strips {τ : Type*} {l : Filter τ} [NeBot l]
    {ι : τ → Type*} {u : ∀ a, Run (ι a)} {s : τ → Sample α β} {t : Sample α β}
    {B A : ℝ} {err : τ → ℝ} (herr : Tendsto err l (𝓝 0))
    (h : ∀ᶠ a in l, (u a).B = B ∧ (s a).Restart t B (err a) A ∧
      (u a).SourceData γ ∧
      ∀ J, (u a).Eligible J → Nonempty (Sections (u a) (s a) ((u a).initial J))) :
    limsup (fun a => (u a).W) l ≤ 864 * t.CC B := by
  have ht : Tendsto (fun a => 864 * (t.CC B + 24 * err a * A ^ 2)) l (𝓝 (864 * t.CC B)) := by
    simpa using (((herr.const_mul 24).mul_const (A ^ 2)).const_add (t.CC B)).const_mul 864
  refine (limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  · filter_upwards [h] with a ha
    obtain ⟨hb, hr, src, geo⟩ := ha
    have hd := Run.dense_strips src geo
    rw [hb] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hr.cc (by norm_num))
  · exact isCoboundedUnder_le_of_eventually_le l (x := (0 : ℝ))
      (Eventually.of_forall fun a => (u a).nonneg)

end Dense
end PeriodicEuler
end
end
