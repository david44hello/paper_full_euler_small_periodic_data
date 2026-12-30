-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.AssignedStrips
public import PeriodicEuler.SourceSplit

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace PeriodicEuler
namespace AssignedStrips

open EntropyStep (Factors History ProductBound)
open UnitInteractions (mass mass_add mass_nonneg)

set_option autoImplicit false

/-! Point strips in Lemma 4.8. All terminals of one family are labelled in
the same run that defines W. The linear estimate uses the resolved initial
fronts and the source window even for strips below the mesh threshold. -/

variable {ι ℓ : Type*} {D : Run} {u : Dense.Run ι} {M : Point → ℝ}
  {I : Finset Point} {k : Factors} {σ : Segment D → ℝ}

theorem DisjointStrips.exclude {P Q A : Point} (h : DisjointStrips D P Q)
    (hp : Below D A P) (hq : Below D A Q) : False := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact (h i j).exclude hi hj

/-- The first forward slab contains the resolved initial fronts. Different
pieces of a rarefaction are different segments, even at a common foot. -/
def initialFronts (D : Run) : Finset (Segment D) :=
  let _ := Fintype.ofFinite (Segment D)
  univ.filter fun s => s.i.val + 1 = D.length

/-- Use the side of the segment in the first slab, allowing all translates. -/
def initialSection (D : Run) (P : Point) : Finset (Segment D) :=
  (initialFronts D).filter fun s => Below D s.top P

theorem DisjointStrips.initial {P Q : Point} (h : DisjointStrips D P Q) :
    Disjoint (initialSection D P) (initialSection D Q) := by
  refine Finset.disjoint_left.mpr fun s hs ht => ?_
  exact h.exclude (mem_filter.mp hs).2 (mem_filter.mp ht).2

/-- No resolved front is counted twice. The other family can be present
in the same initial multiset of sounds. -/
theorem initialSection_sum (hd : (I : Set Point).Pairwise (DisjointStrips D))
    {sounds : Multiset ℝ} (hs : (initialFronts D).val.map σ ≤ sounds) :
    ∑ P ∈ I, ∑ s ∈ initialSection D P, |σ s| ≤ mass sounds := by
  have sep : (I : Set Point).PairwiseDisjoint (initialSection D) :=
    fun _ hp _ hq hne => (hd hp hq hne).initial
  obtain ⟨other, rfl⟩ := Multiset.le_iff_exists_add.mp hs
  rw [← sum_biUnion sep, mass_add]
  apply le_add_of_le_of_nonneg _ (mass_nonneg other)
  rw [UnitInteractions.mass, Multiset.map_map]
  exact sum_le_sum_of_subset_of_nonneg
    (biUnion_subset.mpr fun _ _ => filter_subset _ _) (fun _ _ _ => abs_nonneg _)

/-- Point-strip labels for this family. The geometric criterion for the
abstract disjointness predicate includes each strip's own translates. -/
structure TerminalLabels (D : Run) (u : Dense.Run ι) where
  label : ↥(terminals D) ↪ ι
  point : ∀ P, u.d (label P) = 0
  disjoint : ∀ T : Finset ↥(terminals D),
    (∀ P ∈ T, ∀ Q ∈ T, ∀ i j : ℤ, (P.val, i) ≠ (Q.val, j) →
      Apart D (P.val, i) (Q.val, j)) → u.disjoint (T.map label)

namespace TerminalLabels

variable (p : TerminalLabels D u)

/-- Restrict to terminals before mapping, so even an empty run needs no
choice of a dummy label. -/
def labels (I : Finset Point) : Finset ι :=
  (I.subtype (· ∈ terminals D)).map p.label

theorem disjoint_labels (hd : (I : Set Point).Pairwise (DisjointStrips D)) :
    u.disjoint (p.labels I) := by
  apply p.disjoint
  intro P hp Q hq i j hne
  by_cases e : P.val = Q.val
  · exact apart_same_level D (congrArg Point.level e) hne
  exact hd (mem_subtype.mp hp) (mem_subtype.mp hq) e i j

theorem sum_labels (hi : I ⊆ terminals D) (f : Point → ℝ) (g : ι → ℝ)
    (eq : ∀ P, f P.val = g (p.label P)) :
    ∑ P ∈ I, f P = ∑ j ∈ p.labels I, g j := by
  rw [labels, sum_map, ← sum_subtype_of_mem f (p := (· ∈ terminals D)) (fun _ h => hi h)]
  exact sum_congr rfl fun P _ => eq P

/-- The density test for a point end follows from d = 0 and the mesh test. -/
theorem eligible (hm : ∀ P, M P.val = u.M (p.label P))
    (hd : (I : Set Point).Pairwise (DisjointStrips D))
    (he : ∀ P ∈ I, Real.sqrt u.ε ≤ M P) : u.Eligible (p.labels I) := by
  refine ⟨p.disjoint_labels hd, ?_⟩
  intro j hj
  obtain ⟨P, hp, rfl⟩ := mem_map.mp hj
  have h := he P.val (mem_subtype.mp hp)
  rw [hm P] at h
  rw [p.point, mul_zero]
  exact ⟨(Real.sqrt_nonneg _).trans h, h⟩

theorem cubes_le (hm : ∀ P, M P.val = u.M (p.label P)) (hi : I ⊆ terminals D)
    (hd : (I : Set Point).Pairwise (DisjointStrips D))
    (he : ∀ P ∈ I, Real.sqrt u.ε ≤ M P) : ∑ P ∈ I, M P ^ 3 ≤ u.W := by
  rw [p.sum_labels hi (fun P => M P ^ 3) (fun j => u.M j ^ 3)
    (fun P => congrArg (· ^ 3) (hm P))]
  exact (p.eligible hm hd he).cubes

variable {w : SourceSplit.Window ι ℓ}

/-- The period supply is used before any density or mesh selection. -/
theorem linear_le (hm : ∀ P, M P.val = u.M (p.label P))
    (hv : ∀ P, u.V (p.label P) = ∑ s ∈ initialSection D P.val, |σ s|)
    (hi : I ⊆ terminals D) (hd : (I : Set Point).Pairwise (DisjointStrips D))
    (a : w.Accounting u (p.labels I)) (hs : (initialFronts D).val.map σ ≤ w.sound 0) :
    ∑ P ∈ I, M P ≤ 2 * w.A := by
  rw [p.sum_labels hi M u.M hm]
  apply SourceSplit.Window.mass_cap a
  rw [← p.sum_labels hi (fun P => ∑ s ∈ initialSection D P, |σ s|) u.V
    (fun P => (hv P).symm)]
  exact (initialSection_sum hd hs).trans (a.tracking.size 0 (Nat.zero_le _))

/-- A common point for each incident label suffices to separate the cuts.
At an arrival use the incoming top, at a birth use the top of the labelled
outgoing segment. No constraint is imposed by an unused label. -/
def Incidence (w : SourceSplit.Window ι ℓ) : Prop :=
  ∀ x < w.n, ∀ c ∈ (w.r.vertex x).labels, ∃ A : Point, ∀ P,
    c ∈ (w.P (p.label P)).cut x → Below D A P.val

/-- Reuse the physical prefix of any accounted family (possibly empty).
Only the source identification and the incident labels depend on the new
family. In particular we need no disjointness between nested terminals. -/
theorem accounting {J : Finset ι} (base : w.Accounting u J)
    (source : ∀ P, u.S (p.label P) = (w.P (p.label P)).source w.n)
    (inc : p.Incidence w) (hd : (I : Set Point).Pairwise (DisjointStrips D)) :
    w.Accounting u (p.labels I) := by
  refine { base with source := ?_, cuts := ?_ }
  · intro j hj
    obtain ⟨P, _, rfl⟩ := mem_map.mp hj
    exact source P
  intro x hx j hj l hl hne
  obtain ⟨P, hp, rfl⟩ := mem_map.mp hj
  obtain ⟨Q, hq, rfl⟩ := mem_map.mp hl
  have sep := hd (mem_subtype.mp hp) (mem_subtype.mp hq)
    (fun e => hne (congrArg p.label (Subtype.ext e)))
  refine Finset.disjoint_left.mpr fun c hc hc' => ?_
  obtain ⟨A, ha⟩ := inc x hx c ((w.P (p.label P)).cut_subset x hc)
  exact sep.exclude (ha P hc) (ha Q hc')

/-- The actual initial strength plus the charges up to the strip's end.
Estimates asks for a total function, but only its terminal values are used. -/
def stripMass (σ : Segment D → ℝ) (w : SourceSplit.Window ι ℓ) (P : Point) : ℝ :=
  if h : P ∈ terminals D then
    (∑ s ∈ initialSection D P, |σ s|) + (w.P (p.label ⟨P, h⟩)).source w.n
  else 0

theorem stripMass_eq
    (hv : ∀ P, u.V (p.label P) = ∑ s ∈ initialSection D P.val, |σ s|)
    (source : ∀ P, u.S (p.label P) = (w.P (p.label P)).source w.n)
    (P : ↥(terminals D)) : p.stripMass σ w P.val = u.M (p.label P) := by
  rw [stripMass, dite_eq_left P.property, Dense.Run.M, hv P, source P]

end TerminalLabels

/-- The two estimates for every disjoint family of point strips, with the
actual ε and W of the dense run. The source window may vary with the family.
Its accounting is needed also when the family contains small strips. -/
theorem Budget.of_dense (p : TerminalLabels D u)
    (hm : ∀ P, M P.val = u.M (p.label P))
    (hv : ∀ P, u.V (p.label P) = ∑ s ∈ initialSection D P.val, |σ s|)
    (windows : ∀ I : Finset Point, I ⊆ terminals D → (I : Set Point).Pairwise (DisjointStrips D) →
      ∃ w : SourceSplit.Window ι ℓ, w.Accounting u (p.labels I) ∧
        (initialFronts D).val.map σ ≤ w.sound 0 ∧ 2 * w.A ≤ k.massCap) :
    Budget D k u.ε u.W M where
  linear I hi hd := by
    obtain ⟨w, a, hs, cap⟩ := windows I hi hd
    exact (p.linear_le hm hv hi hd a hs).trans cap
  eligible _ hi hd he := p.cubes_le hm hi hd he

/-- Single-window version. All disjoint-family accounting is derived from
the same source identities and the placement of individual incident labels. -/
theorem Budget.of_window (p : TerminalLabels D u)
    (hm : ∀ P, M P.val = u.M (p.label P))
    (hv : ∀ P, u.V (p.label P) = ∑ s ∈ initialSection D P.val, |σ s|)
    {w : SourceSplit.Window ι ℓ} {J : Finset ι} (base : w.Accounting u J)
    (hs : (initialFronts D).val.map σ ≤ w.sound 0)
    (source : ∀ P, u.S (p.label P) = (w.P (p.label P)).source w.n)
    (inc : p.Incidence w) (cap : 2 * w.A ≤ k.massCap) :
    Budget D k u.ε u.W M :=
  Budget.of_dense (ℓ := ℓ) p hm hv fun _ _ hd =>
    ⟨w, p.accounting base source inc hd, hs, cap⟩

/-- Use the section and source computation as M in the single-strip histories
and both crossing lists. The two budgets and mass consistency are automatic. -/
def Estimates.of_window {h : Joins D} {L : List (Item D)}
    (p : TerminalLabels D u) {w : SourceSplit.Window ι ℓ} {J : Finset ι}
    (base : w.Accounting u J) (hs : (initialFronts D).val.map σ ≤ w.sound 0)
    (hv : ∀ P, u.V (p.label P) = ∑ s ∈ initialSection D P.val, |σ s|)
    (source : ∀ P, u.S (p.label P) = (w.P (p.label P)).source w.n)
    (inc : p.Incidence w) (cap : 2 * w.A ≤ k.massCap)
    (last : Index D → Multiset ℝ)
    (history : ∀ P, History (p.stripMass σ w P.val) (last P) (entries h σ L P).same)
    (contacts : ∀ P, ProductBound (entries h σ L P).contacts (p.stripMass σ w P.val) k.contact)
    (opposite : ∀ P, ProductBound (entries h σ L P).opposite (p.stripMass σ w P.val) k.opposite) :
    Estimates h σ L k u.ε u.W where
  M := p.stripMass σ w
  last := last
  history := history
  contacts := contacts
  opposite := opposite
  budget := Budget.of_window p (p.stripMass_eq hv source) hv base hs source inc cap

end AssignedStrips
end PeriodicEuler
end
end
