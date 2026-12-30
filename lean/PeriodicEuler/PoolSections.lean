-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open MeasureTheory
open scoped Classical
open LongBudget

private theorem pool_collect {α β : Type} (A : Finset α) (site : α → β)
    (f : α → ℝ) (a y : β)
    (support : ∀ x ∈ A, f x ≠ 0 → site x = a) :
    (if a = y then ∑ x ∈ A, f x else 0) =
      ∑ x ∈ A, if site x = y then f x else 0 := by
  by_cases h : a = y
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hz : f x = 0
    · simp [hz]
    rw [ite_eq_left ((support x hx hz).trans h)]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hz : f x = 0
    · simp [hz]
    rw [ite_eq_right (fun he => h ((support x hx hz).symm.trans he))]

private def PoolShares {ι : Type} (I : Finset ι) : Prop :=
  ∀ (α β : Type) (A : Finset α) (site : α → β)
    (mass : ι → α → ℝ) (inside : ι → α → Prop) (l r : ι → β),
    (∀ j ∈ I, ∀ x ∈ A, 0 ≤ mass j x) →
    (∀ j ∈ I, ∀ x ∈ A, mass j x ≠ 0 → ¬inside j x →
      site x = l j ∨ site x = r j) →
    ∃ a b : ι → ℝ,
      (∀ j ∈ I, 0 ≤ a j ∧ 0 ≤ b j ∧
        (∑ x ∈ A, mass j x) =
          (∑ x ∈ A, if inside j x then mass j x else 0) + (a j + b j) ∧
        (r j = l j → b j = 0)) ∧
      ∀ y, (∑ j ∈ I, ((if l j = y then a j else 0) +
        (if r j = y then b j else 0))) ≤
        ∑ x ∈ A, if site x = y then (∑ j ∈ I, mass j x) else 0

private theorem pool_shares {ι : Type} (I : Finset ι) : PoolShares I := by
  intro α β A site mass inside l r nn loc
  let outside (j : ι) (x : α) :=
    if inside j x then (0 : ℝ) else mass j x
  let L (j : ι) (x : α) :=
    if site x = l j then outside j x else 0
  let R (j : ι) (x : α) :=
    if site x = l j then 0 else outside j x
  have outside_nn (j : ι) (hj : j ∈ I) (x : α) (hx : x ∈ A) :
      0 ≤ outside j x := by
    dsimp only [outside]
    split
    · exact le_rfl
    · exact nn j hj x hx
  have combine (j : ι) (x : α) :
      L j x + R j x = outside j x := by
    by_cases h : site x = l j <;> simp [L,R,h]
  have left_support (j : ι) (x : α) (_hx : x ∈ A)
      (hne : L j x ≠ 0) : site x = l j := by
    by_contra h
    exact hne (ite_eq_right h)
  have right_support (j : ι) (hj : j ∈ I) (x : α) (hx : x ∈ A)
      (hne : R j x ≠ 0) : site x = r j := by
    have hl : site x ≠ l j := by
      intro h
      exact hne (ite_eq_left h)
    have hi : ¬inside j x := by
      intro h
      simp [R,outside,hl,h] at hne
    have hm : mass j x ≠ 0 := by
      simpa only [R,outside,ite_eq_right hl,ite_eq_right hi] using hne
    exact (loc j hj x hx hm hi).resolve_left hl
  refine ⟨fun j => ∑ x ∈ A, L j x, fun j => ∑ x ∈ A, R j x, ?_, ?_⟩
  · intro j hj
    refine ⟨?_,?_,?_,?_⟩
    · apply Finset.sum_nonneg
      intro x hx
      dsimp only [L]
      split
      · exact outside_nn j hj x hx
      · exact le_rfl
    · apply Finset.sum_nonneg
      intro x hx
      dsimp only [R]
      split
      · exact le_rfl
      · exact outside_nn j hj x hx
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [combine]
      by_cases hi : inside j x <;> simp [outside,hi]
    · intro eq
      apply Finset.sum_eq_zero
      intro x hx
      by_contra hne
      have h := (right_support j hj x hx hne).trans eq
      exact hne (ite_eq_left h)
  · intro y
    refine le_trans (b := ∑ j ∈ I, ∑ x ∈ A,
      if site x = y then mass j x else 0) ?_ ?_
    · apply Finset.sum_le_sum
      intro j hj
      rw [pool_collect A site (L j) (l j) y (left_support j),
        pool_collect A site (R j) (r j) y (right_support j hj),
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x hx
      by_cases h : site x = y
      · simp only [ite_eq_left h,combine]
        dsimp only [outside]
        split
        · exact nn j hj x hx
        · exact le_rfl
      · simp [h]
    · apply le_of_eq
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : site x = y <;> simp [h]

private theorem pool_atom_exists (q : Circle) :
    ∃ a : Arc, a.carrier = {q} ∧ a.length = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : Circle) = q := Quotient.exists_rep q
  let a : Arc := {
    lift := {x}
    connected := by
      constructor
      intro y hy z hz
      have ey : y = x := hy
      have ez : z = x := hz
      simp [ey, ez]
    short := by
      intro y hy z hz
      have ey : y = x := hy
      have ez : z = x := hz
      linarith only [ey, ez]
    measurable := by
      change MeasurableSet ((fun t : ℝ => (t : Circle)) '' ({x} : Set ℝ))
      rw [Set.image_singleton]
      exact measurableSet_singleton _ }
  refine ⟨a, ?_, ?_⟩
  · change (fun t : ℝ => (t : Circle)) '' ({x} : Set ℝ) = _
    rw [Set.image_singleton]
  · change volume.real ({x} : Set ℝ) = 0
    simp [measureReal_def]

private def pool_atom (q : Circle) : Arc :=
  (pool_atom_exists q).choose

private theorem pool_atom_carrier (q : Circle) :
    (pool_atom q).carrier = {q} :=
  (pool_atom_exists q).choose_spec.1

private theorem pool_atom_length (q : Circle) :
    (pool_atom q).length = 0 :=
  (pool_atom_exists q).choose_spec.2

private theorem pool_atom_injective : Function.Injective pool_atom := by
  intro q r h
  have hq : q ∈ (pool_atom q).carrier := by
    rw [pool_atom_carrier]
    exact Set.mem_singleton q
  rw [h, pool_atom_carrier] at hq
  exact hq

private theorem pool_atoms_disjoint (nodes : Finset Circle) :
    (↑(nodes.image pool_atom) : Set Arc).PairwiseDisjoint Arc.carrier := by
  intro a ha b hb hne
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hb
  apply Set.disjoint_left.mpr
  intro z hz hw
  rw [pool_atom_carrier] at hz hw
  have hq : z = q := hz
  have hr : z = r := hw
  exact hne (congrArg pool_atom (hq.symm.trans hr))

private theorem pool_atoms_length (nodes : Finset Circle) :
    ∀ a ∈ nodes.image pool_atom, a.length = 0 := by
  intro a ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ha
  exact pool_atom_length q

private theorem pool_atom_bound (μ : SignedMeasure Circle) (q : Circle) :
    |μ {q}| ≤ WaveMass.amount (Sampling.Part.variation.mass μ) (pool_atom q) := by
  change |μ {q}| ≤ μ.totalVariation.real (pool_atom q).carrier
  rw [pool_atom_carrier]
  exact μ.norm_le_totalVariation _

private theorem pool_endpoint_mem {ι α : Type} {I : Finset ι} {A : Finset α}
    (L R : ι → α) (l r : ι → ℝ)
    (hl : ∀ j ∈ I, 0 ≤ l j) (hr : ∀ j ∈ I, 0 ≤ r j)
    (absent : ∀ y ∉ A, (∑ j ∈ I, ((if L j = y then l j else 0) +
      (if R j = y then r j else 0))) ≤ 0) :
    (∀ j ∈ I, 0 < l j → L j ∈ A) ∧
    (∀ j ∈ I, 0 < r j → R j ∈ A) := by
  have left_nn (j : ι) (hj : j ∈ I) (y : α) :
      0 ≤ (if L j = y then l j else 0) := by
    split
    · exact hl j hj
    · exact le_rfl
  have right_nn (j : ι) (hj : j ∈ I) (y : α) :
      0 ≤ (if R j = y then r j else 0) := by
    split
    · exact hr j hj
    · exact le_rfl
  have used (j : ι) (hj : j ∈ I) (y : α)
      (pos : 0 < (if L j = y then l j else 0) +
        (if R j = y then r j else 0)) : y ∈ A := by
    by_contra h
    have nn : ∀ k ∈ I, 0 ≤ (if L k = y then l k else 0) +
        (if R k = y then r k else 0) :=
      fun k hk => add_nonneg (left_nn k hk y) (right_nn k hk y)
    exact (not_lt_of_ge ((Finset.single_le_sum nn hj).trans (absent y h))) pos
  constructor
  · intro j hj pos
    apply used j hj (L j)
    rw [ite_eq_left rfl]
    exact add_pos_of_pos_of_nonneg pos (right_nn j hj (L j))
  · intro j hj pos
    apply used j hj (R j)
    rw [ite_eq_left rfl]
    exact add_pos_of_nonneg_of_pos (left_nn j hj (R j)) pos

open UnitInteractions LongSources

private def PoolAllocation {ι : Type} {μ : SignedMeasure Circle}
    {nodes : Finset Circle} {a : Packets μ nodes}
    {I : Finset ι} {p : ι → Decay.Piece} (g : Initial a I p) : Prop :=
  let A := nodes.image pool_atom
  let L := fun j => pool_atom ((p j).1 : Circle)
  let R := fun j => pool_atom (right (p j) : Circle)
  (A : Set Arc).PairwiseDisjoint Arc.carrier ∧
  (∀ c ∈ A, c.length = 0) ∧
  ∃ l r : ι → ℝ,
    (∀ j ∈ I, 0 ≤ l j ∧ 0 ≤ r j ∧
      g.strength j =
        (∑ q ∈ nodes with q ∈ (interiorArc (p j)).carrier, mass (g.take j q)) +
          (l j + r j) ∧
      ((right (p j) : Circle) = ((p j).1 : Circle) → r j = 0)) ∧
    (∀ j ∈ I, 0 < l j → L j ∈ A) ∧
    (∀ j ∈ I, 0 < r j → R j ∈ A) ∧
    (∀ q ∈ nodes,
      (∑ j ∈ I with L j = pool_atom q, l j) +
        (∑ j ∈ I with R j = pool_atom q, r j) ≤ |μ {q}|)

private theorem pool_initial_shares {ι : Type} {μ : SignedMeasure Circle}
    {nodes : Finset Circle} {a : Packets μ nodes}
    {I : Finset ι} {p : ι → Decay.Piece} (g : Initial a I p)
    (split : PoolShares I) : PoolAllocation g := by
  let A := nodes.image pool_atom
  let L := fun j => pool_atom ((p j).1 : Circle)
  let R := fun j => pool_atom (right (p j) : Circle)
  let inside := fun j q => q ∈ (interiorArc (p j)).carrier
  let m := fun j q => mass (g.take j q)
  have nn : ∀ j ∈ I, ∀ q ∈ nodes, 0 ≤ m j q :=
    fun _ _ _ _ => mass_nonneg _
  have loc : ∀ j ∈ I, ∀ q ∈ nodes, m j q ≠ 0 → ¬inside j q →
      pool_atom q = L j ∨ pool_atom q = R j := by
    intro j hj q hq hm hi
    have ht : g.take j q ≠ 0 := by
      intro he
      apply hm
      dsimp only [m]
      rw [he]
      simp [mass]
    obtain ⟨x, hx, rfl⟩ := g.location j hj q hq ht
    rcases hx.1.eq_or_lt with he | hl
    · left
      subst x
      rfl
    rcases hx.2.eq_or_lt with he | hr
    · right
      subst x
      rfl
    exact (hi ⟨x, ⟨hl, hr⟩, rfl⟩).elim
  obtain ⟨l, r, parts, cap⟩ :=
    split Circle Arc nodes pool_atom m inside L R nn loc
  have absent (c : Arc) (hc : c ∉ A) :
      (∑ j ∈ I, ((if L j = c then l j else 0) +
        (if R j = c then r j else 0))) ≤ 0 := by
    refine (cap c).trans (le_of_eq ?_)
    apply Finset.sum_eq_zero
    intro q hq
    exact ite_eq_right (fun he => hc (Finset.mem_image.mpr ⟨q, hq, he⟩))
  obtain ⟨left_mem, right_mem⟩ :=
    pool_endpoint_mem (I := I) (A := A) L R l r
      (fun j hj => (parts j hj).1)
      (fun j hj => (parts j hj).2.1) absent
  refine ⟨pool_atoms_disjoint nodes, pool_atoms_length nodes,
    l, r, ?_, left_mem, right_mem, ?_⟩
  · intro j hj
    refine ⟨(parts j hj).1, (parts j hj).2.1, ?_, ?_⟩
    · rw [Finset.sum_filter]
      exact (parts j hj).2.2.1
    · intro he
      exact (parts j hj).2.2.2 (congrArg pool_atom he)
  · intro q hq
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine (cap (pool_atom q)).trans ?_
    rw [Finset.sum_eq_single_of_mem q hq]
    · rw [ite_eq_left rfl]
      exact g.node_cap hq
    · intro q' _ hne
      exact ite_eq_right (fun he => hne (pool_atom_injective he))

private def PoolBounds {ι : Type} {μ : SignedMeasure Circle}
    {nodes : Finset Circle} {a : Packets μ nodes}
    {I : Finset ι} {p : ι → Decay.Piece} (g : Initial a I p) : Prop :=
  let A := nodes.image pool_atom
  let L := fun j => pool_atom ((p j).1 : Circle)
  let R := fun j => pool_atom (right (p j) : Circle)
  let x := WaveMass.amount (Sampling.Part.variation.mass μ)
  (A : Set Arc).PairwiseDisjoint Arc.carrier ∧
  (∀ c ∈ A, c.length = 0) ∧
  ∃ l r : ι → ℝ,
    (∀ j ∈ I, 0 ≤ l j) ∧
    (∀ j ∈ I, 0 ≤ r j) ∧
    (∀ j ∈ I, g.strength j ≤ x (interiorArc (p j)) + (l j + r j)) ∧
    (∀ j ∈ I, R j = L j → r j = 0) ∧
    (∀ j ∈ I, 0 < l j → L j ∈ A) ∧
    (∀ j ∈ I, 0 < r j → R j ∈ A) ∧
    (∀ c ∈ A, (∑ j ∈ I with L j = c, l j) +
      (∑ j ∈ I with R j = c, r j) ≤ x c)

private theorem pool_bounds_of_allocation {ι : Type} {μ : SignedMeasure Circle}
    {nodes : Finset Circle} {a : Packets μ nodes}
    {I : Finset ι} {p : ι → Decay.Piece} (g : Initial a I p)
    (alloc : PoolAllocation g) : PoolBounds g := by
  obtain ⟨disj, len, l, r, parts, left_mem, right_mem, cap⟩ := alloc
  refine ⟨disj, len, l, r, fun j hj => (parts j hj).1,
    fun j hj => (parts j hj).2.1, ?_, ?_, left_mem, right_mem, ?_⟩
  · intro j hj
    rw [(parts j hj).2.2.1]
    exact add_le_add (g.interior_le hj) le_rfl
  · intro j hj he
    exact (parts j hj).2.2.2 (pool_atom_injective he)
  · intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    exact (cap q hq).trans (pool_atom_bound μ q)

private theorem pool_dense_of_geometry {ι : Type} {u : Dense.Run ι}
    (s : Sample u.ε) {I : Finset ι} {f : Bool}
    {nodes : Finset Circle} {a : Packets (LongBudget.wave s.sampled f) nodes}
    {p : ι → Decay.Piece} (g : Initial a I p)
    (bounds : PoolBounds g)
    (sep : (I : Set ι).PairwiseDisjoint (fun j => (interiorArc (p j)).carrier))
    (width : ∀ j ∈ I, (interiorArc (p j)).length ≤ u.D j)
    (amount : ∀ j ∈ I, u.V j ≤ g.strength j) :
    Nonempty (Dense.Sections u (ShortLink.arcSample s.sampled.waves) I) := by
  obtain ⟨disj, len, l, r, hl, hr, bound, _, lp, rq, cap⟩ := bounds
  have hx : (ShortLink.arcSample s.sampled.waves).x f =
      WaveMass.amount (Sampling.Part.variation.mass (LongBudget.wave s.sampled f)) := by
    cases f <;> rfl
  refine ⟨{
    f := f
    inside := fun j => interiorArc (p j)
    p := fun j => pool_atom ((p j).1 : Circle)
    q := fun j => pool_atom (right (p j) : Circle)
    l := l
    r := r
    A := nodes.image pool_atom
    separate := sep
    width := width
    split := ?_
    left := hl
    right := hr
    lp := lp
    rq := rq
    jumps := disj
    short := ?_
    shares := ?_ }⟩
  · intro j hj
    rw [hx, add_assoc]
    exact (amount j hj).trans (bound j hj)
  · intro c hc
    change 2 * u.B * c.length ≤ _
    rw [len c hc, mul_zero]
    exact (ShortLink.arcSample s.sampled.waves).nonneg f c
  · intro c hc
    rw [hx]
    exact cap c hc

open Decay in
private theorem pool_dense_of_bounds {ι : Type} {u : Dense.Run ι}
    (s : Sample u.ε) {I : Finset ι} (g : Sections u s I)
    (bounds : PoolBounds g.initial) :
    Nonempty (Dense.Sections u (ShortLink.arcSample s.sampled.waves) I) := by
  exact pool_dense_of_geometry s g.initial bounds (arcs_disjoint g.apart)
    g.width (fun j hj => (g.read j hj).le)

private theorem pool_dense_of_allocation {ι : Type} {u : Dense.Run ι}
    (s : Sample u.ε) {I : Finset ι} (g : Sections u s I)
    (alloc : PoolAllocation g.initial) :
    Nonempty (Dense.Sections u (ShortLink.arcSample s.sampled.waves) I) := by
  exact pool_dense_of_bounds s g (pool_bounds_of_allocation g.initial alloc)

private theorem pool_sections_of_shares {ι : Type} {u : Dense.Run ι}
    (s : Sample u.ε) {I : Finset ι} (g : Sections u s I)
    (split : PoolShares I) :
    Nonempty (Dense.Sections u (ShortLink.arcSample s.sampled.waves) I) := by
  exact pool_dense_of_allocation s g (pool_initial_shares g.initial split)

/-- Initial fan ownership also supplies the short sequence test. -/
theorem LongBudget.Sections.toDense {ι : Type} {u : Dense.Run ι}
    (s : Sample u.ε) {I : Finset ι} (g : Sections u s I) :
    Nonempty (Dense.Sections u (ShortLink.arcSample s.sampled.waves) I) := by
  exact pool_sections_of_shares s g (pool_shares I)

end PeriodicEuler
end
end
