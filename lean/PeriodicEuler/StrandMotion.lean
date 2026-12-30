-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabMiddle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Topology Classical
open Crossings

private theorem strand_fract_iff (x y : ℝ) :
    Int.fract x = Int.fract y ↔
      x - y ∈ Set.range (fun k : ℤ => (k : ℝ)) := by
  constructor
  · intro h
    refine ⟨⌊x⌋ - ⌊y⌋, ?_⟩
    change ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) = x - y
    rw [Int.cast_sub]
    unfold Int.fract at h
    linarith only [h]
  · rintro ⟨k, hk⟩
    change (k : ℝ) = x - y at hk
    have he : x = y + (k : ℝ) := by linarith only [hk]
    rw [he, Int.fract_add_intCast]

private theorem strand_integer_closed :
    IsClosed (Set.range (fun k : ℤ => (k : ℝ))) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hl : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h => hx ⟨⌊x⌋, h⟩)
  refine Filter.mem_of_superset (Ioo_mem_nhds hl (Int.lt_floor_add_one x)) ?_
  rintro y hy ⟨k, rfl⟩
  change (⌊x⌋ : ℝ) < (k : ℝ) ∧ (k : ℝ) < (⌊x⌋ : ℝ) + 1 at hy
  have h₁ : ⌊x⌋ < k := by exact_mod_cast hy.1
  have h₂ : k < ⌊x⌋ + 1 := by exact_mod_cast hy.2
  omega

private theorem strand_matching_closed {l r : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l r)) (hg : ContinuousOn g (Icc l r)) :
    IsClosed {t | t ∈ Icc l r ∧ Int.fract (f t) = Int.fract (g t)} := by
  let A : Set ℝ := {t | t ∈ Icc l r ∧ Int.fract (f t) = Int.fract (g t)}
  have hsub : A ⊆ Icc l r := fun _ ht => ht.1
  change IsClosed A
  suffices h : closure A ⊆ A by
    rw [← Set.Subset.antisymm h subset_closure]
    exact isClosed_closure
  intro x hx
  have hxi : x ∈ Icc l r := closure_minimal hsub isClosed_Icc hx
  have _ : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hlim : Tendsto (fun t => f t - g t) (𝓝[A] x) (𝓝 (f x - g x)) :=
    ((hf.sub hg) x hxi).mono hsub
  refine ⟨hxi, (strand_fract_iff _ _).mpr ?_⟩
  apply strand_integer_closed.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (strand_fract_iff _ _).mp ht.2

/-- On an open time cell a moving track agrees modulo one with one
and the same segment throughout. Endpoint coincidence is allowed. -/
theorem strand_motion {α : Type} [Finite α] (l r : ℝ) (lt : l < r)
    (f : ℝ → ℝ) (c : ContinuousOn f (Icc l r)) (g : α → ℝ → ℝ)
    (cont : ∀ i, ContinuousOn (g i) (Icc l r))
    (uniq : ∀ t ∈ Ioo l r, ∀ i j, Int.fract (g i t) = Int.fract (g j t) → i = j)
    (S : α → Prop) (hits : ∀ t ∈ Ioo l r, ∃ i, S i ∧ Int.fract (f t) = Int.fract (g i t)) :
    ∃ i, S i ∧ ∀ t ∈ Icc l r, Int.fract (f t) = Int.fract (g i t) := by
  let A : α → Set ℝ := fun i =>
    {t | t ∈ Icc l r ∧ Int.fract (f t) = Int.fract (g i t)}
  have hA : ∀ i, IsClosed (A i) :=
    fun i => strand_matching_closed c (cont i)
  obtain ⟨m, hml, hmr⟩ := exists_between lt
  have hm : m ∈ Ioo l r := ⟨hml, hmr⟩
  obtain ⟨i, hi, he⟩ := hits m hm
  have hmi : m ∈ A i := ⟨⟨hml.le, hmr.le⟩, he⟩
  let B : Set ℝ := ⋃ j : {j : α // j ≠ i}, A j.val
  have hB : IsClosed B := by
    unfold B
    exact isClosed_iUnion_of_finite fun j => hA j.val
  have disj : ∀ t ∈ Ioo l r, t ∈ A i → t ∉ B := by
    intro t ht hti htb
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp htb
    exact j.property (uniq t ht j.val i (hj.2.symm.trans hti.2))
  have cover : Ioo l r ⊆ Bᶜ ∪ (A i)ᶜ := by
    intro t ht
    by_cases ha : t ∈ A i
    · exact Or.inl (disj t ht ha)
    · exact Or.inr ha
  have inside : Ioo l r ⊆ A i := by
    intro t ht
    by_contra hn
    have conn : IsPreconnected (Ioo l r) := isPreconnected_Ioo
    obtain ⟨x, hx, hxB, hxA⟩ :=
      conn Bᶜ (A i)ᶜ hB.isOpen_compl (hA i).isOpen_compl cover
        ⟨m, hm, disj m hm hmi⟩ ⟨t, ht, hn⟩
    obtain ⟨j, _, hj⟩ := hits x hx
    have hxj : x ∈ A j := ⟨⟨hx.1.le, hx.2.le⟩, hj⟩
    have hne : j ≠ i := by
      intro h
      subst j
      exact hxA hxj
    exact hxB (Set.mem_iUnion.mpr ⟨⟨j, hne⟩, hxj⟩)
  have hall : closure (Ioo l r) ⊆ A i := closure_minimal inside (hA i)
  rw [closure_Ioo lt.ne] at hall
  exact ⟨i, hi, fun t ht => (hall ht).2⟩

end PeriodicEuler
end
end
