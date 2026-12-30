-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Backward

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Backward

def Backward.Front.offset (f : Backward.Front) (k : ℤ) : Backward.Front := { f with x := f.x + k }

private theorem tile_x (f : Front) (k : ℤ) :
    (f.offset k).x = f.x + (k : ℝ) := by
  rfl

private theorem tile_pos (f : Front) (k : ℤ) (t : ℝ) :
    (f.offset k).pos t = f.pos t + (k : ℝ) := by
  simp only [Front.pos, Front.offset]
  ring

private def tileCopies (fs : List Front) (k : ℤ) : ℕ → List Front
  | 0 => []
  | n + 1 => fs.map (fun f => f.offset (k + (n : ℤ))) ++ tileCopies fs k n

private theorem tileCopies_succ (fs : List Front) (k : ℤ) (n : ℕ) :
    tileCopies fs k (n + 1) =
      fs.map (fun f => f.offset (k + (n : ℤ))) ++ tileCopies fs k n := by
  rw [tileCopies]

private theorem tile_mem (fs : List Front) (k : ℤ) (n : ℕ) (f : Front) :
    f ∈ tileCopies fs k n ↔
      ∃ g ∈ fs, ∃ j : ℤ, k ≤ j ∧ j < k + (n : ℤ) ∧ f = g.offset j := by
  induction n with
  | zero =>
    rw [tileCopies]
    constructor
    · intro hf
      cases hf
    · rintro ⟨g, hg, j, hj, hj', he⟩
      omega
  | succ n ih =>
    rw [tileCopies_succ, List.mem_append, ih]
    constructor
    · rintro (hf | ⟨g, hg, j, hj, hj', he⟩)
      · obtain ⟨g, hg, he⟩ := List.mem_map.mp hf
        exact ⟨g, hg, k + (n : ℤ), by omega, by omega, he.symm⟩
      · exact ⟨g, hg, j, hj, by omega, he⟩
    · rintro ⟨g, hg, j, hj, hj', he⟩
      by_cases hlt : j < k + (n : ℤ)
      · exact Or.inr ⟨g, hg, j, hj, hlt, he⟩
      · have heq : j = k + (n : ℤ) := by omega
        subst j
        exact Or.inl (List.mem_map.mpr ⟨g, hg, he.symm⟩)

private theorem tile_far_append (c : ℝ) (fs low : List Front) (k : ℤ)
    (hl : far c low = c) :
    far c (fs.map (fun f => f.offset k) ++ low) = far c fs := by
  cases fs with
  | nil => simpa [far] using hl
  | cons f fs => rfl

private theorem tile_add {c T : ℝ} {fs low : List Front} (k : ℤ)
    (h : Diagram c T fs) (hl : Diagram c T low) (hc : far c low = c)
    (sep : ∀ f ∈ fs, ∀ g ∈ low,
      g.x ≤ (f.offset k).x ∧ g.pos T ≤ (f.offset k).pos T ∧
      (g.x ≠ (f.offset k).x ∨ g.pos T ≠ (f.offset k).pos T)) :
    Diagram c T (fs.map (fun f => f.offset k) ++ low) := by
  revert sep
  induction h with
  | empty =>
    intro _
    simpa only [List.map_nil, List.nil_append] using hl
  | @add f fs tail adj speed start finish distinct ih =>
    intro sep
    have htail : Diagram c T (fs.map (fun a => a.offset k) ++ low) :=
      ih (fun a ha => sep a (List.mem_cons.mpr (Or.inr ha)))
    have hs : ∀ g ∈ fs.map (fun a => a.offset k) ++ low,
        g.x ≤ (f.offset k).x ∧ g.pos T ≤ (f.offset k).pos T ∧
        (g.x ≠ (f.offset k).x ∨ g.pos T ≠ (f.offset k).pos T) := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
        simp only [tile_x, tile_pos]
        refine ⟨add_le_add (start a ha) le_rfl,
          add_le_add (finish a ha) le_rfl, ?_⟩
        rcases distinct a ha with hx | ht
        · exact Or.inl (fun he => hx (add_right_cancel he))
        · exact Or.inr (fun he => ht (add_right_cancel he))
      · exact sep f (List.mem_cons.mpr (Or.inl rfl)) g hg
    simp only [List.map_cons, List.cons_append]
    refine Diagram.add htail ?_ ?_ ?_ ?_ ?_
    · exact (tile_far_append c fs low k hc).trans adj
    · exact speed
    · exact fun g hg => (hs g hg).1
    · exact fun g hg => (hs g hg).2.1
    · exact fun g hg => (hs g hg).2.2

private theorem tile_sep {T : ℝ} {f g : Front} {j k : ℤ}
    (hs : g.x ≤ f.x + 1 ∧ g.pos T ≤ f.pos T + 1 ∧
      (g.x ≠ f.x + 1 ∨ g.pos T ≠ f.pos T + 1))
    (hj : j < k) :
    (g.offset j).x ≤ (f.offset k).x ∧
    (g.offset j).pos T ≤ (f.offset k).pos T ∧
    ((g.offset j).x ≠ (f.offset k).x ∨
      (g.offset j).pos T ≠ (f.offset k).pos T) := by
  have hk : (j : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast (show j + 1 ≤ k by omega)
  rcases hs with ⟨hx, ht, hd⟩
  simp only [tile_x, tile_pos]
  refine ⟨by linarith only [hx, hk], by linarith only [ht, hk], ?_⟩
  rcases hd with hd | hd
  · left
    intro he
    linarith only [lt_of_le_of_ne hx hd, hk, he]
  · right
    intro he
    linarith only [lt_of_le_of_ne ht hd, hk, he]

private theorem tile_diagram {fs : List Front} {c T : ℝ}
    (h : Diagram c T fs) (close : far c fs = c)
    (seam : ∀ f ∈ fs, ∀ g ∈ fs, f.x ≤ g.x + 1 ∧ f.pos T ≤ g.pos T + 1 ∧
      (f.x ≠ g.x + 1 ∨ f.pos T ≠ g.pos T + 1))
    (k : ℤ) (n : ℕ) :
    Diagram c T (tileCopies fs k n) ∧ far c (tileCopies fs k n) = c := by
  induction n with
  | zero =>
    rw [tileCopies]
    exact ⟨Diagram.empty, rfl⟩
  | succ n ih =>
    rw [tileCopies_succ]
    refine ⟨tile_add (k + (n : ℤ)) h ih.1 ih.2 ?_,
      (tile_far_append c fs (tileCopies fs k n) (k + (n : ℤ)) ih.2).trans close⟩
    intro f hf g hg
    obtain ⟨a, ha, j, _, hj, rfl⟩ := (tile_mem fs k n g).mp hg
    exact tile_sep (seam a ha f hf) hj

private theorem tile_bounded {fs : List Front} {c M : ℝ}
    (bound : Bounded c M fs) (k : ℤ) (n : ℕ) :
    Bounded c M (tileCopies fs k n) := by
  refine ⟨bound.1, ?_⟩
  intro f hf
  obtain ⟨g, hg, j, _, _, rfl⟩ := (tile_mem fs k n f).mp hf
  exact bound.2 g hg

private theorem tile_map_next (fs : List Front) (j : ℤ) :
    (fs.map (fun f => f.offset j)).map Front.next =
      fs.map (fun f => f.offset (j + 1)) := by
  have he : Front.next ∘ (fun f : Front => f.offset j) =
      (fun f : Front => f.offset (j + 1)) := by
    funext f
    simp [Function.comp, Front.next, Front.offset, add_assoc]
  rw [List.map_map, he]

private theorem tile_overlap (fs : List Front) (k : ℤ) (n : ℕ) :
    tileCopies fs k (n + 1) =
      (tileCopies fs k n).map Front.next ++ fs.map (fun f => f.offset k) := by
  induction n with
  | zero =>
    simp [tileCopies]
  | succ n ih =>
    have hidx : k + ((n + 1 : ℕ) : ℤ) = k + (n : ℤ) + 1 := by omega
    conv =>
      lhs
      rw [tileCopies_succ fs k (n + 1), ih]
    rw [tileCopies_succ fs k n, List.map_append, tile_map_next,
      List.append_assoc, hidx]

private theorem tile_between (f : Front) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    min f.x (f.pos T) ≤ f.pos t ∧ f.pos t ≤ max f.x (f.pos T) := by
  rcases le_total 0 f.v with hv | hv
  · have h₁ : f.pos T ≤ f.pos t := by
      unfold Front.pos
      linarith only [mul_le_mul_of_nonneg_left ht.2 hv]
    have h₂ : f.pos t ≤ f.x := by
      unfold Front.pos
      linarith only [mul_nonneg hv ht.1]
    exact ⟨le_trans (min_le_right _ _) h₁, le_trans h₂ (le_max_left _ _)⟩
  · have h₁ : f.x ≤ f.pos t := by
      unfold Front.pos
      linarith only [mul_nonpos_of_nonpos_of_nonneg hv ht.1]
    have h₂ : f.pos t ≤ f.pos T := by
      unfold Front.pos
      linarith only [mul_le_mul_of_nonpos_left ht.2 hv]
    exact ⟨le_trans (min_le_left _ _) h₁, le_trans h₂ (le_max_right _ _)⟩

private theorem tile_bounds (fs : List Front) (T : ℝ) :
    ∃ a b : ℝ, ∀ f ∈ fs, ∀ t ∈ Icc 0 T, a ≤ f.pos t ∧ f.pos t ≤ b := by
  induction fs with
  | nil =>
    exact ⟨0, 0, by simp⟩
  | cons f fs ih =>
    obtain ⟨a, b, hb⟩ := ih
    refine ⟨min a (min f.x (f.pos T)), max b (max f.x (f.pos T)), ?_⟩
    intro g hg t ht
    rcases List.mem_cons.mp hg with he | hg
    · subst g
      obtain ⟨hl, hu⟩ := tile_between f ht
      exact ⟨le_trans (min_le_right _ _) hl, le_trans hu (le_max_right _ _)⟩
    · obtain ⟨hl, hu⟩ := hb g hg t ht
      exact ⟨le_trans (min_le_left _ _) hl, le_trans hu (le_max_left _ _)⟩

/-- Extend a single closed physical period to a finite window. Include every
copy passing through [L,U] and at least one whole central copy. -/
theorem Backward.tile {fs : List Backward.Front} {c T M : ℝ}
    (ht : 0 < T) (h : Diagram c T fs) (bound : Bounded c M fs) (close : far c fs = c)
    (seam : ∀ f ∈ fs, ∀ g ∈ fs, f.x ≤ g.x + 1 ∧ f.pos T ≤ g.pos T + 1 ∧
      (f.x ≠ g.x + 1 ∨ f.pos T ≠ g.pos T + 1)) (L U : ℝ) :
    ∃ d : Slab, d.T = T ∧ d.c = c ∧ Window d L U M ∧
      (∀ f ∈ d.fs, ∃ g ∈ fs, ∃ k : ℤ, f = g.offset k) ∧
      (∀ f ∈ fs, f ∈ d.fs) ∧
      (∀ f ∈ fs, ∀ k : ℤ, ∀ t ∈ Icc 0 T, (f.offset k).pos t ∈ Icc L U → f.offset k ∈ d.fs) := by
  obtain ⟨a, b, hb⟩ := tile_bounds fs T
  obtain ⟨m, hm⟩ := exists_nat_gt (b - L)
  obtain ⟨p, hp⟩ := exists_nat_gt (U - a)
  let k : ℤ := -(m : ℤ)
  let n : ℕ := m + p
  let r : ℤ := k + (n : ℤ) + 1
  have hk : k ≤ 0 := by
    dsimp [k]
    omega
  have hr_eq : r = (p : ℤ) + 1 := by
    dsimp [r, k, n]
    omega
  have hr : 0 < r := by omega
  have hidx : k + ((n + 1 : ℕ) : ℤ) = r := by
    dsimp [r]
    omega
  have hL : b + (k : ℝ) < L := by
    dsimp [k]
    push_cast
    linarith only [hm]
  have hU : U < a + (r : ℝ) := by
    rw [hr_eq]
    push_cast
    linarith only [hp]
  have low : ∀ f ∈ fs, ∀ j : ℤ, j ≤ k → ∀ t ∈ Icc 0 T,
      (f.offset j).pos t < L := by
    intro f hf j hj t htime
    rw [tile_pos]
    have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    exact lt_of_le_of_lt (add_le_add (hb f hf t htime).2 hj') hL
  have high : ∀ f ∈ fs, ∀ j : ℤ, r ≤ j → ∀ t ∈ Icc 0 T,
      U < (f.offset j).pos t := by
    intro f hf j hj t htime
    rw [tile_pos]
    have hj' : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact lt_of_lt_of_le hU (add_le_add (hb f hf t htime).1 hj')
  let d : Slab :=
    ⟨c, T, tileCopies fs k (n + 1), ht, (tile_diagram h close seam k (n + 1)).1⟩
  have hmem (f : Front) : f ∈ d.fs ↔
      ∃ g ∈ fs, ∃ j : ℤ, k ≤ j ∧ j < r ∧ f = g.offset j := by
    change f ∈ tileCopies fs k (n + 1) ↔ _
    rw [tile_mem, hidx]
  refine ⟨d, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨tile_bounded bound k (n + 1), ?_⟩
    refine ⟨(tileCopies fs k n).map Front.next,
      fs.map (fun f => f.offset k), fs.map (fun f => f.offset r),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact tile_overlap fs k n
    · change (tileCopies fs k (n + 1)).map Front.next =
        fs.map (fun f => f.offset r) ++ (tileCopies fs k n).map Front.next
      rw [tileCopies_succ, List.map_append, tile_map_next]
    · change far c (fs.map (fun f => f.offset k)) = c
      simpa only [List.append_nil] using
        (tile_far_append c fs [] k (by rfl)).trans close
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact low g hg k le_rfl
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact high g hg r le_rfl
  · intro f hf
    obtain ⟨g, hg, j, _, _, he⟩ := (hmem f).mp hf
    exact ⟨g, hg, j, he⟩
  · intro f hf
    refine (hmem f).mpr ⟨f, hf, 0, hk, hr, ?_⟩
    simp [Front.offset]
  · intro f hf j t htime hx
    refine (hmem (f.offset j)).mpr ⟨f, hf, j, ?_, ?_, rfl⟩
    · exact le_of_not_gt (fun hj =>
        (not_lt_of_ge hx.1) (low f hf j hj.le t htime))
    · exact lt_of_not_ge (fun hj =>
        (not_lt_of_ge hx.2) (high f hf j hj t htime))

end PeriodicEuler
end
end
