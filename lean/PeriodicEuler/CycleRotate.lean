-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cycle

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle

open FreeFlight

variable {F : Scene ℕ} {v x : Speed} {pending : Pending} {f : Data}
  {l r : List ℕ} {a b : State} {p : ℕ × ℕ}

/-- When the cut advances past the prefix l, its labels move up one period. -/
def rotateLift (x : Speed) (l : List ℕ) : Speed :=
  fun i => if i ∈ l then x i + 1 else x i

private theorem Before.shift {y : Speed} {i j : ℕ} (h : Before v x pending i j)
    (c : ℝ) (hi : y i = x i + c) (hj : y j = x j + c) :
    Before v y pending i j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hi, hj]
  · exact add_le_add h.left le_rfl
  · rw [add_right_comm (x i) c 1]
    exact add_le_add h.right le_rfl
  · exact fun e => h.tie (add_right_cancel e)
  · rw [add_right_comm (x i) c 1]
    exact fun e => h.seam (add_right_cancel e)

/-- Rotate an ordered word. Across the cut the old seam becomes a tie
and the old tie becomes a seam, with the same pending pairs. -/
theorem Order.rotate (h : Order F v pending x (l ++ r)) :
    Order F v pending (rotateLift x l) (r ++ l) := by
  have keep (i : ℕ) (hi : i ∈ r) : rotateLift x l i = x i :=
    ite_eq_right fun hl => h.unique.disjoint hl hi
  have up (i : ℕ) (hi : i ∈ l) : rotateLift x l i = x i + 1 := ite_eq_left hi
  refine ⟨List.nodup_append_comm.mp h.unique,
    (List.toFinset_eq_of_perm _ _ List.perm_append_comm).trans h.labels, ?_, ?_⟩
  · intro i hi
    rw [← h.site i (List.perm_append_comm.mem_iff.mp hi)]
    unfold rotateLift
    split
    · exact Int.fract_add_one _
    · rfl
  · obtain ⟨first, last, cross⟩ := List.pairwise_append.mp h.pairs
    refine List.pairwise_append.mpr ⟨last.imp_of_mem ?_, first.imp_of_mem ?_, ?_⟩
    · intro i j hi hj h'
      exact h'.shift 0 (by rw [keep i hi, add_zero]) (by rw [keep j hj, add_zero])
    · intro i j hi hj h'
      exact h'.shift 1 (up i hi) (up j hj)
    · intro j hj i hi
      have h' := cross i hi j hj
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [keep j hj, up i hi]
      · exact h'.right
      · exact add_le_add h'.left le_rfl
      · exact h'.seam
      · exact fun e => h'.tie (add_right_cancel e)

/-- The state at the cut closes the rotated chain. -/
theorem Chain.rotate (h : Chain f a (l ++ r) a) : ∃ b, Chain f b (r ++ l) b := by
  obtain ⟨b, first, last⟩ := h.split
  exact ⟨b, last.append first⟩

theorem Chain.head_eq {i : ℕ} (h : Chain f a (i :: l) b) : a = (f i).left := by
  cases h
  rfl

/-- An incoming pair in forward order cannot be a whole period apart.
The seam would require the reverse pending pair or exclude the given pair. -/
private theorem Before.pending_eq (h : Before v x pending p.1 p.2)
    (hs : F.Pending pending) (hp : p ∈ pending)
    (same : Int.fract (x p.2) = Int.fract (x p.1)) : x p.1 = x p.2 := by
  have lt : x p.2 < x p.1 + 1 := by
    apply h.right.lt_of_ne
    intro e
    rcases h.seam e with rev | ⟨absent, _⟩
    · exact (hs.incoming p hp).faster.not_ge (hs.incoming _ rev).faster.le
    · exact absent hp
  have small := Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h.left, sub_lt_iff_lt_add'.mpr lt⟩
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.mp same
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← small, hk, Int.fract_intCast]

/-- Once the first member is at the head, the next label is squeezed
onto the same site. Only the second member can occupy it. -/
private theorem Order.pending_head (h : Order F v pending x (p.1 :: l))
    (hs : F.Pending pending) (hp : p ∈ pending) :
    x p.1 = x p.2 ∧ ∃ t, l = p.2 :: t := by
  have inc := hs.incoming p hp
  have hj : p.2 ∈ p.1 :: l := by rw [← List.mem_toFinset, h.labels]; exact inc.right
  have mem := (List.mem_cons.mp hj).resolve_left fun e => inc.faster.ne (congrArg F.speed e)
  have same := (h.site _ hj).trans (inc.same.trans (h.site _ List.mem_cons_self).symm)
  have eq := ((List.pairwise_cons.mp h.pairs).1 _ mem).pending_eq hs hp same
  refine ⟨eq, ?_⟩
  cases l with
  | nil => cases mem
  | cons k t =>
    refine ⟨t, ?_⟩
    rcases List.mem_cons.mp mem with e | later
    · rw [e]
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h.pairs
    have lo := (first k List.mem_cons_self).left
    have hi := ((List.pairwise_cons.mp rest).1 _ later).left
    have ek : x k = x p.1 := le_antisymm (hi.trans_eq eq.symm) lo
    have hk : k ∈ p.1 :: k :: t := List.mem_cons_of_mem _ List.mem_cons_self
    have label : k ∈ F.labels := h.labels ▸ List.mem_toFinset.mpr hk
    have site : F.site k 0 = F.site p.1 0 := by
      rw [← h.site _ hk, ek, h.site _ List.mem_cons_self]
    have ne : k ≠ p.1 := fun e =>
      (List.nodup_cons.mp h.unique).1 (List.mem_cons.mpr (.inl e.symm))
    exact congrArg (· :: t) ((inc.only k label site).resolve_left ne)

/-- Cut a cyclic state path just before any chosen pending pair, including
a pair split by the original cut. All other pending pairs are retained. -/
theorem Cyclic.cut (h : Cyclic F v pending f) (hs : F.Pending pending) (hp : p ∈ pending) :
    ∃ x l, Order F v pending x (p.1 :: p.2 :: l) ∧ x p.1 = x p.2 ∧
      Chain f (f p.1).left (p.1 :: p.2 :: l) (f p.1).left := by
  obtain ⟨x, s, a, order, chain⟩ := h
  have hi : p.1 ∈ s := by rw [← List.mem_toFinset, order.labels]; exact (hs.incoming p hp).left
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hi
  have rot := order.rotate
  obtain ⟨b, path⟩ := chain.rotate
  rw [List.cons_append] at rot path
  obtain ⟨eq, t, ht⟩ := rot.pending_head hs hp
  rw [ht] at rot path
  rw [path.head_eq] at path
  exact ⟨_, t, rot, eq, path⟩

/-- The two incoming fronts share their intermediate state. -/
theorem Cyclic.middle (h : Cyclic F v pending f) (hs : F.Pending pending) (hp : p ∈ pending) :
    (f p.1).right = (f p.2).left := by
  obtain ⟨_, _, _, _, path⟩ := h.cut hs hp
  generalize (f p.1).left = a at path
  cases path with
  | cons tail => exact tail.head_eq

end Cycle
end PeriodicEuler
end
end
