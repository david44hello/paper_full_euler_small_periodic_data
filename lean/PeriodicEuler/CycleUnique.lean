-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRotate

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle

open FreeFlight

variable {F : Scene ℕ} {v x y : Speed} {s : Pending} {l r : List ℕ} {i j : ℕ}

/-- Opposite pending pairs would require opposite strict inequalities
between the incoming speeds. -/
theorem Tied.asymm (a : Tied v s i j) (hs : F.Pending s) : ¬ Tied v s j i := by
  rintro (rev | ⟨absent, lt⟩) <;> rcases a with fwd | ⟨missing, gt⟩
  · exact (hs.incoming _ fwd).faster.asymm (hs.incoming _ rev).faster
  · exact missing rev
  · exact absent fwd
  · exact gt.asymm lt

/-- A gap lies in [0,1]. The only possible ambiguity in its fractional
part is between a tie and a seam, which require opposite tie orders. -/
private theorem Before.gap_le (a : Before v x s i j) (b : Before v y s i j)
    (hs : F.Pending s) (same : Int.fract (x j - x i) = Int.fract (y j - y i)) :
    x j - x i ≤ y j - y i := by
  by_contra! lt
  have small : y j - y i < 1 := lt.trans_le (sub_le_iff_le_add'.mpr a.right)
  rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr b.left, small⟩] at same
  rcases a.right.lt_or_eq with h | h
  · rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr a.left, sub_lt_iff_lt_add'.mpr h⟩] at same
    exact lt.ne same.symm
  · rw [h, add_sub_cancel_left, Int.fract_one] at same
    exact (a.seam h).asymm hs (b.tie (sub_eq_zero.mp same.symm).symm)

private theorem Order.perm (a : Order F v s x l) (b : Order F v s y r) : l.Perm r := by
  apply (List.perm_ext_iff_of_nodup a.unique b.unique).mpr
  intro k
  rw [← List.mem_toFinset, a.labels, ← b.labels, List.mem_toFinset]

/-- With the same first label, the two lifts give the same displacement
to every subsequent label, hence the same linear order. -/
theorem Order.eq_of_head (a : Order F v s x (i :: l)) (b : Order F v s y (i :: r))
    (hs : F.Pending s) : l = r := by
  have perm := (a.perm b).cons_inv
  obtain ⟨ax, al⟩ := List.pairwise_cons.mp a.pairs
  obtain ⟨by', br⟩ := List.pairwise_cons.mp b.pairs
  have gap (k : ℕ) (hk : k ∈ r) : x k - x i = y k - y i := by
    have hl := perm.symm.subset hk
    have same : Int.fract (x k - x i) = Int.fract (y k - y i) := by
      rw [← Int.fract_fract_sub_fract, ← Int.fract_fract_sub_fract (y k),
        a.site k (List.mem_cons_of_mem i hl), b.site k (List.mem_cons_of_mem i hk),
        a.site i List.mem_cons_self, b.site i List.mem_cons_self]
    exact le_antisymm ((ax k hl).gap_le (by' k hk) hs same)
      ((by' k hk).gap_le (ax k hl) hs same.symm)
  refine perm.eq_of_pairwise ?_ al (br.imp_of_mem ?_)
  · intro j k _ _ hjk hkj
    have e := le_antisymm hjk.left hkj.left
    exact ((hjk.tie e).asymm hs (hkj.tie e.symm)).elim
  · intro j k hj hk h
    have ej := gap j hj
    have ek := gap k hk
    refine ⟨?_, ?_, fun e => h.tie ?_, fun e => h.seam ?_⟩
    · linarith only [ej, ek, h.left]
    · linarith only [ej, ek, h.right]
    · linarith only [ej, ek, e]
    · linarith only [ej, ek, e]

/-- Two orders of the same scene with the same nominal speeds and pending
pairs differ only by the choice of cut. -/
theorem Order.rotation (a : Order F v s x l) (b : Order F v s y r) (hs : F.Pending s) :
    ∃ n, l.rotate n = r := by
  cases r with
  | nil => exact ⟨0, (List.rotate_zero l).trans (a.perm b).eq_nil⟩
  | cons i r =>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((a.perm b).symm.subset List.mem_cons_self)
    refine ⟨p.length, ?_⟩
    rw [List.rotate_append_length_eq, List.cons_append]
    exact congrArg (i :: ·) (a.rotate.eq_of_head b hs)

end Cycle
end PeriodicEuler
end
end
