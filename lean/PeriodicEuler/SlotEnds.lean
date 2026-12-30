-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotSorted
public import PeriodicEuler.StripBreaks

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
set_option autoImplicit false

namespace LocalFans

/-- A lift at the left endpoint is harmless by right continuity. With
no lifts at all, the ordinary row supplies the constant state. -/
theorem InGaps.eq_of_clear {r : RunInput.Row} {f : Profile} {a b : ℝ}
    (gaps : InGaps r 0 f) (empty : r.m = 0 → ∀ z, f z = f 0)
    (ab : a ≤ b) (clear : ∀ q, pos r q 0 ∉ Ioc a b) : f a = f b := by
  by_cases hm : r.m = 0
  · exact (empty hm a).trans (empty hm b).symm
  -- Maximize over the last translate of each label at or before b.
  let last (i : Fin r.m) : Lift r := (i, ⌊b - (r.front i).x⌋)
  have ne : (Finset.univ : Finset (Fin r.m)).Nonempty :=
    ⟨⟨0,Nat.pos_of_ne_zero hm⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,best⟩ := Finset.exists_max_image _ (fun j => pos r (last j) 0) ne
  have hb : pos r (last i) 0 ≤ b := by
    simp only [last,pos,mul_zero,add_zero]
    linarith only [Int.floor_le (b - (r.front i).x)]
  have top : ∀ q, pos r q 0 ≤ b → pos r q 0 ≤ pos r (last i) 0 := by
    rintro ⟨j,k⟩ hk
    refine le_trans ?_ (best j (Finset.mem_univ _))
    simp only [last,pos,mul_zero,add_zero] at hk ⊢
    exact add_le_add_right (Int.cast_le.mpr (Int.le_floor.mpr (by linarith only [hk]))) _
  have ha := le_of_not_gt fun h => clear (last i) ⟨h,hb⟩
  exact (gaps.right _ a ha fun q hq => top q (hq.trans ab)).trans
    (gaps.right _ b hb top).symm

end LocalFans

namespace Width.GridRegular
open LocalFans (Lift pos Ordinary)

/-- Test a single boundary using the physical row, before choosing which
endpoint lifts are retained in a subflight. -/
def RowEnd (G : Gas) (r : RunInput.Row) (w : Bool) (f : Profile) (z v : ℝ) : Prop :=
  ((∀ q, pos r q 0 ≠ z) ∧ v = Subflight.oriented w (G.soundSpeed (f z))) ∨
    ∃ q : Lift r, pos r q 0 = z ∧ r.family q.1 = w ∧
      Subflight.readKind (r.front q.1).kind = .rare ∧ v = (r.front q.1).speed

variable {G : Gas} {w : Bool} {r : RunInput.Row} {U : OneStep.Run}
  {t x y u v : ℝ} {keepLo keepHi : Prop}

theorem RowEnd.toEnd {f : Profile} {z : ℝ} {l : State} (test : RowEnd G r w f z v)
    (gap : (∀ q, pos r q 0 ≠ z) → l = f z)
    (side : ∀ q, pos r q 0 = z → l = (r.front q.1).left ∨ l = (r.front q.1).right) :
    End G r w l v := by
  rcases test with ⟨miss,speed⟩ | ⟨q,hit,family,kind,speed⟩
  · rw [gap miss]
    exact .inl speed
  exact .inr ⟨q.1,family,kind,speed,side q hit⟩

namespace SlotSorted

variable (d : SlotSorted U t r x y u v keepLo keepHi)

private theorem row_empty (ord : Ordinary r (fun h => U.profile (t+h))) (hm : r.m = 0) :
    ∀ z, U.profile t z = U.profile t 0 := by
  simpa only [add_zero] using (ord.empty hm).self_of_nhds

theorem lo_clear (ord : Ordinary r (fun h => U.profile (t+h))) (xy : x ≤ y)
    (miss : ∀ q, pos r q 0 ≠ x) : d.p.state 0 = U.profile t x := by
  by_cases hn : d.p.n = 0
  · rw [d.emptyState hn]
    symm
    apply d.gaps.eq_of_clear (row_empty ord) (by linarith only [xy])
    intro q h
    exact d.clear_empty hn q ⟨h.1,by linarith only [h.1,h.2]⟩
  let i : Fin d.p.n := ⟨0,Nat.pos_of_ne_zero hn⟩
  have lt := (d.mem i).1.1.lt_of_ne (miss _).symm
  refine (d.left i).trans (d.gaps.left _ x lt ?_).symm
  intro q hq
  apply le_of_not_gt
  intro bad
  apply d.clear 0 (Nat.succ_pos _) q
  rw [d.loPos]
  exact ⟨hq,bad.trans_eq (d.place i)⟩

theorem hi_clear (ord : Ordinary r (fun h => U.profile (t+h))) (xy : x ≤ y)
    (miss : ∀ q, pos r q 0 ≠ y) : d.p.state d.p.n = U.profile t y := by
  by_cases hn : d.p.n = 0
  · rw [hn,d.emptyState hn]
    apply d.gaps.eq_of_clear (row_empty ord) (by linarith only [xy])
    intro q h
    exact d.clear_empty hn q ⟨by linarith only [h.1,h.2],h.2.lt_of_ne (miss q)⟩
  let i : Fin d.p.n := ⟨d.p.n-1,by omega⟩
  have last : i.val+1 = d.p.n := by dsimp [i]; omega
  rw [← last]
  refine (d.right i).trans (d.gaps.right _ y (d.mem i).1.2 ?_).symm
  intro q hq
  apply le_of_not_gt
  intro bad
  apply d.clear d.p.n (Nat.lt_succ_self _) q
  rw [d.hiPos,← last,← d.place i]
  exact ⟨bad,hq.lt_of_ne (miss q)⟩

/-- At zero width, retaining the hit gives one front and both traces.
Otherwise the unique state is the profile at the hit, hence its right trace. -/
theorem collapsed_hit (eq : x = y) (q : Lift r) (hit : pos r q 0 = x) :
    d.p.state 0 = (if keepLo ∧ keepHi then (r.front q.1).left else (r.front q.1).right) ∧
    d.p.state d.p.n = (r.front q.1).right := by
  by_cases flags : keepLo ∧ keepHi
  · rw [ite_eq_left flags]
    obtain ⟨i,hi⟩ := (d.eligible q).mp
      ⟨⟨hit.ge,(hit.trans eq).le⟩,fun _ => flags.1,fun _ => flags.2⟩
    have only (j : Fin d.p.n) : i = j := by
      apply d.strict.injective
      have hj := (d.mem j).1
      exact ((congrArg (fun a => pos r a 0) hi).trans hit).trans
        (le_antisymm hj.1 (hj.2.trans_eq eq.symm))
    have hn : 0 < d.p.n := (Nat.zero_le i.val).trans_lt i.isLt
    have first : i.val = 0 := congrArg Fin.val (only ⟨0,hn⟩)
    have last : i.val+1 = d.p.n := by
      have top : i.val = d.p.n-1 := congrArg Fin.val (only ⟨d.p.n-1,by omega⟩)
      omega
    exact ⟨by simpa only [hi,first] using d.left i,by simpa only [hi,last] using d.right i⟩
  obtain ⟨hn,state⟩ := d.collapsed eq flags
  have trace := d.gaps.right q x hit.le (fun _ h => h.trans_eq hit.symm)
  rw [ite_eq_right flags,hn,state,trace]
  exact ⟨rfl,rfl⟩

theorem lo_end (ord : Ordinary r (fun h => U.profile (t+h))) (xy : x ≤ y)
    (lo : RowEnd G r w (U.profile t) x u) : End G r w (d.p.state 0) u := by
  apply lo.toEnd (d.lo_clear ord xy)
  intro q hit
  rcases xy.eq_or_lt with eq | lt
  · rw [(d.collapsed_hit eq q hit).1]
    split <;> simp
  rw [d.lo_hit lt q hit]
  split <;> simp

theorem hi_end (ord : Ordinary r (fun h => U.profile (t+h))) (xy : x ≤ y)
    (hi : RowEnd G r w (U.profile t) y v) : End G r w (d.p.state d.p.n) v := by
  apply hi.toEnd (d.hi_clear ord xy)
  intro q hit
  rcases xy.eq_or_lt with eq | lt
  · exact .inr (d.collapsed_hit eq q (hit.trans eq.symm)).2
  rw [d.hi_hit lt q hit]
  split <;> simp

/-- Both endpoint tests are independent of the inclusion flags. -/
def placed_of_rowEnds (ord : Ordinary r (fun h => U.profile (t+h))) (xy : x ≤ y)
    (lo : RowEnd G r w (U.profile t) x u) (hi : RowEnd G r w (U.profile t) y v) :
    Placed G U t r w d.p :=
  d.placed (d.lo_end ord xy lo) (d.hi_end ord xy hi)

end SlotSorted
end Width.GridRegular
end PeriodicEuler
end
end
