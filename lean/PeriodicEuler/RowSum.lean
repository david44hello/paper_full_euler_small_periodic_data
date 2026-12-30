-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RunInput

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

namespace RunInput.Row

open scoped Classical

private theorem rowWeightSum (p : Row) (i : Fin p.m) :
    p.weight true i + p.weight false i = strength (p.front i) := by
  cases hf : p.family i <;> simp [Row.weight, hf]

private theorem rowEvalSum {ι : Type} (s : Finset ι) (μ : ι → SignedMeasure ℝ)
    (J : Set ℝ) :
    (∑ i ∈ s, μ i) J = ∑ i ∈ s, μ i J := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg (fun v : ℝ => μ i J + v) ih

private theorem rowFamilyEval (p : Row) (f : Bool) (z x y : ℝ) :
    (p.lift z f) (Ioc x y) =
      ∑ i, if liftAt z ((p.front i).x : Circle) ∈ Ioc x y
        then p.weight f i else 0 := by
  unfold Row.lift
  rw [rowEvalSum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : liftAt z ((p.front i).x : Circle) ∈ Ioc x y
  · rw [ite_eq_left hi]
    apply VectorMeasure.dirac_apply_of_mem
    · exact measurableSet_Ioc
    · exact hi
  · rw [ite_eq_right hi]
    apply VectorMeasure.dirac_apply_of_notMem
    exact hi

private def rowIncrement (p : Row) (z x y : ℝ) : ℝ :=
  ∑ i, if liftAt z ((p.front i).x : Circle) ∈ Ioc x y
    then velocity (p.front i).right - velocity (p.front i).left else 0

private theorem rowError {p : Row} {r : OneStep.Run} {t start C ε : ℝ}
    (h : p.Represents r t start C ε)
    (sig : ∀ i, |strength (p.front i) -
      (velocity (p.front i).right - velocity (p.front i).left)| ≤ (p.front i).extra)
    (z x y : ℝ) :
    |(p.lift z true) (Ioc x y) + (p.lift z false) (Ioc x y) -
      rowIncrement p z x y| ≤ ε := by
  rw [rowFamilyEval, rowFamilyEval, ← Finset.sum_add_distrib]
  unfold rowIncrement
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ h.extra
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : liftAt z ((p.front i).x : Circle) ∈ Ioc x y
  · simp only [ite_eq_left hi, rowWeightSum]
    exact sig i
  · simp only [ite_eq_right hi, add_zero, sub_zero, abs_zero]
    exact (abs_nonneg _).trans (sig i)

private theorem rowLiftMem (z : ℝ) (q : Circle) :
    liftAt z q ∈ Ioc z (z + 1) :=
  (AddCircle.equivIoc (1 : ℝ) z q).property

private theorem rowLiftCoe (z : ℝ) (q : Circle) :
    (liftAt z q : Circle) = q :=
  (AddCircle.equivIoc (1 : ℝ) z).symm_apply_apply q

private theorem rowLiftUnique {z u : ℝ} {q : Circle}
    (hu : u ∈ Ioc z (z + 1)) (hq : (u : Circle) = q) :
    liftAt z q = u := by
  subst q
  exact congrArg (fun w : Ioc z (z + 1) => (w : ℝ))
    ((AddCircle.equivIoc (1 : ℝ) z).apply_symm_apply ⟨u, hu⟩)

private theorem rowPeriodLift (q : Circle) :
    periodLift q = liftAt 0 q := by
  rfl

private theorem rowBase {p : Row} {r : OneStep.Run} {t start C ε : ℝ}
    (h : p.Represents r t start C ε) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    rowIncrement p 0 a b =
      velocity (r.profile t b) - velocity (r.profile t a) := by
  rw [h.trace velocity b ⟨ha.trans hab, hb⟩,
    h.trace velocity a ⟨ha, hab.trans hb⟩, add_sub_add_left_eq_sub]
  simp only [rowIncrement, EntropyStep.Jump.trace, Row.jumps,
    List.map_ofFn, List.sum_ofFn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hpos : 0 < liftAt 0 ((p.front i).x : Circle) :=
    (rowLiftMem 0 ((p.front i).x : Circle)).1
  simp only [Function.comp_apply, rowPeriodLift, mem_Ioc]
  split_ifs <;> (first | ring1 | grind)

private theorem rowShiftMem {z a b d : ℝ}
    (ha : z ≤ a) (hb : b ≤ z + 1)
    (ha' : d ≤ a) (hb' : b ≤ d + 1)
    (hd : Function.Periodic (fun u : ℝ => (u : Circle)) d)
    (q : Circle) :
    liftAt z q ∈ Ioc a b ↔ liftAt 0 q ∈ Ioc (a - d) (b - d) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have he : liftAt 0 q = liftAt z q - d := by
      apply rowLiftUnique
      · constructor <;> linarith
      · have e := hd (liftAt z q - d)
        rw [sub_add_cancel] at e
        exact e.symm.trans (rowLiftCoe z q)
    rw [he]
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    have he : liftAt z q = liftAt 0 q + d := by
      apply rowLiftUnique
      · constructor <;> linarith
      · exact (hd (liftAt 0 q)).trans (rowLiftCoe 0 q)
    rw [he]
    constructor <;> linarith

private theorem rowPiece {p : Row} {r : OneStep.Run} {t start C ε : ℝ}
    (h : p.Represents r t start C ε)
    (per : Function.Periodic (r.profile t) 1)
    {z a b : ℝ} (k : ℤ)
    (ha : z ≤ a) (hab : a ≤ b) (hb : b ≤ z + 1)
    (ha' : (k : ℝ) ≤ a) (hb' : b ≤ (k : ℝ) + 1) :
    rowIncrement p z a b =
      velocity (r.profile t b) - velocity (r.profile t a) := by
  have hc : Function.Periodic (fun u : ℝ => (u : Circle)) 1 := by
    intro u
    change ((u + 1 : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ))
    simp
  have hd : Function.Periodic (fun u : ℝ => (u : Circle)) (k : ℝ) := by
    simpa only [zsmul_eq_mul, mul_one] using hc.zsmul k
  have hp : Function.Periodic (r.profile t) (k : ℝ) := by
    simpa only [zsmul_eq_mul, mul_one] using per.zsmul k
  have hv (u : ℝ) : r.profile t (u - (k : ℝ)) = r.profile t u := by
    simpa only [sub_add_cancel] using (hp (u - (k : ℝ))).symm
  have h₀ : 0 ≤ a - (k : ℝ) := by linarith
  have h₁ : a - (k : ℝ) ≤ b - (k : ℝ) := by linarith
  have h₂ : b - (k : ℝ) ≤ 1 := by linarith
  calc
    rowIncrement p z a b = rowIncrement p 0 (a - (k : ℝ)) (b - (k : ℝ)) := by
      unfold rowIncrement
      refine Finset.sum_congr rfl ?_
      intro i _
      exact if_congr (rowShiftMem ha hb ha' hb' hd ((p.front i).x : Circle)) rfl rfl
    _ = velocity (r.profile t b) - velocity (r.profile t a) := by
      rw [rowBase h h₀ h₁ h₂, hv, hv]

private theorem rowSplit (p : Row) (z : ℝ) {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    rowIncrement p z a b = rowIncrement p z a m + rowIncrement p z m b := by
  unfold rowIncrement
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hw : liftAt z ((p.front i).x : Circle) ≤ m
  · simp [mem_Ioc, hw, hw.trans hmb, not_lt.mpr hw]
  · have hlt := lt_of_not_ge hw
    simp [mem_Ioc, hw, hlt, ham.trans_lt hlt]

private theorem rowInside {p : Row} {r : OneStep.Run} {t start C ε : ℝ}
    (h : p.Represents r t start C ε)
    (per : Function.Periodic (r.profile t) 1)
    {z a b : ℝ} (ha : z ≤ a) (hab : a ≤ b) (hb : b ≤ z + 1) :
    rowIncrement p z a b =
      velocity (r.profile t b) - velocity (r.profile t a) := by
  let n : ℤ := ⌊a⌋
  have hn : (n : ℝ) ≤ a := Int.floor_le a
  have hn' : a ≤ (n : ℝ) + 1 := (Int.lt_floor_add_one a).le
  rcases le_total b ((n : ℝ) + 1) with he | he
  · exact rowPiece h per n ha hab hb hn he
  · have hm : (n : ℝ) + 1 ≤ z + 1 := he.trans hb
    have hz : z ≤ (n : ℝ) + 1 := ha.trans hn'
    have hcast : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by simp
    have hleft : ((n + 1 : ℤ) : ℝ) ≤ (n : ℝ) + 1 := hcast.le
    have hright : b ≤ ((n + 1 : ℤ) : ℝ) + 1 := by
      rw [hcast]
      linarith
    have hfirst := rowPiece h per n ha hn' hm hn le_rfl
    have hsecond := rowPiece h per (n + 1) hz he hb hleft hright
    rw [rowSplit p z hn' he, hfirst, hsecond]
    ring

private theorem rowClampMem {z w : ℝ} (hw : w ∈ Ioc z (z + 1)) (x y : ℝ) :
    w ∈ Ioc x y ↔
      w ∈ Ioc (Localize.clampAt z (z + 1) x) (Localize.clampAt z (z + 1) y) := by
  simp [mem_Ioc, Localize.clampAt, max_lt_iff, min_lt_iff, le_max_iff,
    le_min_iff, hw.1, hw.2, not_le.mpr hw.1, not_lt.mpr hw.2]

private theorem rowClamped {p : Row} {r : OneStep.Run} {t start C ε : ℝ}
    (h : p.Represents r t start C ε)
    (per : Function.Periodic (r.profile t) 1) (z x y : ℝ) (hxy : x ≤ y) :
    rowIncrement p z x y =
      velocity (r.profile t (Localize.clampAt z (z + 1) y)) -
        velocity (r.profile t (Localize.clampAt z (z + 1) x)) := by
  have ha : z ≤ Localize.clampAt z (z + 1) x := le_max_left _ _
  have hab : Localize.clampAt z (z + 1) x ≤ Localize.clampAt z (z + 1) y :=
    Localize.clamp_mono z (z + 1) hxy
  have hb : Localize.clampAt z (z + 1) y ≤ z + 1 := by
    unfold Localize.clampAt
    exact max_le (by linarith) (min_le_right _ _)
  calc
    rowIncrement p z x y =
        rowIncrement p z (Localize.clampAt z (z + 1) x)
          (Localize.clampAt z (z + 1) y) := by
      unfold rowIncrement
      refine Finset.sum_congr rfl ?_
      intro i _
      exact if_congr (rowClampMem (rowLiftMem z ((p.front i).x : Circle)) x y) rfl rfl
    _ = _ := rowInside h per ha hab hb

end RunInput.Row

theorem RunInput.Row.Represents.lift_sum_le {p : RunInput.Row} {r : OneStep.Run}
    {t start C ε : ℝ} (h : p.Represents r t start C ε)
    (sig : ∀ i, |RunInput.strength (p.front i) -
      (velocity (p.front i).right - velocity (p.front i).left)| ≤ (p.front i).extra)
    (per : Function.Periodic (r.profile t) 1) (z x y : ℝ) (hxy : x ≤ y) :
    |(p.lift z true) (Ioc x y) + (p.lift z false) (Ioc x y) -
      (velocity (r.profile t (Localize.clampAt z (z+1) y)) -
        velocity (r.profile t (Localize.clampAt z (z+1) x)))| ≤ ε := by
  rw [← RunInput.Row.rowClamped h per z x y hxy]
  exact RunInput.Row.rowError h sig z x y

end PeriodicEuler
end
end
