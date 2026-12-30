-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotEnds
public import PeriodicEuler.SlotTravel
public import PeriodicEuler.StripBreaks

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
open Localize Width Width.GridRegular
open LocalFans (pos)
set_option autoImplicit false

namespace Width.GridRegular.SlotSorted

/-- The left cut keeps a hit precisely when it has not passed it.
Reflection swaps both tests, including when the two positions coincide. -/
theorem eligible_inside (w : Bool) (A B : Backward.Cut) (z : ℝ) :
    Eligible (if w then A.x else -B.x) (if w then B.x else -A.x)
      (if w then ¬A.right else B.right) (if w then B.right else ¬A.right)
      (if w then z else -z) ↔ Backward.Inside A B z := by
  have direct : Eligible A.x B.x (¬A.right) B.right z ↔ Backward.Inside A B z := by
    rw [AssignedStrips.inside_iff]
    exact ⟨fun ⟨⟨az,zb⟩,left,right⟩ =>
      ⟨⟨az,fun eq => left eq.symm⟩,⟨zb,fun eq _ => right eq⟩⟩,
      fun ⟨left,right⟩ => ⟨⟨left.1,right.1⟩,fun eq => left.2 eq.symm,fun eq => right.2 eq trivial⟩⟩
  cases w
  · rw [← direct]
    simp only [Bool.false_eq_true,ite_false,Eligible,mem_Icc,neg_le_neg_iff,neg_inj]
    exact and_congr and_comm and_comm
  · exact direct

/-- At width one the ordering of the upper cut against the next lower
cut prevents retaining both copies, independently of the sampled row. -/
theorem physical_bounds (w : Bool) {A B : Backward.Cut} (ab : A.Before B)
    (ba : B.Before A.next) :
    let x := if w then A.x else -B.x
    let y := if w then B.x else -A.x
    let lo := if w then ¬A.right else B.right
    let hi := if w then B.right else ¬A.right
    x ≤ y ∧ y ≤ x+1 ∧ (y = x+1 → ¬ (lo ∧ hi)) := by
  have gap : B.x ≤ A.x+1 := ba.1
  have seam (eq : B.x = A.x+1) (keep : B.right) : A.right := ba.2 eq keep
  cases w
  · exact ⟨neg_le_neg ab.1,show -A.x ≤ -B.x+1 by linarith only [gap],
      fun (eq : -A.x = -B.x+1) both => both.2 (seam (by linarith only [eq]) both.1)⟩
  · exact ⟨ab.1,gap,fun eq both => both.1 (seam eq both.2)⟩

end Width.GridRegular.SlotSorted

/-- Projecting a tie to the circle fixes the label. The equality on the
cover then fixes the integer translate. -/
theorem LocalFans.lift_injective {r : RunInput.Row}
    (distinct : Function.Injective (fun i => ((r.front i).x : Circle))) :
    Function.Injective (fun q => pos r q 0) := by
  have period : Function.Periodic (fun x : ℝ => (x : Circle)) 1 := AddCircle.coe_add_period 1
  have shift (k : ℤ) : Function.Periodic (fun x : ℝ => (x : Circle)) (k : ℝ) := by
    simpa only [mul_one] using period.int_mul k
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  simp only [pos,mul_zero,add_zero] at eq
  have same : i = k := distinct (((shift j) _).symm.trans
    ((congrArg (fun x : ℝ => (x : Circle)) eq).trans ((shift l) _)))
  subst k
  exact Prod.ext rfl (Int.cast_injective (add_left_cancel eq))

namespace UnitRuns.Full.EndPoint

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.EndPoint n e} {w : Bool} {x₀ x₁ : ℝ} {E : Set ℝ}

/-- A choice retains the sample enumeration and the split membership
test, as well as the physical slot and its two oriented boundaries. -/
structure SlotChoice (a : p.Partition w x₀ x₁ E) (i : ℕ) (τ V W : ℝ) where
  lo : Prop
  hi : Prop
  d : SlotSorted (h.run n) τ (h.rows n τ)
    (if w then p.curve w τ x₀ else -p.curve w τ x₁)
    (if w then p.curve w τ x₁ else -p.curve w τ x₀)
    (if w then V else -W) (if w then W else -V) lo hi
  eligible : ∀ z, SlotSorted.Eligible
    (if w then p.curve w τ x₀ else -p.curve w τ x₁)
    (if w then p.curve w τ x₁ else -p.curve w τ x₀)
    lo hi (if w then z else -z) ↔
      Backward.Inside (PeriodicLift.split (p.division.slabs w) (e-τ) (AssignedStrips.lo x₀))
        (PeriodicLift.split (p.division.slabs w) (e-τ) (AssignedStrips.lo x₁)) z
  slot : Slot (h.slabPath n) w d.p (a.grid.cut i) (a.grid.cut (i+1))
  ends : ∀ u ∈ Icc (a.grid.cut i) (a.grid.cut (i+1)),
    let f := orient base w d.p
    p.curve w u x₀ = f.pos u 0 ∧ p.curve w u x₁ = f.pos u (f.n+1)

/-- An actual row lift belongs to the oriented strip exactly when it
occurs at a unique index of this physical subflight. -/
theorem SlotChoice.inside_iff {a : p.Partition w x₀ x₁ E} {i : ℕ} {τ V W : ℝ}
    (c : SlotChoice a i τ V W) (q : LocalFans.Lift (h.rows n τ)) :
    Backward.Inside (PeriodicLift.split (p.division.slabs w) (e-τ) (AssignedStrips.lo x₀))
      (PeriodicLift.split (p.division.slabs w) (e-τ) (AssignedStrips.lo x₁))
      (if w then pos _ q 0 else -pos _ q 0) ↔ ∃! j, c.d.e j = q := by
  rw [← c.eligible,← c.d.exactly_once]
  have cancel (z : ℝ) : (if w then (if w then z else -z) else -(if w then z else -z)) = z := by
    cases w <;> simp
  rw [cancel]

theorem SlotChoice.oriented_ends {f : Subflight} {u x y : ℝ}
    (ends : f.pos u 0 = (if w then x else -y) ∧ f.pos u (f.n+1) = (if w then y else -x)) :
    let g := orient base w f
    x = g.pos u 0 ∧ y = g.pos u (g.n+1) := by
  cases w
  · change x = (f.reflect base).pos u 0 ∧ y = (f.reflect base).pos u (f.n+1)
    rw [Subflight.reflect_pos,Subflight.reflect_pos,Nat.sub_zero,Nat.sub_self,ends.1,ends.2]
    simp
  · exact ⟨ends.1.symm,ends.2.symm⟩

/-- Use the two affine descriptions on the closed slot, as supplied by
`Partition.affine`. The row tests are in physical coordinates, indexed
by the original terminal ends. The interior sample ensures positive duration. -/
def Partition.chooseSlot (a : p.Partition w x₀ x₁ E) (hs : FiniteStrips.Short (x₀,x₁))
    {i : ℕ} (hi : i < a.grid.size) (order : p.StripOrder w x₀ x₁ (a.grid.cell i))
    {τ : ℝ} (hτ : τ ∈ a.grid.cell i) {c₀ V c₁ W : ℝ}
    (line₀ : EqOn (fun u => p.curve w u x₀) (fun u => c₀ + V*u)
      (Icc (a.grid.cut i) (a.grid.cut (i+1))))
    (line₁ : EqOn (fun u => p.curve w u x₁) (fun u => c₁ + W*u)
      (Icc (a.grid.cut i) (a.grid.cut (i+1))))
    (test₀ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ x₀ else -p.curve w τ x₀) (if w then V else -V))
    (test₁ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ x₁ else -p.curve w τ x₁) (if w then W else -W)) :
    SlotChoice a i τ V W := by
  let A := PeriodicLift.split (p.division.slabs w) (e-τ) (AssignedStrips.lo x₀)
  let B := PeriodicLift.split (p.division.slabs w) (e-τ) (AssignedStrips.lo x₁)
  have cuts : A.Before B ∧ B.Before A.next := by
    have ord := PeriodicLift.strip (p.division.lifted w) (e-τ)
      (p := AssignedStrips.lo x₀) (q := AssignedStrips.lo x₁)
      ⟨hs.1,fun _ => id⟩ ⟨hs.2,fun _ => id⟩
    exact ⟨ord.1,ord.2.1⟩
  have ax : p.curve w τ x₀ = A.x := by simp only [curve,PeriodicLift.curve,sub_zero,zero_add,A]
  have bx : p.curve w τ x₁ = B.x := by simp only [curve,PeriodicLift.curve,sub_zero,zero_add,B]
  let x := if w then p.curve w τ x₀ else -p.curve w τ x₁
  let y := if w then p.curve w τ x₁ else -p.curve w τ x₀
  let lo := if w then ¬A.right else B.right
  let up := if w then B.right else ¬A.right
  have bounds : x ≤ y ∧ y ≤ x+1 ∧ (y = x+1 → ¬ (lo ∧ up)) := by
    dsimp only [x,y]
    rw [ax,bx]
    exact SlotSorted.physical_bounds w cuts.1 cuts.2
  have time := h.slabPath_ordinary n (a.ordinary hi hτ)
  have ord := (h.slabPath n).gaps τ time.1 time.2
  have gaps : LocalFans.InGaps (h.rows n τ) 0 ((h.run n).profile τ) := by
    simpa only [add_zero] using ord.states.self_of_nhds
  have distinct := LocalFans.lift_injective ((h.slabPath n).distinct time.1 time.2)
  let d := SlotSorted.build (if w then V else -W) (if w then W else -V) lo up
    distinct gaps bounds.1 bounds.2.1 (fun eq _ _ => bounds.2.2 eq)
  have ends (u) (hu : u ∈ Icc (a.grid.cut i) (a.grid.cut (i+1))) :
      d.p.pos u 0 = (if w then p.curve w u x₀ else -p.curve w u x₁) ∧
      d.p.pos u (d.p.n+1) = (if w then p.curve w u x₁ else -p.curve w u x₀) := by
    rw [d.lo_at,d.hi_at]
    have sample := Ioo_subset_Icc_self hτ
    dsimp only [x,y]
    rw [show p.curve w τ x₀ = c₀ + V*τ from line₀ sample,
      show p.curve w τ x₁ = c₁ + W*τ from line₁ sample,
      show p.curve w u x₀ = c₀ + V*u from line₀ hu,
      show p.curve w u x₁ = c₁ + W*u from line₁ hu]
    cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> ring
  refine ⟨lo,up,d,?_,?_,fun u hu => SlotChoice.oriented_ends (ends u hu)⟩
  · intro z
    rw [ax,bx]
    exact SlotSorted.eligible_inside w A B z
  · -- Keep the original parameters of the extracted slot proof.
    revert line₀ line₁ cuts ax bx
    refine id ?_
    intro _ _ _ _ _
    have physical {r : RunInput.Row} {f : Profile} {b : Bool} {x y v u : ℝ}
        (first : RowEnd G r b f (if b then x else -x) (if b then v else -v))
        (second : RowEnd G r b f (if b then y else -y) (if b then u else -u)) :
        RowEnd G r b f (if b then x else -y) (if b then v else -u) := by
      cases b
      · exact second
      · exact first
    exact a.slot_of_sorted hi order hτ d ends hs.1
      (d.lo_end ord bounds.1 (physical test₀ test₁))
      (d.hi_end ord bounds.1 (physical test₁ test₀))

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
