-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutClock

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace UnitRuns.Full.CutPair
open Localize Crossings
open InitialBoundary (orient)
set_option autoImplicit false

/-- Changing representatives reindexes the integer translates. Reflection
reverses the list, and the entries omitted by signedFronts have zero mass. -/
private theorem slot_roster_sum (a b : Backward.Cut) (w : Bool) (r : RunInput.Row)
    {l : List Front}
    (same : Same l (if w then r.signedFronts w else mirrorFronts (r.signedFronts w))) :
    (l.map fun f => if ∃ k : ℤ, Backward.Inside a b (f.x + k) then |f.σ| else 0).sum =
      ∑ j : Fin r.m, if ∃ k : ℤ, Backward.Inside a b (orient w (r.front j).x + k)
        then |r.weight w j| else 0 := by
  let hit (x : ℝ) := ∃ k : ℤ, Backward.Inside a b (x + k)
  have fract (x : ℝ) : hit (Int.fract x) ↔ hit x := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-⌊x⌋ + k, ?_⟩
      rw [Int.cast_add, Int.cast_neg, ← add_assoc, ← sub_eq_add_neg, ← Int.fract]
      exact hk
    rintro ⟨k, hk⟩
    exact ⟨⌊x⌋ + k, by rw [Int.cast_add, ← add_assoc, Int.fract_add_floor]; exact hk⟩
  let term (f : Front) := if hit f.x then |f.σ| else 0
  have eq := (List.Perm.map term same).sum_eq
  simp only [List.map_map, Function.comp_def, term, Front.rep, fract] at eq
  let g (f : Front) := if hit (orient w f.x) then |f.σ| else 0
  have oriented (s : List Front) :
      ((if w then s else mirrorFronts s).map term).sum = (s.map g).sum := by
    cases w
    · simp only [Bool.false_eq_true, ite_false, mirrorFronts, List.map_reverse, List.map_map]
      exact (List.reverse_perm _).sum_eq
    rfl
  refine eq.trans ((oriented _).trans ?_)
  have zero (f : Front) : (if f.σ ≠ 0 then g f else 0) = g f := by
    by_cases hf : f.σ = 0
    · simp [g, hf]
    exact ite_eq_left hf
  let row := List.ofFn fun j => (⟨(r.front j).x, r.weight w j⟩ : Front)
  have sum := List.sum_map_ite (fun f : Front => f.σ ≠ 0) g (fun _ => 0) row
  simpa only [zero, List.sum_map_zero, add_zero, row, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, RunInput.Row.signedFronts] using sum.symm

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}

/-- In an open cell, the mass of the selected live names is the principal
front mass between the two transported cuts. -/
theorem slotPrincipal (p : h.CutPair n e) (w : Bool) (I : Piece) (keep : ℕ → Prop)
    (i : Fin p.division.grid.size) {v : ℝ} (hv : v-t ∈ p.division.grid.cell i)
    (hkeep : ∀ f ∈ p.division.middleSegments w i,
      keep ((p.division.strandBook t w p.ordinary).name f) ↔
        ∃ k : ℤ, Backward.Inside (p.split w v I.1) (p.split w v I.2)
          (f.f.pos (p.division.grid.cut (i.val+1) - (v-t)) + k)) :
    UnitInteractions.mass
      ((((p.division.strandBook t w p.ordinary).live ((h.run n).stage v).val).filter keep).val.map
        (p.division.strandBook t w p.ordinary).strength) =
      ∑ j : Fin (h.rows n v).m,
        if ∃ k : ℤ, Backward.Inside (p.split w v I.1) (p.split w v I.2)
          (orient w ((h.rows n v).front j).x + k)
        then |(h.rows n v).weight w j| else 0 := by
  have same := p.division.middle_roster w i t fans hv
  have roster (r : RunInput.Row) :
      Cycle.Driver.End.rosterAt r (PassageWindow.family w) = r.signedFronts w := by
    cases w <;> rfl
  dsimp only at same
  rw [add_sub_cancel, roster] at same
  refine Eq.trans ?_ (slot_roster_sum (p.split w v I.1) (p.split w v I.2) w (h.rows n v) same)
  have live := p.division.middle_live t w p.ordinary i hv
  rw [show t+(v-t) = v from add_sub_cancel _ _] at live
  rw [UnitInteractions.mass, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
    Finset.sum_filter, Finset.sum_eq_multiset_sum, live, Multiset.map_map,
    Cycle.Driver.End.Division.middleRoster, List.map_map, ← Multiset.sum_coe,
    ← Multiset.map_coe, Multiset.coe_toList]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro f hf
  dsimp only [Function.comp_apply]
  rw [(p.division.strandBook t w p.ordinary).strength_name]
  exact if_congr (hkeep f hf) rfl rfl

end UnitRuns.Full.CutPair
end PeriodicEuler
end
end
