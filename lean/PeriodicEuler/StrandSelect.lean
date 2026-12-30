-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StartSection

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace StrandSelect
open Crossings PeriodicLift
open InitialBoundary (orient project_iff)
open Sound.SliceLink (project arc)
set_option autoImplicit false

variable (ds : List Backward.Slab) {w : Bool} {I : Decay.Piece} {r : RunInput.Row}

/-- At backward time zero the two lower cuts select a left-closed interval
on the cover. The canonical shift only reindexes the integer witnesses. -/
private theorem keep_project (w : Bool) (x : ℝ) (I : Decay.Piece) :
    keep (canonical ds 0 ⟨0, orient w x⟩) I ↔
      ∃ y ∈ Ico I.1 I.2, project w y = (x : Circle) := by
  rw [canonical_keep, keep]
  simp only [crosses_iff, split_terminal, sub_zero, Backward.Inside, Backward.Cut.passed,
    AssignedStrips.lo, and_false, or_false, not_lt]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, (project_iff w x _).mpr ⟨k, rfl⟩⟩
  rintro ⟨y, hy, eq⟩
  obtain ⟨k, rfl⟩ := (project_iff w x y).mp eq
  exact ⟨k, hy⟩

/-- Reflection exchanges the two half-open conventions. For the direct
orientation the endpoint exclusions allow us to exchange them as well. -/
theorem keep_iff_arc {x : ℝ}
    (clear : ∀ y ∈ ({I.1, I.2} : Set ℝ), project w y ≠ (x : Circle)) :
    keep (canonical ds 0 ⟨0, orient w x⟩) I ↔ (x : Circle) ∈ arc w I := by
  rw [keep_project]
  cases w
  · change (∃ y ∈ Ico I.1 I.2, -(y : Circle) = (x : Circle)) ↔
      (x : Circle) ∈ Acoustic.arc (-I.2) (-I.1)
    constructor
    · rintro ⟨y, hy, eq⟩
      exact ⟨-y, ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩, (AddCircle.coe_neg (1 : ℝ)).trans eq⟩
    rintro ⟨y, hy, eq⟩
    exact ⟨-y, ⟨le_neg.mpr hy.2, neg_lt.mpr hy.1⟩, by rw [AddCircle.coe_neg, neg_neg]; exact eq⟩
  change (∃ y ∈ Ico I.1 I.2, (y : Circle) = (x : Circle)) ↔
    (x : Circle) ∈ Acoustic.arc I.1 I.2
  constructor
  · rintro ⟨y, hy, eq⟩
    refine ⟨y, ⟨hy.1.lt_of_ne ?_, hy.2.le⟩, eq⟩
    rintro rfl
    exact clear I.1 (by simp) eq
  rintro ⟨y, hy, eq⟩
  refine ⟨y, ⟨hy.1.le, hy.2.lt_of_ne ?_⟩, eq⟩
  rintro rfl
  exact clear I.2 (by simp) eq

variable (clear : ∀ i : Fin r.m, ∀ x ∈ ({I.1, I.2} : Set ℝ),
    project w x ≠ ((r.front i).x : Circle))

include clear in
theorem keep_front_iff (i : Fin r.m) :
    keep (canonical ds 0 ⟨0, orient w (r.front i).x⟩) I ↔
      ((r.front i).x : Circle) ∈ arc w I :=
  keep_iff_arc ds (clear i)

private theorem canonical_fract (x : ℝ) :
    canonical ds 0 ⟨0, Int.fract x⟩ = canonical ds 0 ⟨0, x⟩ := by
  simpa only [Anchor.add, Int.fract_add_floor] using
    (canonical_add ds 0 ⟨0, Int.fract x⟩ ⌊x⌋).symm

variable {l : List Front} {a : Bool}
include clear

/-- The family a may be either w or its opposite. Both lists use the
strip orientation w, and reflection preserves the signed strength. -/
theorem selected_sum
    (same : Same l (if w then r.signedFronts a else mirrorFronts (r.signedFronts a)))
    (g : ℝ → ℝ) :
    (l.map fun f => if keep (canonical ds 0 ⟨0, f.x⟩) I then g f.σ else 0).sum =
      ((r.signedFronts a).map fun f => if (f.x : Circle) ∈ arc w I then g f.σ else 0).sum := by
  let term (f : Front) := if keep (canonical ds 0 ⟨0, f.x⟩) I then g f.σ else 0
  have eq := (List.Perm.map term same).sum_eq
  simp only [List.map_map, Function.comp_def, term, Front.rep, canonical_fract] at eq
  have oriented (s : List Front) :
      ((if w then s else mirrorFronts s).map term).sum =
        (s.map fun f => if keep (canonical ds 0 ⟨0, orient w f.x⟩) I then g f.σ else 0).sum := by
    cases w
    · simp only [Bool.false_eq_true, ite_false, mirrorFronts, List.map_reverse, List.map_map]
      exact (List.reverse_perm _).sum_eq
    rfl
  refine eq.trans ((oriented _).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hf).1
  simp only [keep_front_iff ds clear i]

theorem selected_net
    (same : Same l (if w then r.signedFronts a else mirrorFronts (r.signedFronts a))) :
    (l.map fun f => if keep (canonical ds 0 ⟨0, f.x⟩) I then f.σ else 0).sum =
      ((r.signedFronts a).map fun f => if (f.x : Circle) ∈ arc w I then f.σ else 0).sum :=
  selected_sum ds clear same id

theorem selected_mass
    (same : Same l (if w then r.signedFronts a else mirrorFronts (r.signedFronts a))) :
    (l.map fun f => if keep (canonical ds 0 ⟨0, f.x⟩) I then |f.σ| else 0).sum =
      ((r.signedFronts a).map fun f => if (f.x : Circle) ∈ arc w I then |f.σ| else 0).sum :=
  selected_sum ds clear same abs

end StrandSelect
end PeriodicEuler
end
end
