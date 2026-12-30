-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.InitialBoundary
public import PeriodicEuler.PeriodicLift

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

set_option autoImplicit false

open Decay (Piece)

namespace FiniteStrips.Run

/-- Use the launch representative of each label for the copy test.
The offset is fixed before choosing either terminal point or the copy. -/
def withOffsets (R : Run) (offset : ℕ → ℤ) : Run :=
  { R with right := fun t j y => R.right t j (y + offset j) }

@[simp] theorem withOffsets_zero (R : Run) : R.withOffsets (fun _ => 0) = R := by
  simp [withOffsets]

/-- Launch copy k is copy k - offset j in the original numbering. -/
theorem withOffsets_copy (R : Run) (offset : ℕ → ℤ) (t : ℝ) (j : ℕ) (x : ℝ) (k : ℤ) :
    (R.withOffsets offset).right t j (x - k) ↔ R.right t j (x - ↑(k - offset j)) := by
  simp only [withOffsets, Int.cast_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub]

/-- Translating both tests by the same integer preserves the observed
labels for every strip, even when the two cuts agree modulo one. -/
@[simp] theorem fronts_withOffsets (R : Run) (offset : ℕ → ℤ) (I : Piece) (t : ℝ) :
    (R.withOffsets offset).fronts I t = R.fronts I t := by
  ext j
  change PeriodicLift.keep ((R.withOffsets offset).right t j) I ↔
    PeriodicLift.keep (R.right t j) I
  apply PeriodicLift.keep_reindex (z := -offset j)
  intro y
  rw [Int.cast_neg, sub_neg_eq_add]
  rfl

end FiniteStrips.Run

open FiniteStrips (Run Short Ends Clear Upper Model Lift Bounds Local)

namespace PeriodicLift

/-- Canonicalization adds index to the anchor position. Adding the same
integer to the terminal argument recovers the original side test. -/
theorem canonical_index (ds : List Backward.Slab) (a : ℝ) (A : Anchor) (y : ℝ) :
    canonical ds a A (y + index ds A) ↔ side ds a A y := by
  rw [canonical, side_add, add_sub_cancel_right]

/-- Freeze the indices of the launch row at t. The run supplied by the
frame continues to use the canonical representatives. -/
theorem right_withOffsets {R : Run} {ds : List Backward.Slab} {a : ℝ}
    {row : ℝ → ℕ → Anchor} (hr : R.right = right ds a row) (t : ℝ) (j : ℕ) (y : ℝ) :
    (R.withOffsets (fun f => index ds (row t f))).right t j y ↔ side ds a (row t j) y := by
  change R.right t j (y + index ds (row t j)) ↔ _
  rw [hr]
  exact canonical_index _ _ _ _

end PeriodicLift

namespace InitialBoundary

open LaunchSpeeds (Front Initial Launch)
open StripSampling (data defect)
open Sound.SliceLink (arc)

/-- Only the split at launch uses the chosen lifts. The observed section
is read on the original run, with one integer for each occurrence label. -/
structure IndexedIncidence (w : Bool) (s : List Front) (V : ℕ → ℝ) (R : Run)
    (t : ℝ) (good : ℝ → Prop) where
  label : Fin s.length → ℕ
  distinct : Function.Injective label
  offset : ℕ → ℤ
  endpoint : ∀ x, good x → Endpoint w s V (R.withOffsets offset) t x label
  observed : ∀ I, Short I → Ends good I →
    R.waves I t = readout w s (fun j => label j ∈ R.fronts I t)

variable {w : Bool} {s : List Front} {V : ℕ → ℝ} {R : Run} {t : ℝ} {good : ℝ → Prop}

/-- An incidence already using the launch lifts needs no translation. -/
def Incidence.indexed (h : Incidence w s V R t good) : IndexedIncidence w s V R t good where
  label := h.label
  distinct := h.distinct
  offset := fun _ => 0
  endpoint := by rw [FiniteStrips.Run.withOffsets_zero]; exact h.endpoint
  observed := h.observed

namespace IndexedIncidence

/-- For a frame's canonical right field it suffices to check the endpoint
on the unnormalized row of launch anchors. No constraint on the seam is
needed and the readout is still the one observed on R. -/
def ofCanonical {ds : List Backward.Slab} {a : ℝ} {row : ℝ → ℕ → PeriodicLift.Anchor}
    (hr : R.right = PeriodicLift.right ds a row)
    (label : Fin s.length → ℕ) (distinct : Function.Injective label)
    (endpoint : ∀ x, good x → Endpoint w s V
      { R with right := fun u j => PeriodicLift.side ds a (row u j) } t x label)
    (observed : ∀ I, Short I → Ends good I →
      R.waves I t = readout w s (fun j => label j ∈ R.fronts I t)) :
    IndexedIncidence w s V R t good where
  label := label
  distinct := distinct
  offset := fun j => PeriodicLift.index ds (row t j)
  endpoint := by
    intro x hx
    obtain ⟨cut, split, shock⟩ := endpoint x hx
    refine ⟨cut, ⟨split.positive, ?_⟩, shock⟩
    intro j k
    exact (PeriodicLift.right_withOffsets hr t (label j) (x - k)).trans (split.side j k)
  observed := observed

/-- Reindex the two ends together to apply the original incidence lemmas. -/
def incidence (h : IndexedIncidence w s V R t good) :
    Incidence w s V (R.withOffsets h.offset) t good where
  label := h.label
  distinct := h.distinct
  endpoint := h.endpoint
  observed := by
    intro I hI hg
    rw [FiniteStrips.Run.fronts_withOffsets]
    exact h.observed I hI hg

variable {G : Gas} {b : State} {u : Profile} {m : GasSolver G b}
  {p : Sampling.Plan m.F u} {n : ℕ} {ε radius J c δ d : ℝ} {I : Piece}

theorem fronts_iff (h : IndexedIncidence w s V R t good)
    (row : Initial m p n ε radius s) (launch : Launch G s J c δ V)
    (hg : Ends good I) (marked : sites w s ⊆ R.jump)
    (hd : 0 < d) (hc : Ends (Clear R.jump d) (R.slice I t))
    (j : Fin s.length) (he : ¬ Exceptional w (R.slice I t) (s.get j)) :
    h.label j ∈ R.fronts I t ↔
      ((s.get j).x : Circle) ∈ arc w (FiniteStrips.shift d (R.slice I t)) := by
  rw [← FiniteStrips.Run.fronts_withOffsets R h.offset]
  exact InitialBoundary.fronts_iff row launch ⟨h.endpoint _ hg.1, h.endpoint _ hg.2⟩
    marked hd hc j he

theorem boundary (h : IndexedIncidence w s V R t good)
    (row : Initial m p n ε radius s) (launch : Launch G s J c δ V)
    (marked : sites w s ⊆ R.jump) (I : Piece) (hI : Short I) (hg : Ends good I)
    (d : ℝ) (hd : 0 < d) :
    let y := R.slice I t
    Ends (Clear R.jump d) y →
    Upper (R.waves I t) (data (p.initialStage n ε) w (FiniteStrips.shift d y))
      (defect (p.initialStage n ε) w y.1 + defect (p.initialStage n ε) w y.2) :=
  h.incidence.boundary row launch marked I hI hg d hd

theorem extreme_eq (h : IndexedIncidence w s V R t good)
    (row : Initial m p n ε radius s) (lift : Lift (R.curve t))
    (marked : sites w s ⊆ R.jump) (hg : Ends good I)
    (size : I.2 = I.1 ∨ I.2 = I.1 + 1) (hd : 0 < d)
    (hc : Ends (Clear R.jump d) (R.slice I t)) :
    R.waves I t = data (p.initialStage n ε) w (FiniteStrips.shift d (R.slice I t)) :=
  h.incidence.extreme_eq row lift marked hg size hd hc

/-- Assemble the local fields on the original run. In particular the
side monotonicity supplied by the frame is used without reindexing. -/
theorem toLocal {X : Model} {i : ℕ} {e : ℝ}
    (h : IndexedIncidence w s V R (X.T i) (X.good (i+1)))
    (row : Initial m p n ε radius s) (launch : Launch G s J c δ V)
    (marked : sites w s ⊆ R.jump) (cover : R.jump ⊆ StripSampling.sampleSet p n w)
    (fields : StripSampling.Fields X i e (R.withSampling p n ε w))
    (order : ∀ t, Lift (R.curve t))
    (side : ∀ t j, Antitone (R.right t j))
    (terminal : ∀ x, X.good (i+1) x → R.curve (X.T (i+1)) x = x)
    (bounded : ∀ x, |R.weight (X.T i) x| ≤ X.W)
    (integrable : ∀ x y, IntervalIntegrable (R.weight (X.T i)) volume x y)
    (bounded_end : ∀ x, R.weight (X.T (i+1)) x ≤ X.W)
    (estimates : ∀ I, Short I → Ends (X.good (i+1)) I → Bounds X i R I e)
    (cost : ∀ I, Short I → Ends (X.good (i+1)) I →
      0 ≤ R.source I ∧ 0 ≤ (R.waves I (X.T i)).V ∧ 0 ≤ (R.waves I (X.T (i+1))).V) :
    Local X i e (R.withSampling p n ε w) := by
  refine fields.toLocal order side terminal bounded integrable bounded_end ?_ cost
    (sample_gap cover) (fun _ => h.boundary row launch marked)
  intro I hI hg
  obtain ⟨a,b,c,d,f⟩ := estimates I hI hg
  exact ⟨a,b,c,d,f⟩

end IndexedIncidence
end InitialBoundary
end PeriodicEuler
end
end
