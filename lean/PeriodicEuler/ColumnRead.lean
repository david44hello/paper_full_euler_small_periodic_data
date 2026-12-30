-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ColumnWidth
public import PeriodicEuler.ColumnInitial
public import PeriodicEuler.ColumnTerminal

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open FiniteStrips (Run Short Ends)
open PeriodicLift (Anchor Link Sites)
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {R : Run}

open Decay (Piece)
open FiniteStrips (Layout Apart)
open SelectedFrames (launchSample)
open JointChoice (plan)

def initialAmount (I : Piece) :=
  UnitInteractions.mass ((p.selected w I 0).val.map (p.strands w).strength)

def stripSource (I : Piece) := ((p.register w).strip t e I).source (h.slabPeriod n e w).n

def stripWidth (I : Piece) := sSup ((p.baseRun w).D I '' Icc t e)

theorem stripSource_zero (x : ℝ) : p.stripSource w (x,x) = 0 := by
  rw [stripSource,Charge.Strip.source]
  apply Finset.sum_eq_zero
  intro i _
  have empty : ((p.register w).strip t e (x,x)).cut i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨_,_,_,yes,no⟩ := ((p.register w).cut (x,x) j).mp hj
    exact no yes
  rw [Charge.Strip.q,Charge.Vertex.charge_eq_sum _ _
    (((p.register w).strip t e (x,x)).cut_subset i),empty,Finset.sum_empty]

theorem columnPiece_self (w : Bool) (I : Piece) : columnPiece w w I = I := by simp [columnPiece]

theorem columnPiece_back (w f : Bool) (I : Piece) :
    columnPiece w f (columnPiece w f I) = I := by
  by_cases h : w = f <;> simp [columnPiece,h]

theorem columnPiece_length (w f : Bool) (I : Piece) :
    (columnPiece w f I).2 - (columnPiece w f I).1 = I.2-I.1 := by
  unfold columnPiece
  split <;> simp
  ring

theorem columnPiece_apart (w f : Bool) {I J : Piece} (a : Apart I J) :
    Apart (columnPiece w f I) (columnPiece w f J) := by
  unfold columnPiece
  split
  · exact a
  intro z
  have h := a (-z)
  rw [Int.cast_neg] at h
  dsimp
  rcases h with h|h
  · right; linarith
  · left; linarith

variable {ι : Type} {v : Dense.Run ι} {g : ℝ → Prop} {z : Bool} {B : ℝ}

/-- The interval labels required in the shared dense family. All
measurements are fixed by the driver before choosing the tags. -/
structure IntervalTags (p : h.EndPoint n e) (v : Dense.Run ι) where
  tag : Bool → Piece ↪ ι
  apart : ∀ w (K : Finset Piece), (∀ I ∈ K, Short I ∧ Ends (h.offFronts e w) I) →
    (K : Set Piece).Pairwise Apart → v.disjoint (K.map (tag w))
  span : ∀ w I, Short I → Ends (h.offFronts e w) I → v.d (tag w I) = I.2-I.1
  width : ∀ w I, Short I → Ends (h.offFronts e w) I → v.D (tag w I) = p.stripWidth w I
  initial : ∀ w I, Short I → Ends (h.offFronts e w) I → v.V (tag w I) = p.initialAmount w I
  source : ∀ w I, Short I → Ends (h.offFronts e w) I → v.S (tag w I) = p.stripSource w I

namespace IntervalTags
variable {p w} (a : p.IntervalTags v) {β : Type} {K : Finset β} {q : β → Piece}
  (layout : Layout (fun j : K => q j.val))
  (valid : ∀ j ∈ K, Short (q j) ∧ Ends (h.offFronts e w) (q j))

def label (w f : Bool) (q : β → Piece) (j : β) := a.tag f (columnPiece w f (q j))

include layout valid in
theorem separate (f : Bool) (A : Finset β) (sub : A ⊆ K) :
    v.disjoint (A.image (a.label w f q)) := by
  let J := A.image fun j => columnPiece w f (q j)
  have eq : A.image (a.label w f q) = J.map (a.tag f) := by
    rw [Finset.map_eq_image,Finset.image_image]; rfl
  rw [eq]
  apply a.apart
  · intro I hI
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hI
    exact ⟨columnPiece_short _ _ (valid j (sub hj)).1,columnPiece_ends _ _ (valid j (sub hj)).2⟩
  intro I hI J hJ ne
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hJ
  exact columnPiece_apart _ _ (layout.apart (show (⟨j,sub hj⟩ : K) ≠ ⟨l,sub hl⟩ from
    fun e => ne (by rw [show j = l from congrArg Subtype.val e])))

include layout valid in
def terminal (f : Bool) : LongBudget.Terminal v K q := by
  let arc (i : ι) := Function.extend (a.tag f)
    (fun J => LongBudget.interiorArc (columnPiece w f J)) (fun _ => LongBudget.interiorArc (0,0)) i
  refine p.columnTerminal w f valid (a.label w f q) (a.separate layout valid f) arc ?_ ?_ ?_ ?_
  · intro j _
    unfold arc label
    rw [(a.tag f).injective.extend_apply,columnPiece_back]
  · intro j hj
    obtain ⟨hi,hc⟩ := valid j hj
    rw [label,a.span f _ (columnPiece_short _ _ hi) (columnPiece_ends w f hc),
      columnPiece_length,LongBudget.arc_length,LongBudget.right_eq hi]
  · intro j hj
    obtain ⟨hi,hc⟩ := valid j hj
    exact a.initial f _ (columnPiece_short _ _ hi) (columnPiece_ends w f hc)
  intro j hj
  obtain ⟨hi,hc⟩ := valid j hj
  exact a.source f _ (columnPiece_short _ _ hi) (columnPiece_ends w f hc)

include layout valid in
theorem distinct :
    Set.InjOn (a.label w w q) {i | i ∈ K ∧ 0 < v.S (a.label w w q i)} := by
  rintro i ⟨hi,hs⟩ j ⟨hj,_⟩ eq
  simp only [label,columnPiece_self] at eq hs
  have same := (a.tag w).injective eq
  by_contra ne
  have sep := layout.apart (show (⟨i,hi⟩ : K) ≠ ⟨j,hj⟩ from
    fun e => ne (congrArg Subtype.val e)) 0
  change (q i).2 ≤ (q j).1 + (↑(0:ℤ):ℝ) ∨ (q j).2 + (↑(0:ℤ):ℝ) ≤ (q i).1 at sep
  simp only [← same,Int.cast_zero,add_zero,or_self] at sep
  rw [a.source _ _ (valid i hi).1 (valid i hi).2] at hs
  have point : q i = ((q i).1,(q i).1) :=
    Prod.ext rfl (le_antisymm sep (valid i hi).1.1)
  exact hs.ne' ((congrArg (p.stripSource w) point).trans (p.stripSource_zero _ _))

end IntervalTags
end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
