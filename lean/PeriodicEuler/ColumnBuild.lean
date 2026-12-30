-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ColumnRead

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
open SelectedFrames (launchSample Reading Columns)
open JointChoice (plan Tests)
variable {ι : Type} {v : Dense.Run ι} {good : ℝ → Prop} {z : Bool} {B : ℝ}
    {p} (tags : p.IntervalTags v) (clear : ∀ x, good x → p.clear (!z) x)

namespace IntervalTags

include clear tags in
theorem column {β : Type} (K : Finset β) (q : β → Piece) (layout : Layout (fun j : K => q j.val))
    (valid : ∀ j ∈ K, tests good (q j)) (eq : v.ε = h.mesh.η n) :
    Nonempty (ForwardPartition.Columns v (launchSample h n z eq)
      (p.acoustic (!z) good) t e K q) := by
  have ok (j : β) (hj : j ∈ K) : Short (q j) ∧ Ends (h.offFronts e (!z)) (q j) :=
    ⟨(valid j hj).1,(clear _ (valid j hj).2.1).1,(clear _ (valid j hj).2.2).1⟩
  obtain ⟨first,initial⟩ := p.columnInitial_of_eq z clear K q layout valid eq
  let last (f : Bool) := tags.terminal layout ok f
  let r := (p.acousticStrips (!z) good clear).reading clear
  let labels : LongBudget.Labels v K :=
    ⟨tags.label (!z) (!z) q,tags.separate layout ok (!z) K (Finset.Subset.refl _),
      tags.distinct layout ok⟩
  refine ⟨labels,first,last,?_,?_,initial,p.columnTerminal_read (!z) r (fun x hx => (clear x hx).1) valid last (fun _ => rfl)⟩
  · intro j hj
    change v.D (tags.tag (!z) (columnPiece (!z) (!z) (q j))) = _
    rw [columnPiece_self,tags.width (!z) _ (ok j hj).1 (ok j hj).2]
    rfl
  intro j hj
  change _ = v.S (tags.tag (!z) (columnPiece (!z) (!z) (q j)))
  rw [columnPiece_self,tags.source (!z) _ (ok j hj).1 (ok j hj).2]
  rfl

def build (ready : (plan s).Ready B b k) {ℓ : Type}
    (same : v.toScale = (plan s).scale ready.threshold ready.dense (h.accuracy n))
    (test : Tests (plan s) b k ℓ v (m.F.sounds (h.mesh.sample n)).waves)
    (sections : ∀ I, v.Eligible I → Nonempty (LongBudget.Sections v
      (launchSample h n z (congrArg Dense.Scale.ε same)) (v.initial I))) :
    Columns ready ((p.acousticStrips (!z) good clear).reading clear) where
  ι := ι
  labels := ℓ
  run := v
  same := same
  test := test
  sections := sections
  initial := rfl
  columns K _ q layout valid := tags.column clear K q layout valid (congrArg Dense.Scale.ε same)

end IntervalTags
end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
