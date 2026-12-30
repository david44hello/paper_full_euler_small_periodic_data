-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortLabel
public import PeriodicEuler.PoolExtract

@[expose] public section
noncomputable section
namespace PeriodicEuler
open Localize JointChoice
open Decay (Piece)
open FiniteStrips (Short Ends)
set_option autoImplicit false

namespace UnitRuns.Full.Observation

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ}
    {h : Full s U t b k} {ready : (plan s).ShortReady B b k}

/-- The interval labels of an observation carry its strip readings.
A separated family uses the observation's survey and both sampling charts. -/
theorem interval_tags (o : h.Observation ready n) :
    Nonempty (o.p.IntervalTags (ShortLabel.run h ready n)) := by
  let tag (w : Bool) : Piece ↪ h.ShortLabel ready n :=
    ⟨ShortLabel.interval o w, by intro I J eq; cases eq; rfl⟩
  have read (w : Bool) (I : Piece) (hi : Short I ∧ Ends (h.offFronts o.e w) I) :
      let a := ShortLabel.entry h ready n (.interval o w I)
      a.d = I.2-I.1 ∧ a.D = o.p.stripWidth w I ∧
        a.V = o.p.initialAmount w I ∧ a.S = o.p.stripSource w I := by
    simp only [ShortLabel.entry, dite_eq_left hi, eq_self, and_self]
  refine ⟨⟨tag, ?_, fun w I hs he => (read w I ⟨hs,he⟩).1,
    fun w I hs he => (read w I ⟨hs,he⟩).2.1,
    fun w I hs he => (read w I ⟨hs,he⟩).2.2.1,
    fun w I hs he => (read w I ⟨hs,he⟩).2.2.2⟩⟩
  intro w K valid apart
  change ShortLabel.Joint h ready n (K.map (tag w))
  obtain ⟨survey, sections⟩ := o.interval_data w (tag w) (ShortLabel.readings h ready n)
    rfl K valid apart (fun I hi => (read w I (valid I hi)).2.1)
      (fun I hi => (read w I (valid I hi)).2.2.1)
      (fun I hi => (read w I (valid I hi)).2.2.2)
  exact ⟨⟨o, survey⟩, sections⟩

end UnitRuns.Full.Observation
end PeriodicEuler
end
end
