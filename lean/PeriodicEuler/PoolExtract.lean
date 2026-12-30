-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolWidth
public import PeriodicEuler.IntervalShares
public import PeriodicEuler.IntervalSurvey

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice
open Decay (Piece)
open FiniteStrips (Short Ends Apart)
set_option autoImplicit false

namespace UnitRuns.Full.Observation

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ}
    {h : Full s U t b k} {ready : (plan s).ShortReady B b k}

/-- A disjoint family of interval strips gives a survey up to the observation
count and initial sections in either sampling chart. Only the labels in the
mapped family need to agree with the physical readings. -/
theorem interval_data (o : h.Observation ready n) (w : Bool) {ι : Type}
    (e : Piece ↪ ι) (v : Dense.Run ι) (eq : v.ε = h.mesh.η n) (K : Finset Piece)
    (valid : ∀ I ∈ K, Short I ∧ Ends (h.offFronts o.e w) I)
    (apart : (K : Set Piece).Pairwise Apart)
    (width : ∀ I ∈ K, v.D (e I) = o.p.stripWidth w I)
    (initial : ∀ I ∈ K, v.V (e I) = o.p.initialAmount w I)
    (source : ∀ I ∈ K, v.S (e I) = o.p.stripSource w I) :
    Nonempty (SourceSplit.Survey (h.scene n) o.frame.n s.chart.cMin v (K.map e)) ∧
      ∀ flip, Nonempty (LongBudget.Sections v (SelectedFrames.launchSample h n flip eq)
        (K.map e)) := by
  let q : ι → Piece := Function.extend e id (fun _ => (0,0))
  have read (I : Piece) : q (e I) = I := e.injective.extend_apply _ _ I
  have relabel (P : ι → Piece → Prop) (hp : ∀ I ∈ K, P (e I) I) :
      ∀ j ∈ K.map e, P j (q j) := by
    intro j hj
    obtain ⟨I, hI, rfl⟩ := Finset.mem_map.mp hj
    rw [read]
    exact hp I hI
  have short := relabel (fun _ I => Short I) (fun I hI => (valid I hI).1)
  have ends := relabel (fun _ I => Ends (h.offFronts o.e w) I) (fun I hI => (valid I hI).2)
  have sep : (K.map e : Set ι).Pairwise fun i j => Apart (q i) (q j) := by
    intro i hi j hj ne
    obtain ⟨I, hI, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_map.mp hj
    rw [read, read]
    exact apart hI hJ (fun he => ne (congrArg e he))
  have D := relabel (fun j I => v.D j = o.p.stripWidth w I) width
  have V := relabel (fun j I => v.V j = o.p.initialAmount w I) initial
  have S := relabel (fun j I => v.S j = o.p.stripSource w I) source
  constructor
  · rw [o.count, ← h.slabPeriod_n n o.e w]
    exact ⟨o.p.intervalSurvey w ready o.near v (K.map e) q short ends sep D S⟩
  exact fun flip => o.p.intervalShares w v (K.map e) q short ends sep V D flip eq

end UnitRuns.Full.Observation
end PeriodicEuler
end
end
