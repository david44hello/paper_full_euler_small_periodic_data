-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SelectedPairs

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
set_option autoImplicit false

namespace SelectedFrames
open JointChoice UnitRuns
open FiniteStrips (Ends Short Layout)
open WindowAssembly (Matches sample sample_same sample_matches)
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k B : ℝ} {n : ℕ} {h : Full s U t b k}
    {p : h.EndPoint n e} {z : Bool} {good : ℝ → Prop}

/-- Sampling on the selected physical mesh, in the requested
orientation. The dense budget uses the actual, potentially smaller
mesh size, without rounding it up to the comparison tolerance. -/
def launchSample (h : Full s U t b k) (n : ℕ) (z : Bool) {ε : ℝ} (eq : ε = h.mesh.η n) :
    LongBudget.Sample ε :=
  eq.symm ▸ sample z h.mesh (h.mesh.meshFans n)

theorem launchSample_spec (h : Full s U t b k) (n : ℕ) (z : Bool) {ε : ℝ}
    (eq : ε = h.mesh.η n) :
    let r := launchSample h n z eq
    r.exact.waves = (m.F.W U t).orient z ∧
    r.coeff * r.control.size = h.mesh.coeff * h.mesh.W.size ∧
    Matches z h.mesh n r := by
  subst ε
  refine ⟨sample_same z h.mesh (h.mesh.meshFans n),?_,sample_matches z h.mesh (h.mesh.meshFans n)⟩
  cases z
  · rfl
  change h.mesh.coeff * WaveMass.size (h.mesh.W.map Neg.neg) = _
  rw [WaveMass.size_map_neg]

/-- Costs of a single disjoint layout. The ordinary initial and
terminal traces, weights, mesh scale and source coefficient are
calculated from the run separately. -/
structure Columns (ready : (plan s).Ready B b k) (r : Reading p (!z) good) where
  ι : Type
  labels : Type
  run : Dense.Run ι
  same : run.toScale = (plan s).scale ready.threshold ready.dense (h.accuracy n)
  test : Tests (plan s) b k labels run (m.F.sounds (h.mesh.sample n)).waves
  sections : ∀ I, run.Eligible I → Nonempty (LongBudget.Sections run
    (launchSample h n z (congrArg Dense.Scale.ε same)) (run.initial I))
  initial : r.run = r.run.withSampling h.mesh n (h.mesh.η n) (!z)
  columns : ∀ {β : Type} (K : Finset β), K.Nonempty → ∀ q : β → Decay.Piece,
    Layout (fun j : K => q j.val) → (∀ j ∈ K, Short (q j) ∧ Ends good (q j)) →
    Nonempty (ForwardPartition.Columns run
      (launchSample h n z (congrArg Dense.Scale.ε same)) r.run t e K q)

namespace Columns
variable {ready : (plan s).Ready B b k} {r : Reading p (!z) good} (a : Columns ready r)

def observed := launchSample h n z (congrArg Dense.Scale.ε a.same)

theorem properties :
    a.observed.exact.waves = (m.F.W U t).orient z ∧
      a.observed.coeff * a.observed.control.size = h.mesh.coeff * h.mesh.W.size ∧
      Matches z h.mesh n a.observed :=
  launchSample_spec _ _ _ _

theorem net (I : Decay.Piece) (hi : Short I) (clear : Ends (· ∉ r.run.sample) I) :
    (r.run.data I).net = LongBudget.wave a.observed.sampled (!z) (ForwardPartition.carrier I) := by
  have data : (r.run.data I).net =
      Sound.SliceLink.wave (!z) (m.F.sounds (h.mesh.sample n)) (Sound.SliceLink.arc (!z) I) := by
    refine (congrArg (fun R : FiniteStrips.Run => (R.data I).net) a.initial).trans ?_
    change (StripSampling.data (h.mesh.initialStage n (h.mesh.η n)) (!z) I).net = _
    rw [StripSampling.data_eq h.mesh n (h.mesh.grid n).grid.positive _ hi,
      (h.mesh.sampled n).sounds_eq]
    rfl
  rw [data,a.properties.2.2.sampled]
  apply WindowAssembly.carrier_net (h.mesh.sampled n) z hi
  have zero (x : ℝ) (hx : x ∉ r.run.sample) (hz : z = false) :
      (stripMeasure z (h.mesh.sampled n).acoustic).totalVariation {MeshLink.proj x} = 0 := by
    have support := (h.mesh.signed n).w.supported
    subst z
    refine measure_mono_null (singleton_subset_iff.mpr ?_) support
    intro bad
    apply hx
    rw [a.initial]
    exact bad
  exact fun hz => ⟨zero _ clear.1 hz,zero _ clear.2 hz⟩

include a in
theorem read {T : Sound.Tracking} (ends : T.good t e = good)
    (run : T.run t e (h.tolerance n) = r.run)
    (Y : ℝ) :
    let W : LongWindow.Window := ⟨m.F.W U,B,b,k,Y,0⟩
    ∃ row : ForwardPartition.Reading (W.orient z) ((plan s).long B)
        (T.pair s.coeff b k t e) 0 (h.tolerance n),
      row.sample.coeff * row.sample.control.size ≤ h.mesh.coeff * h.mesh.W.size ∧
      Nonempty (row.Initial (WindowAssembly.signed m.F (U t) z)) := by
  intro W
  have te := (h.slabPath_ordinary n p.ordinary).1
  have bound (v : ℝ) (hv : v ∈ Icc t e) (x : ℝ) : 1 ≤ (T.run t e (h.tolerance n)).weight v x := by
    rw [run,r.weight v hv]
    exact (h.runWeight_bounds (!z) n ⟨hv.1,hv.2.trans te.2.le⟩ x).1
  let X := T.pair s.coeff b k t e
  have step : t ≤ e := te.1.le
  let row : ForwardPartition.Reading (W.orient z) ((plan s).long B) X 0 (h.tolerance n) := {
    ι := a.ι
    ℓ := a.labels
    u := a.run
    windows := ready.windows a.same a.test.window a.test.account a.test.place a.test.bounds a.test.pool
    sample := a.observed
    sections := a.sections
    scale := (plan s).longScale a.same
    threshold := congrArg Dense.Scale.B a.same
    same := a.properties.1
    mesh := (show a.run.ε = h.mesh.η n from congrArg Dense.Scale.ε a.same).le.trans
      (h.mesh_lt_tolerance n).le
    weight₀ := bound t (left_mem_Icc.mpr step)
    weight₁ := bound e (right_mem_Icc.mpr step)
    regular := by
      change ∀ I, Sound.eligible X 0 I → Sound.RegularStrip (T.run t e (h.tolerance n)) I t e
      rw [run]
      exact (r.frame T ends).fields.2.2
    read := by
      intro β K ne q layout valid
      change Nonempty (ForwardPartition.Columns a.run a.observed (T.run t e (h.tolerance n)) t e K q)
      rw [run]
      exact a.columns K ne q layout fun j hj => by rw [← ends]; exact valid j hj }
  refine ⟨row,a.properties.2.1.le,⟨⟨!z,?_,?_⟩⟩⟩
  · exact a.properties.2.2.exact.trans (WindowAssembly.signed_eq h.mesh.exact z).symm
  intro I hi clear
  change Ends (· ∉ (T.run t e (h.tolerance n)).sample) I at clear
  change ((T.run t e (h.tolerance n)).data I).net =
    LongBudget.wave a.observed.sampled (!z) (ForwardPartition.carrier I)
  rw [run] at clear ⊢
  exact a.net I hi clear

end Columns
end SelectedFrames

end PeriodicEuler
end
end
