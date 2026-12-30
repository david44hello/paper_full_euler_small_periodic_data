-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SelectedColumns

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open scoped Topology
set_option autoImplicit false

namespace SelectedFrames
open JointChoice UnitRuns
open WindowAssembly (Step ExactAt Ordinary Models)
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k B c Y : ℝ} {z : Bool}

/-- The per-layout construction is required only on a short step.
It uses no time-chain or limiting data. -/
def Windows (s : SoundChoice m fans) : Prop :=
  ∀ {U : Flow} {t e b k B : ℝ} (h : Full s U t b k) (n : ℕ) (p : h.EndPoint n e)
    (ready : (plan s).Ready B b k), e ∈ Ioo t (t+(plan s).θ B) →
    ∀ (z : Bool) (good : ℝ → Prop), (∀ x, good x → p.clear (!z) x) →
      ∃ r : Reading p (!z) good, Nonempty (Columns ready r)

namespace Pair
variable {p : Pair s U m.F b k t e} {ready : (plan s).Ready B b k}
    {T : Sound.Tracking} {sec : ∀ n, p.Section (!z) n}

theorem Agrees.step (h : p.Agrees sec T)
    (cap : WaveBounds p.A p.K b k t) (lt : t < e) (simple : PhysicalTimes.Simple G m.F (U t))
    (cols : ∀ n, Nonempty (Columns ready (sec n))) (Y : ℝ) :
    Step (⟨m.F.W U,B,b,k,Y,0⟩ : LongWindow.Window) ((plan s).long B) s.coeff
      T m.F U z t e := by
  let seq := h.sequence rfl
  refine ⟨ExactAt.of_slice (p.d.exactSlice e p.inside) seq.full (fun I _ _ _ => seq.exact I),
    seq.inputs cap.1 cap.2 lt simple,?_,?_⟩
  · rw [h.mesh]
    rintro _ ⟨j,rfl⟩
    exact ⟨h.frame j⟩
  apply ForwardPartition.Readable.of_bound (le_max_right (p.full.mesh.coeff * p.full.mesh.W.size) 0)
  apply ArcTransfer.eventually_mesh h.mesh.le seq.positive
  refine Eventually.of_forall fun n _ => ?_
  obtain ⟨row,le,initial⟩ := (cols n).some.read h.good (h.drawing n) Y
  exact ⟨row,le.trans (le_max_left _ _),fun _ => initial⟩

end Pair

section Window
variable {P : Parameters} {Ω : Set State} {x : ℝ}
    (q : WindowSlicing G m.F U Ω P x Y) (ready : (plan s).Ready P.B b k)

def admissible (t : ℝ) := t ∈ Icc (0:ℝ) Y ∧ Ordinary q b k t

include ready in
theorem models (windows : Windows s)
    (a : Starts s (shift U x) m.F b k c (admissible (b := b) (k := k) q)) :
    Models q b k ((plan s).θ P.B) ((plan s).long P.B) s.coeff := by
  let ok (t e : ℝ) := a.Valid t e ∧ e ∈ Ioo t (t+(plan s).θ P.B)
  let pairs (t e : ℝ) (h : ok t e) := a.pair t e h.1
  have supply (t e : ℝ) (h : ok t e) (z : Bool) (n : ℕ) :
      ∃ r : (pairs t e h).Section (!z) n, Nonempty (Columns ready r) :=
    windows _ _ _ ready h.2 z _ (fun _ good => good.2 (!z) _)
  let sec (t e : ℝ) (h : ok t e) (w : Bool) (n : ℕ) : (pairs t e h).Section w n :=
    match w with
    | true => (supply t e h false n).choose
    | false => (supply t e h true n).choose
  have cols (t e : ℝ) (h : ok t e) (z : Bool) (n : ℕ) :
      Nonempty (Columns ready (sec t e h (!z) n)) := by
    cases z
    · exact (supply t e h false n).choose_spec
    exact (supply t e h true n).choose_spec
  refine ⟨fun z => tracking pairs sec (!z),Eventually.of_forall fun t ht ord => ?_⟩
  have start : admissible (b := b) (k := k) q t := ⟨ht,ord⟩
  have cap := ord.2.1
  have select := (a.d t start).selected cap.1 cap.2
  filter_upwards [a.available start,select] with e stop pick
  intro _ _ near z
  have inside : e ∈ Icc t (t+1) :=
    ⟨near.1.le,near.2.le.trans (add_le_add_right ((plan s).time ready.threshold).2.1 _)⟩
  have valid : ok t e := ⟨stop inside (pick inside),near⟩
  exact (agrees pairs sec valid (!z)).step cap near.1 ord.1.simple (cols t e valid z) Y

end Window
end SelectedFrames

end PeriodicEuler
end
end
