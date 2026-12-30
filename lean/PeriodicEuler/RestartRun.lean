-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CommonBox
public import PeriodicEuler.ShortLimit
public import PeriodicEuler.PassageSweep

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler
open OneStep Localize FrontConvergence RunInput

variable {G : Gas} {base : State} {F : RiemannSolver} {U : Flow}
  {L : LineSolver G base} {box : MeasuredBox F base} {law : PressureChart G box} {s b l c K : ℝ}

/-- The comparison uses the same pressure reference and the same
accuracy envelope at each mesh size. No convergence of any of these
spatial densities is presumed. -/
structure PressureRows (box : MeasuredBox F base) (U : Flow)
    (R : ℕ → Run) (p : ℕ → ℝ → Row) (err : ℕ → ℝ) (t z C H : ℝ)
    (h : Exact F (U t) (soundMass (F.W U) t) (F.K U t) box.B C) where
  density : Density
  seq : ℕ → Density
  exact : Pressure (density.slice (U t) z) (h.lift z) (localPotential F base box.radius) C H 0
  front : ∀ᶠ n in atTop, Pressure ((seq n).slice ((R n).profile t) z) ((p n t).lift z)
    (localPotential F base box.radius) C H (err n)

/-- Short drawings supporting the sharp restart estimates. The observations
on a row consist of the actual motion, contact incidences and spatial
pressure comparison. Both measured rows are projections of the flights. -/
structure RestartRun {G : Gas} {base : State} (L : LineSolver G base)
    (models : LineModels L) {F : RiemannSolver} {box : MeasuredBox F base} (law : PressureChart G box)
    (U : Flow) (s b l c : ℝ) where
  R : ℕ → Run
  err : ℕ → ℝ
  row : ℕ → ℝ → Row
  Ω : Set State
  δ : ℝ
  chart : ℝ
  C : ℝ
  drawing : Drawings G base F U s R err b l c Ω δ chart C
  fits : box.fits C
  pressure_room : law.room C
  room : (coarse C)^2 ≤ c
  physical : Bounded R b l → ∀ᶠ n in atTop,
    ∃ h : PhysicalPath models (R n) (row n) s C (err n), h.Fits law
  flights : Bounded R b l → ∃ v > (0:ℝ), ∀ᶠ n in atTop,
    PassageWindow.Flights (drawing.diagram n) (R n).last s v C (row n)
  startContacts : ∀ᶠ n in atTop,
    Crossings.Same ((drawing.diagram n).stage 0 .contact) (ContactRoster.contacts (row n s))
  contacts : Bounded R b l → ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
    ∀ᶠ n in atTop, Crossings.Same ((drawing.diagram n).stage ((R n).stage t) .contact)
        (ContactRoster.contacts (row n t))

namespace RestartRun

variable {models : LineModels L} (d : RestartRun L models law U s b l c)
  (small : Small base (U s) L.smallRadius) (patch : L.Patched (U s) (fun r => U (s+r)))
  (valid : ∀ t ∈ Icc s (s+1), RegularTime G U t)
  (inside : ∀ t ∈ Icc s (s+1), ∀ x, U t x ∈ closedBall base box.radius)

def exec := d.drawing.runs

theorem paths (bound : Bounded d.R b l) : ∀ᶠ n in atTop,
    Nonempty (ResolvedPath L models.models (d.R n) (d.row n) s d.C (d.err n)) :=
  (d.physical bound).mono fun _ h => ⟨h.choose.resolved⟩

theorem observations (bound : Bounded d.R b l) :
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      ∀ᶠ n in atTop, RowReading law (d.R n) (d.row n t) t (start L) d.C (d.err n) ∧
        Crossings.Same ((d.drawing.diagram n).stage ((d.R n).stage t) .contact)
          (ContactRoster.contacts (d.row n t)) := by
  let P (n : ℕ) := ∃ h : PhysicalPath models (d.R n) (d.row n) s d.C (d.err n), h.Fits law
  have good : ∀ᵐ t : ℝ, ∀ n, P n → t ∈ Icc s (s+1) →
      RowReading law (d.R n) (d.row n t) t (start L) d.C (d.err n) := by
    apply ae_all_iff.mpr
    intro n
    by_cases h : P n
    · exact (h.choose.ordinary law h.choose_spec).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hn => (h hn).elim
  filter_upwards [good,d.contacts bound] with t hg hc
  intro ht
  filter_upwards [d.physical bound,hc ht] with n hn hh
  exact ⟨hg n hn ht,hh⟩

theorem tracks (bound : Bounded d.R b l) :
    ∀ᶠ n in atTop, RunInput.Path L (d.R n) (d.row n) s d.C (d.err n) :=
  (d.paths bound).mono fun _ hn => hn.some.path

/-- A separate finite-row tolerance pays for nonphysical pressure
errors. The signed sum uses the common comparison envelope. -/
theorem pressure (bound : Bounded d.R b l)
    (cap : ∀ t ∈ Icc s (s+1), soundMass (F.W U) t ≤ coarse d.C * b)
    {t z : ℝ} (ht : t ∈ Icc s (s+1)) (inBox : ∀ x, U t x ∈ closedBall base box.radius)
    (simple : PhysicalTimes.Simple G F (U t))
    (h : Exact F (U t) (soundMass (F.W U) t) (F.K U t) box.B d.C)
    (data : ∀ᶠ n in atTop, RowReading law (d.R n) (d.row n t) t (start L) d.C (d.err n)) :
    Nonempty (PressureRows box U d.R d.row d.err t z d.C (coarse d.C * b) h) := by
  let initial := BVPrimitive.density F base box.radius h.profile.bv z
  have supply : ∀ᶠ n in atTop, ∃ ρ : Density,
      Pressure (ρ.slice ((d.R n).profile t) z) ((d.row n t).lift z)
        (localPotential F base box.radius) d.C (coarse d.C * b) (d.err n) := by
    filter_upwards [data,bound,d.tracks bound] with n hn stage path
    have he : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
    have per : Function.Periodic ((d.R n).profile t) 1 := by
      simpa only [add_sub_cancel] using (path.small _ he).1.1
    refine hn.pressure d.pressure_room per ?_ z
    have one := d.exec.constants.one
    have hc : 2 ≤ coarse d.C := by unfold coarse; nlinarith
    exact (stage _ (Nat.le_of_lt_succ ((d.R n).stage t).isLt)).1.trans
      (mul_le_mul_of_nonneg_right hc d.exec.scale.pos.le)
  classical
  let seq (n : ℕ) := if hp : ∃ ρ : Density,
      Pressure (ρ.slice ((d.R n).profile t) z) ((d.row n t).lift z)
        (localPotential F base box.radius) d.C (coarse d.C * b) (d.err n)
    then hp.choose else initial
  refine ⟨⟨initial,seq,law.exact_pressure d.pressure_room h inBox simple (cap t ht) z,?_⟩⟩
  filter_upwards [supply] with n hn
  rw [show seq n = hn.choose by unfold seq; rw [dite_eq_left hn]]
  exact hn.choose_spec

/-- The subsequence is fixed before the time and the choice of period.
A single speed floor suffices for both acoustic families and every cut. -/
theorem cuts (initial : soundMass (F.W U) s ≤ b ∧ F.K U s ≤ l) (bound : Bounded d.R b l)
    (f : ℕ → Limits.Frozen) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      ∀ z ∈ Ioo (0:ℝ) 1, ∀ j, ∀ m ∈ ((f j).clamp z).cuts,
        Limits.TrackingAt (fun n => (d.row (σ n) t).lift z) t m := by
  obtain ⟨v,hv,h⟩ := d.flights bound
  apply PassageWindow.select (D := d.drawing.diagram) d.exec.labels initial.1 initial.2 hv _ f
  filter_upwards [d.drawing.geometry,h] with n geo hn
  exact ⟨d.drawing.execution geo,hn⟩

include small in
theorem compare (initial : soundMass (F.W U) s ≤ b ∧ F.K U s ≤ l)
    (simple : ∀ᵐ t : ℝ, t ∈ Icc s (s+1) → PhysicalTimes.Simple G F (U t)) (bound : Bounded d.R b l)
    (cap : ∀ t ∈ Icc s (s+1), soundMass (F.W U) t ≤ coarse d.C * b) :
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      (∀ x, U t x ∈ closedBall base box.radius) →
      ∀ h : Exact F (U t) (soundMass (F.W U) t) (F.K U t) box.B d.C,
        Comparisons base (U s) h d.R (fun n => d.row n t) d.err t (coarse d.C * b) := by
  obtain ⟨f,hf⟩ := common_frozen small.1
  obtain ⟨σ,hσ,time⟩ := d.cuts initial bound f
  filter_upwards [time,d.observations bound,simple] with t good obs simpTime
  intro ht inBox h
  have hs := hσ.tendsto_atTop
  have paths := d.tracks bound
  have data := obs ht
  have drift : ∀ z : ℝ, ∀ᶠ n in atTop, ∀ x, |leftEntropy ((d.R n).profile t) z x -
      leftEntropy (U s) z x| ≤ d.C * (coarse d.C * b)^3 + d.err n := by
    apply Drift.cut_drift small.1 ht d.exec.labels bound paths d.exec.mesh.vanish
    filter_upwards [data,d.paths bound,d.drawing.geometry,d.startContacts] with n hn frame geo first
    exact ⟨d.exec.cells n,frame.some.history.drift ht,(d.drawing.diagram n).history,
      (d.drawing.execution geo).geometry (zero_lt_one.trans_le d.exec.constants.one),
      ⟨geo.contacts (t := t) first hn.2⟩⟩
  refine ⟨σ,hσ,?_⟩
  intro z hz
  obtain ⟨p⟩ := d.pressure (z := z) bound cap ht inBox (simpTime ht) h (data.mono fun _ hn => hn.1)
  refine ⟨⟨box.radius,box.positive,box.solver.continuous,box.solver.positive,inBox,
    hs.eventually (data.mono fun _ hn => hn.1.inside), p.density, p.seq ∘ σ,
    fun j => (f j).clamp z, p.exact.exact,?_, hs.eventually (drift z),
    hf z (Ioo_subset_Icc_self hz),good ht z hz⟩⟩
  filter_upwards [hs.eventually p.front,hs.eventually data,hs.eventually paths] with n pr hn path
  have he : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  exact pr.row (path.rows t ht) hn.1.signed (by simpa only [add_sub_cancel] using (path.small _ he).1.1)

def input (formula : LineErrorFormula L K) (hk : 0 ≤ K)
    (init : soundMass (F.W U) s ≤ b ∧ F.K U s ≤ l)
    (simple : ∀ᵐ t : ℝ, t ∈ Icc s (s+1) → PhysicalTimes.Simple G F (U t))
    (small : Small base (U s) L.smallRadius) (patch : L.Patched (U s) (fun r => U (s+r)))
    (valid : ∀ t ∈ Icc s (s+1), RegularTime G U t)
    (inside : ∀ t ∈ Icc s (s+1), ∀ x, U t x ∈ closedBall base box.radius) :
    RunInput L F U (soundMass (F.W U)) (F.K U) s b l c where
  R := d.R
  err := d.err
  row := d.row
  Ω := d.Ω
  δ := d.δ
  chart := d.chart
  C := d.C
  B := box.B
  labels := d.exec.labels
  room := d.room
  lineConstant := K
  nonneg := hk
  formula := formula
  small := small
  patch := patch
  initial := d.exec.initial
  paths := d.tracks
  exactSlice t ht := box.exact d.fits (valid t ht).1 (inside t ht)
  comparison bound cap := (d.compare small init simple bound cap).mono fun t ht h =>
    ht h (inside t h) _

end RestartRun
end PeriodicEuler
end
end
