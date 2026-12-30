-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StartSection

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint
open FiniteStrips (Run Ends Short)
open Width.LiveTransit (Data integrated)
open Width.GridRegular (flow)
open Sound (Tracking Frame Slabs)

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.EndPoint n e} {w : Bool} {good : ℝ → Prop} {R : Run}

/-- Live occurrence labels on the actual oriented prefix. The diagram,
slab list, threshold, duration and jump law are already fixed. -/
structure Occurrences (p : h.EndPoint n e) (w : Bool) (R : Run) where
  anchors : ℕ → PeriodicLift.Anchor
  row : ℝ → ℕ → PeriodicLift.Anchor
  right : R.right = PeriodicLift.right (p.division.slabs w) 0 row
  live : ℕ → Finset ℕ
  sites : PeriodicLift.Sites (p.division.slabs w) live anchors (h.slabPeriod n e w).n
  σ : ℕ → ℝ
  arrives : ∀ i < (h.slabPeriod n e w).n,
    ((live i \ live (i+1)).val.map σ) = (h.slabPeriod n e w).diagram.input i .fast
  leaves : ∀ i < (h.slabPeriod n e w).n,
    ((live (i+1) \ live i).val.map σ) = (h.slabPeriod n e w).diagram.output i .fast

def Occurrences.slabs (a : Occurrences p w R) (curve : R.curve = p.curve w) :
    Slabs (h.slabPeriod n e w).diagram (h.slabPeriod n e w).n t e R :=
  ⟨_,p.duration w,_,_,_,p.division.lifted w,0,curve,a.anchors,a.row,a.right,a.live,a.sites,
    h.mesh.η n,(h.mesh.grid n).grid.positive,h.slabOutput n e w,a.σ,a.arrives,a.leaves⟩

def Occurrences.record (a : Occurrences p w R) (curve : R.curve = p.curve w) :=
  (a.slabs curve).events (h.slabPeriod n e w).control.labels

/-- Positions in the physical coordinate, before applying the strip
orientation. The two affine ends are the actual backward curves. -/
structure Cells (p : h.EndPoint n e) (w : Bool) (I : Decay.Piece) where
  cuts : Set ℝ
  partition : p.Partition w I.1 I.2 cuts
  flight : ℕ → Width.Subflight
  atCuts : ℝ → Width.WaveRow
  slot : ∀ i < partition.grid.size, partition.grid.cut i < partition.grid.cut (i+1) →
    Width.GridRegular.Slot (h.slabPath n) w (flight i)
      (partition.grid.cut i) (partition.grid.cut (i+1))
  ends : ∀ i < partition.grid.size, partition.grid.cut i < partition.grid.cut (i+1) →
    ∀ v ∈ Icc (partition.grid.cut i) (partition.grid.cut (i+1)),
      let f := Width.GridRegular.orient base w (flight i)
      p.curve w v I.1 = f.pos v 0 ∧ p.curve w v I.2 = f.pos v (f.n+1)

namespace Cells
open Width.GridRegular
variable {I : Decay.Piece} (c : p.Cells w I)

def grid : Width.FlightGrid t e := ⟨c.partition.grid,c.flight,c.atCuts⟩

theorem strip (curve : R.curve = p.curve w)
    (wt : ∀ v ∈ Icc t e, R.weight v = h.runWeight w n v)
    (hs : Short I) : Width.GridRegular.Strip (h.slabRows n) w c.grid R I := by
  have early := (h.slabPath_ordinary n p.ordinary).1
  refine ⟨OnGrid.ofPath early.1 (Icc_subset_Icc le_rfl early.2.le) (h.slabPath_box n)
    c.slot,hs,?_,?_,?_⟩
  · rw [curve]; exact p.lift w t
  · intro v hv x
    rw [wt v hv]
    rfl
  rw [curve]
  exact c.ends

def Reads (curve : R.curve = p.curve w)
    (wt : ∀ v ∈ Icc t e, R.weight v = h.runWeight w n v)
    (hs : Short I) : Prop :=
  let g := c.strip curve wt hs
  c.partition.clock.Readout (P := Width.GridRegular.grid base w c.grid)
    ((g.edges (h.slabCap n) h.size.chart (C := s.scale.C) s.ceiling).strip
      (g.regular (h.slabCap n) h.size.chart) g.time) (h.slabPeriod n e w).travel

def data {curve : R.curve = p.curve w}
    {wt : ∀ v ∈ Icc t e, R.weight v = h.runWeight w n v}
    {hs : Short I} (read : c.Reads curve wt hs) :
    Data (h.slabPeriod n e w) (flow base w (h.run n).profile) s.chart.cMin t e (R.D I) :=
  (c.strip curve wt hs).data (h.slabCap n) h.size.chart (h.slabPeriod n e w) s.ceiling
    c.partition.clock read

end Cells

structure Strips (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop) (R : Run) where
  first : First p w good R
  occ : Occurrences p w R
  weight : ∀ v ∈ Icc t e, R.weight v = h.runWeight w n v
  cells : ∀ I, tests good I → p.Cells w I
  transit : ∀ I (hi : tests good I), (cells I hi).Reads first.curve weight hi.1
  aligned : R = R.withWidths (P := tests good)
    (fun I hi => ((cells I hi).data (transit I hi)).run)
  links : ∀ v ∈ Icc t e, ∀ j ∈ occ.live ((occ.record first.curve).stage t e v),
    PeriodicLift.Link (p.division.slabs w) (occ.row v j) (occ.anchors j)
  net : ∀ I, tests good I → ∀ v ∈ Icc t e,
    let d := occ.record first.curve
    (R.waves I v).net = ∑ f ∈ d.occ.sectionAt R I (d.stage t e v) v, occ.σ f
  variation : ∀ I, tests good I → ∀ v ∈ Icc t e,
    let d := occ.record first.curve
    (R.waves I v).mass .w = ∑ f ∈ d.occ.sectionAt R I (d.stage t e v) v, |occ.σ f|
  source : ∀ I, tests good I → R.source I =
    ((occ.record first.curve).strip t e I).source (h.slabPeriod n e w).n
  finish : StripIncidence.Section R e
    ((h.slabPeriod n e w).diagram.history.sounds (h.slabPeriod n e w).n) (tests good)
  read : ∀ I, tests good I → R.waves I e = ArcTransfer.rowWaves (h.rows n e) w I

def Strips.frame (a : Strips p w good R) (T : Tracking) (ok : T.good t e = good) :
    Frame s.coeff b k (T.pair s.coeff b k t e) 0 (h.tolerance n) R := by
  subst good
  have bounds := h.slabBounds n e w T p.ordinary
  have early := (h.slabPath_ordinary n p.ordinary).1
  have first := left_mem_Icc.mpr early.1.le
  have initial : t ∈ Icc t (t+1) := left_mem_Icc.mpr (lt_add_one _).le
  refine ⟨h.slabFlight n,h.slabPeriod n e w,flow base w (h.run n).profile,
    s.chart.cMin,bounds.sound,bounds.contact,bounds.solver,bounds.lower,bounds.upper,
    bounds.amount,bounds.mesh.trans (h.mesh_lt_tolerance n).le,bounds.budget,bounds.time,
    (fun I hi => (a.cells I hi).data (a.transit I hi)),a.aligned,a.occ.slabs a.first.curve,a.links,a.net,a.variation,a.source,
    a.first.sectionAtStart,a.finish,?_,?_,?_⟩
  · intro x
    change |R.weight t x| ≤ s.coeff.W
    rw [a.weight _ first]
    obtain ⟨lo,up⟩ := h.runWeight_bounds w n initial x
    rwa [abs_of_nonneg (zero_le_one.trans lo)]
  · intro x y
    change IntervalIntegrable (R.weight t) volume x y
    rw [a.weight _ first]
    exact (h.slabRows n).integrable initial s.weight w x y
  intro x
  change R.weight e x ≤ s.coeff.W
  rw [a.weight _ (right_mem_Icc.mpr early.1.le)]
  exact (h.runWeight_bounds w n (Ioo_subset_Icc_self early) x).2

def Strips.reading (a : Strips p w good R) (clear : ∀ x, good x → p.clear w x) :
    SelectedFrames.Reading p w good :=
  ⟨R,a.first.curve,a.weight,fun I hi he => a.read I ⟨hi,he⟩,a.frame,a.first.start clear⟩

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
