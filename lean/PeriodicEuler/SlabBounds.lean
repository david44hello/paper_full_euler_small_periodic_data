-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortActual
public import PeriodicEuler.ShortTruncate
public import PeriodicEuler.MirrorDiagram
public import PeriodicEuler.GridRegular

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
open Localize PrefixLink.CrossingGeometry
open Width.LiveTransit

set_option autoImplicit false

/-- Orient the diagram after choosing its final stage. Both orientations
use the same numerical constants and count the same replacements. -/
def Width.LiveTransit.Period.orient {a : Width.FlightBounds} (q : Period a) (w : Bool) :
    Period a where
  diagram := if w then q.diagram else q.diagram.mirror
  n := q.n
  K := q.K
  u := q.u
  C := q.C
  control := by cases w; exact q.control.mirror; exact q.control
  travel := by cases w; exact q.travel.mirror; exact q.travel
  fixed := by cases w; exact q.fixed.mirror; exact q.fixed

namespace UnitRuns.Full

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k : ℝ} (h : Full s U t b k) (n : ℕ)

/-- Retain the driver of this mesh when projecting the physical run. -/
def slabProjection : Projection s.scale.D.p h.mesh n (h.scene n) (h.run n) t s.scale.C :=
  ⟨h.driver n, congrArg (fun D => D.p) (h.chosen n).box, rfl,
    by rw [(h.chosen n).speed]; exact s.scale.relative, rfl⟩

/-- Use the motion of the actual tracks, including zero duration steps.
The stage bootstrap supplies the caps and solver estimates. -/
theorem slabControl :
    StripProduct.Control (h.scene n) (h.run n).last (2*b) (2*k+b^2) s.scale.γ s.scale.C := by
  have c := (h.stages n).2.choose_spec
  refine ⟨c.layout, c.labels, ?_, c.caps, c.solver, s.scale.gap, ?_, c.one, c.small⟩
  · intro i hi
    rw [← (h.chosen n).gap]
    exact (h.driver n).endState.tracks.motion (h.slabProjection n).large hi
  exact (le_add_of_nonneg_left (zero_le_one.trans m.one)).trans
    (s.scale.excess.trans ((le_add_of_nonneg_right (zero_le_one.trans m.one)).trans
      s.scale.relative))

/-- Read both fan laws from the selected binary log before taking any prefix. -/
theorem fullOutput (i : ℕ) (hi : i < (h.run n).last) :
    (h.scene n).output i ((h.scene n).primary i) = UnitInteractions.front ((h.scene n).event i).u ∧
    (h.scene n).output i ((h.scene n).secondary i) =
      InitialFans.outgoing (h.mesh.η n) |((h.scene n).event i).z| ((h.scene n).event i).v := by
  have recd := (h.driver n).endState.tracks.log.record i hi
  rw [← (h.driver n).mesh]
  exact ⟨recd.primary, recd.secondary⟩

/-- The path used by the sequence, with its original row function and events. -/
abbrev slabPath := (h.path n).choose

theorem slabPath_speed : (h.slabPath n).speed = s.scale.c :=
  (h.path n).choose_spec.2.2.2.1

theorem slabPath_mesh : (h.slabPath n).δ = h.mesh.η n :=
  (h.path n).choose_spec.2.2.2.2.1

theorem slabPath_events :
    (h.slabPath n).events = (h.driver n).endState.ticketTimes.image (t + ·) :=
  (h.path n).choose_spec.2.2.2.2.2

/-- An ordinary driver time is an interior point off the events of this
very path, in the absolute coordinates used by the grid. -/
theorem slabPath_ordinary {e : ℝ} (ordinary : (h.driver n).endState.OrdinaryTime (e-t)) :
    e ∈ Ioo t (t+1) ∧ e ∉ (h.slabPath n).events := by
  refine ⟨⟨sub_pos.mp ordinary.1.1, sub_lt_iff_lt_add'.mp ordinary.1.2⟩, ?_⟩
  rw [h.slabPath_events]
  intro mem
  obtain ⟨u, hu, eq⟩ := Finset.mem_image.mp mem
  exact ordinary.2 ((eq_sub_iff_add_eq'.mpr eq : u = e-t) ▸ hu)

theorem slabPath_box : (h.slabPath n).region ⊆ (s.chart.subflightBox m).states := by
  rw [show (h.slabPath n).region = closedBall base s.scale.R from (h.path n).choose_spec.2.2.1]
  exact closedBall_subset_closedBall (s.region.trans (min_le_right _ _))

def slabRows : Width.GridRegular.Rows s.chart m (h.run n) t (t+1) :=
  Width.GridRegular.Rows.ofPath (h.slabPath n) (h.slabPath_box n)

theorem slabCap : Width.GridRegular.Cap (h.run n) (2*b) :=
  .of_control (h.slabControl n) (h.slabProjection n).reads le_rfl

abbrev slabFlight := (h.slabRows n).bounds (h.slabCap n)

theorem slabFlight_eq :
    h.slabFlight n = s.flight (h.slabCap n).unit (h.mesh.grid n).grid.positive.le := by
  have speed : (h.slabRows n).c = s.scale.c := h.slabPath_speed n
  have mesh : (h.slabRows n).ε = h.mesh.η n := h.slabPath_mesh n
  unfold slabFlight Width.GridRegular.Rows.bounds SoundChoice.flight
  rw [speed]
  congr 1

/-- The entire unit period is controlled before the endpoint is selected. -/
def fullPeriod : Period (h.slabFlight n) where
  diagram := h.scene n
  n := (h.run n).last
  K := 2*k+b^2
  u := s.scale.γ
  C := s.scale.C
  control := h.slabControl n
  travel := (h.slabProjection n).travel
  fixed := ((h.slabProjection n).geometry (b := b) (l := k)).fixed

variable (e : ℝ) (w : Bool)

/-- The stage map takes absolute time. Only the new last row can be
extended by truncation, before reflecting the slow family. -/
def slabPeriod : Period (h.slabFlight n) :=
  ((h.fullPeriod n).truncate (j := ((h.run n).stage e).val)
    (Nat.le_of_lt_succ ((h.run n).stage e).isLt)).orient w

theorem slabPeriod_n : (h.slabPeriod n e w).n = ((h.run n).stage e).val := rfl

theorem slabPeriod_diagram :
    (h.slabPeriod n e w).diagram =
      let d := (h.scene n).truncate (h.run n).last ((h.run n).stage e).val s.scale.C
      if w then d else d.mirror := rfl

theorem slabOutput :
    let q := h.slabPeriod n e w
    ∀ i < q.n, q.diagram.output i (q.diagram.primary i) =
        UnitInteractions.front (q.diagram.event i).u ∧
      q.diagram.output i (q.diagram.secondary i) =
        InitialFans.outgoing (h.mesh.η n) |(q.diagram.event i).z| (q.diagram.event i).v := by
  have law := fun i (hi : i < ((h.run n).stage e).val) =>
    h.fullOutput n i (hi.trans_le (Nat.le_of_lt_succ ((h.run n).stage e).isLt))
  cases w
  · exact Diagram.mirror_output_law law
  exact law

theorem slabMotion :
    ∀ i < (h.slabPeriod n e w).n, (h.slabPeriod n e w).diagram.Motion s.scale.γ s.scale.C i :=
  (h.slabPeriod n e w).control.motion

theorem slabPeriod_time : (h.slabPeriod n e w).diagram.time = (h.scene n).time := by
  cases w <;> rfl

/-- At an ordinary endpoint, the prefix contains exactly the physical
replacements strictly before the cut, even for simultaneous groups. -/
theorem slabPeriod_events (ordinary : (h.driver n).endState.OrdinaryTime (e-t))
    (i : ℕ) (hi : i < (h.run n).last) :
    i < (h.slabPeriod n e w).n ↔ t + (h.slabPeriod n e w).diagram.time (i+1) < e := by
  rw [h.slabPeriod_time, h.slabPeriod_n, (h.slabProjection n).time e i hi]
  exact ⟨fun le => lt_of_le_of_ne le fun eq =>
    (h.driver n).endState.plain ordinary i hi (eq_sub_iff_add_eq'.mpr eq), le_of_lt⟩

theorem slabPeriod_inside (ordinary : (h.driver n).endState.OrdinaryTime (e-t)) :
    let q := h.slabPeriod n e w
    e-t-q.diagram.time q.n ∈ Ioo 0 (PassageCap.span q.diagram q.n q.n) := by
  have cut := (h.driver n).endState.stage_inside t ordinary
  have hi : ((h.run n).stage e).val ≤ (h.run n).last :=
    Nat.le_of_lt_succ ((h.run n).stage e).isLt
  have longer := Diagram.truncate_span_le (C := s.scale.C) (h.slabControl n).layout le_rfl hi
  cases w <;> exact ⟨cut.1, cut.2.trans_le longer⟩

/-- Numerical fields of a frame on the single edge of a tracking pair. -/
structure SlabBounds (p : Sound.Coefficients) (b k : ℝ) (X : FiniteStrips.Model)
    (ε floor : ℝ) {a : Width.FlightBounds} (q : Period a) : Prop where
  sound : a.A = 2*b
  contact : q.K = 2*k+b^2
  solver : q.C = p.solver
  lower : X.c ≤ a.c
  upper : a.C ≤ X.C
  amount : a.A ≤ X.A
  mesh : a.ε ≤ ε
  budget : 2 * ((copies q.C : ℝ) * 2) / floor * (q.K + X.A^2) ≤ X.ρ * X.κ
  time : X.T 0 < X.T (0+1)

theorem slabBounds (r : Sound.Tracking)
    (ordinary : (h.driver n).endState.OrdinaryTime (e-t)) :
    SlabBounds s.coeff b k (r.pair s.coeff b k t e) (h.mesh.η n) s.chart.cMin
      (h.slabPeriod n e w) := by
  have slopes := s.slopes (h.slabCap n).unit (h.mesh.grid n).grid.positive.le
  rw [← h.slabFlight_eq n] at slopes
  exact ⟨rfl, rfl, rfl, slopes.1, slopes.2, le_rfl,
    (h.slabPath_mesh n).le,
    s.budget (b := b) (k := k) (h.slabPeriod n e w) rfl rfl, sub_pos.mp ordinary.1.1⟩

end UnitRuns.Full
end PeriodicEuler
end
end
