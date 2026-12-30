-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleEndpointTime
public import PeriodicEuler.CycleSampleStart
public import PeriodicEuler.CycleTracks
public import PeriodicEuler.PhysicalPath

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace Cycle.Driver.End
open Localize

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}
    {L : LineSolver G base} {C ε : ℝ}
    (z : d.End) (s : ℝ) (fans : LineModels L) (coeff : FrozenFront.Box m)

/-- The diagram and profile use the same clock and the same completed groups. -/
abbrev physicalRun : OneStep.Run :=
  z.tracks.diagram.runAt z.data.size s (z.timeline s z.fallback (fun r => z.specialFlow (r-s)))

abbrev physicalRows : ℝ → RunInput.Row :=
  z.timelineRow s fans.models fans.cone (fun r => z.specialRows fans.models fans.cone (r-s))

theorem physicalRun_start : (z.physicalRun s).profile s = plan.sample j :=
  (z.timeline_start s z.fallback).trans z.eventProfile_sample

/-- The comparison coefficient also covers the speed needed for the flight history. -/
theorem physical_speed (room : FanReadout.bound coeff fans.cone fans.height d.A.c ≤ C) :
    d.A.c ≤ C := by
  have twice : 2 * max fans.cone |d.A.c| ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans room))
  linarith only [twice, le_abs_self d.A.c, abs_nonneg d.A.c, le_max_right fans.cone |d.A.c|]

/-- Uniform bounds on the ordered stages give the smallness condition at
all observation times, including the end of a simultaneous group. -/
theorem physicalRun_small {a k : ℝ}
    (room : FanReadout.bound coeff fans.cone fans.height d.A.c ≤ C)
    (bounded : ∀ i ≤ (z.physicalRun s).last, (z.physicalRun s).Fits a k i)
    (cap : C * a + k + d.A.ε ≤ L.smallRadius) (t : ℝ) :
    C * (z.physicalRun s).sound t + (z.physicalRun s).contacts t + d.A.ε ≤ L.smallRadius := by
  have nonneg := zero_le_one.trans ((FanReadout.one_le_bound _ _ _ _).trans room)
  obtain ⟨ha,hk⟩ := bounded _ (Nat.le_of_lt_succ ((z.physicalRun s).stage t).isLt)
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha nonneg) hk) le_rfl).trans cap

variable (errors : z.PrefixErrors)
    (start : u ((plan.grid j).grid.cut 0) ∈ closedBall base d.R)
    (room : FanReadout.bound coeff fans.cone fans.height d.A.c ≤ C)
    (radius : d.R ≤ min fans.radius coeff.radius) (tol : d.A.ε ≤ ε)
    (small : ∀ t ∈ Icc s (s+1),
      C * (z.physicalRun s).sound t + (z.physicalRun s).contacts t + d.A.ε ≤ L.smallRadius)
    (history : FlightHistory.History (z.physicalRun s) (z.physicalRows s fans) C s (s+1))

/-- Use the driver ball for the entire path. The exceptional set includes
mixed edits, whose times can be absent from the physical diagram. -/
def physicalPath : PhysicalPath fans (z.physicalRun s) (z.physicalRows s fans) s C ε := by
  have data (t : ℝ) (ht : t ∈ Icc s (s+1)) :
      FanReadout.RowData fans.models (closedBall base d.R) fans.cone d.A.c d.A.ε
        (z.physicalRun s) t (z.physicalRows s fans t) :=
    z.tracks.timeline_rowData_ball s fans.models fans.cone z.fallback errors ht
  refine {
    m := m
    coeff := coeff
    region := closedBall base d.R
    speed := d.A.c
    δ := d.A.ε
    room := room
    sub := closedBall_subset_closedBall radius
    tolerance := tol
    anchor := fun t _ => z.timeline_ball s start t 0
    small := small
    history := history
    events := z.ticketTimes.image (s + ·)
    special := fun t _ ht => ⟨data t ht, z.timeline_periodic s z.fallback t⟩
    source := fun t ht _ => (data t (Ioo_subset_Icc_self ht)).source
    states := fun t ht _ => (data t (Ioo_subset_Icc_self ht)).states
    lifts := fun t ht _ => (data t (Ioo_subset_Icc_self ht)).lifts
    sound := fun t ht _ => (data t (Ioo_subset_Icc_self ht)).sound
    contactMass := fun t ht _ => (data t (Ioo_subset_Icc_self ht)).contacts
    extra := fun t ht _ => (data t (Ioo_subset_Icc_self ht)).extra
    gaps := ?_ }
  intro t ht avoid
  have ord : z.OrdinaryTime (t-s) :=
    ⟨⟨sub_pos.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩,
      fun mem => avoid (Finset.mem_image.mpr ⟨t-s,mem,add_sub_cancel _ _⟩)⟩
  exact timeline_gaps s z.fallback (fun r => z.specialFlow (r-s)) fans.models fans.cone
    (fun r => z.specialRows fans.models fans.cone (r-s)) ord

/-- The same path fits the pressure chart of its frozen coefficients when
the envelope also covers the inverse-speed factor. -/
theorem physicalPath_fits (inv : m.M * d.A.ε ≤ ε) :
    (z.physicalPath s fans coeff errors start room radius tol small history).Fits coeff.chart :=
  ⟨closedBall_subset_closedBall (radius.trans (min_le_right _ _)),inv⟩

end Cycle.Driver.End
end PeriodicEuler
end
end
