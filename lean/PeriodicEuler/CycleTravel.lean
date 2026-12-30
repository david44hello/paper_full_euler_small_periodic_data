-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleEndpointTime
public import PeriodicEuler.CycleTranslate

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle
open FreeFlight Localize FlightHistory

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {initial : Profile}
    {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}
    {L : LineSolver G base}

namespace Driver.End
variable {z : d.End} {s τ t a C : ℝ}

namespace FlightAt
variable (f : z.FlightAt t)

private theorem free : ∀ h ∈ Ioo 0 f.Δ, ¬ ((f.F.withSpeeds f.v).arrivals h).Nonempty :=
  fun h hh => f.clear h hh.2 h ⟨hh.1,le_rfl⟩

/-- If the departure already has the complete log, the observation
lies on the clear flight supplied by the end of the execution. -/
theorem clear_terminal (data : z.data = f.x) : (f.F.withSpeeds f.v).Clear f.Δ := by
  have lo : z.stop < t := by
    rcases group_time z.history List.prefix_rfl with zero | ticket
    · rw [zero]
      exact f.ordinary.1.1
    obtain ⟨e,mem,time⟩ := z.mem_ticketTimes.mp ticket
    rw [data] at mem
    rw [← time]
    exact (f.depart.history.past e mem).trans_lt (sub_pos.mp f.pos)
  obtain ⟨g,_,_,_,_,clear⟩ := z.terminal_flight lo f.ordinary.1.2
  rwa [f.unique g]

variable (s : ℝ) (cut : d.A.Endpoint (initial ((plan.grid j).grid.cut 0)) f.x f.F ∅)

/-- The moving word reads the post-group profile at a first hit, even
at time one. A clear final flight carries its cut to the terminal scene. -/
theorem timeline_landing :
    z.timeline s z.fallback (fun r => z.specialFlow (r-s)) (s+(f.u+f.Δ)) =
      chainProfile (fun i => cut.lift i + f.v i * f.Δ) cut.word f.x.entries cut.cut := by
  rcases f.land with ⟨e,rest,split,time,before,trace⟩ | ⟨data,time,final⟩
  · have incoming := (z.history.history.valid e (by simp [split])).incoming
    rw [before] at incoming
    have first : (f.F.withSpeeds f.v).First f.Δ := by
      refine ⟨f.positive,⟨(e.pair.1,e.pair.2),Scene.mem_arrivals.mpr
        ⟨incoming.left,incoming.right,incoming.faster,?_⟩⟩,f.free⟩
      simpa only [Scene.move_site_zero] using incoming.same
    obtain ⟨_,_,_,_,run,sub,log⟩ := z.closed_at_split split
    rw [time] at run
    rw [z.timeline_group s z.fallback run sub, z.eventProfile_endpoint run sub (run.endpoint _)]
    exact f.depart.profile_landing f.tune.adjustment first run log time before trace cut _
  rw [time,z.timeline_terminal]
  have read := z.eventProfile_terminal
  rw [data,final] at read ⊢
  exact read (cut.fly_clear f.tune.adjustment f.positive.le (f.clear_terminal data))

/-- A single departure cut works throughout the closed flight. The
empty word uses the same surviving state at every observation. -/
theorem timeline_closed (ha : a ∈ Icc 0 f.Δ) :
    z.timeline s z.fallback (fun r => z.specialFlow (r-s)) (s+(f.u+a)) =
      chainProfile (fun i => cut.lift i + f.v i * a) cut.word f.x.entries cut.cut := by
  rcases ha.1.eq_or_lt with zero | pos
  · subst a
    simp only [mul_zero,add_zero]
    rw [z.timeline_group s z.fallback f.depart f.land.prefix]
    exact z.eventProfile_endpoint f.depart f.land.prefix cut
  rcases ha.2.eq_or_lt with last | lt
  · rw [last]
    exact f.timeline_landing s cut
  rw [f.timeline_on s z.fallback _ pos lt, z.gapFlow_endpoint f.depart f.land.prefix cut]
  exact (cut.order.chainProfile_open f.tune.adjustment f.free ⟨pos,lt⟩ _ _).symm

end FlightAt

variable (models : LineFans L) (R : ℝ)

/-- The ordinary row at τ transports the trace to either endpoint or
to any other observation on the same flight. -/
theorem FlightAt.timeline_liftTrace (f : z.FlightAt (τ-s)) (ht : t-s-f.u ∈ Icc 0 f.Δ) :
    LiftTrace (z.timeline s z.fallback (fun r => z.specialFlow (r-s)) t)
      (z.timeline s z.fallback (fun r => z.specialFlow (r-s)) τ 0)
      (z.timelineRow s models R (fun r => z.specialRows models R (r-s)) τ) (t-τ) := by
  let cut := f.depart.endpoint (initial ((plan.grid j).grid.cut 0))
  have dest := f.timeline_closed s cut ht
  rw [add_sub_cancel,add_sub_cancel] at dest
  rw [dest,timeline,f.read_eq,timelineRow,f.read_eq]
  have mid : τ-s-f.u ∈ Ioo 0 f.Δ := ⟨f.pos,f.lt⟩
  have travel := cut.order.liftTrace_closed cut.chain f.tune.adjustment f.free mid models R _ ht
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    ← z.gapFlow_endpoint f.depart f.land.prefix cut] at travel
  exact travel

variable (z) (s : ℝ)

/-- The midpoint determines a flight covering the whole ticket-free
interval, including its two boundary profiles. -/
theorem timeline_travel (l r : ℝ) (hl : s ≤ l) (lt : l < r) (hr : r ≤ s+1)
    (clear : ∀ u ∈ Ioo l r, u-s ∉ z.ticketTimes) (t : ℝ) (ht : t ∈ Icc l r) :
    LiftTrace (z.timeline s z.fallback (fun u => z.specialFlow (u-s)) t)
      (z.timeline s z.fallback (fun u => z.specialFlow (u-s)) ((l+r)/2) 0)
      (z.timelineRow s models R (fun u => z.specialRows models R (u-s)) ((l+r)/2))
      (t-(l+r)/2) := by
  have mid : (l+r)/2 ∈ Ioo l r := ⟨by linarith only [lt],by linarith only [lt]⟩
  have ord : z.OrdinaryTime ((l+r)/2-s) :=
    ⟨⟨sub_pos.mpr (hl.trans_lt mid.1),by linarith only [mid.2,hr]⟩,clear _ mid⟩
  obtain ⟨f⟩ := ord.flight
  obtain ⟨lo,hi⟩ := f.covers mid hl hr clear
  exact f.timeline_liftTrace models R ⟨by linarith only [lo,ht.1],by linarith only [hi,ht.2]⟩

/-- Flight history for the complete unit run with the special profiles
and rows at launch, all ticket groups and the terminal time. -/
theorem timeline_history_special (large : d.A.c ≤ C) :
    Nonempty (FlightHistory.History
      (z.tracks.diagram.runAt z.data.size s
        (z.timeline s z.fallback (fun r => z.specialFlow (r-s))))
      (z.timelineRow s models R (fun r => z.specialRows models R (r-s))) C s (s+1)) :=
  timeline_history models R _ z.fallback _ large (z.timeline_travel models R s)

end Driver.End
end Cycle
end PeriodicEuler
end
end
