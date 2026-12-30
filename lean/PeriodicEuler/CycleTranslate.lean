-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTracks
public import PeriodicEuler.FlightHistory

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight RunInput FrontConvergence Localize FlightHistory

set_option autoImplicit false

private theorem lift_move (x v a b : ℝ) :
    ∃ k : ℤ, periodLift ((x + v*b : ℝ) : Circle) =
      periodLift ((x + v*a : ℝ) : Circle) + (b-a)*v + k := by
  have coe (y : Circle) : (periodLift y : Circle) = y := AddCircle.coe_equivIoc (a := 0)
  have eq : (periodLift ((x + v*b : ℝ) : Circle) : Circle) =
      ((periodLift ((x + v*a : ℝ) : Circle) + (b-a)*v : ℝ) : Circle) := by
    conv_rhs => rw [AddCircle.coe_add, coe, ← AddCircle.coe_add]
    rw [coe, show x + v*a + (b-a)*v = x + v*b by ring]
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at eq
  obtain ⟨k,hk⟩ := eq
  exact ⟨k, eq_add_of_sub_eq' (by simpa only [zsmul_eq_mul, mul_one] using hk.symm)⟩

/-- Match the labels before taking representatives in the two comparison
windows. The integer change of lift can depend on the label. -/
theorem GapRow.translate {F : Scene ℕ} {f : Data} {p q : Row} {a b : ℝ}
    (P : GapRow (F.move a) f p) (Q : GapRow (F.move b) f q) :
    Nonempty (Translate p q (b-a)) := by
  let index : Fin p.m ≃ Fin q.m := P.label.trans Q.label.symm
  have same (i : Fin p.m) : (Q.label (index i)).val = (P.label i).val :=
    congrArg Subtype.val (Q.label.apply_symm_apply (P.label i))
  have pos (i : Fin p.m) : ∃ k : ℤ, periodLift ((q.front (index i)).x : Circle) =
      Drift.position (p.front i) (b-a) + k := by
    rw [Q.site, Drift.position, P.site, P.speed, same]
    exact lift_move (F.x (P.label i)) (F.speed (P.label i)) a b
  choose offset hoff using pos
  exact ⟨⟨index,offset,hoff,fun i => by rw [Q.speed, P.speed, same]; rfl,
    fun i => by rw [Q.left, P.left, same], fun i => by rw [Q.right, P.right, same]⟩⟩

variable {G : Gas} {base : State} {m : GasSolver G base} {initial : Profile}
    {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}
    {L : LineSolver G base}

namespace Driver.End
variable {z : d.End} {s τ t l r C : ℝ}

/-- A departure is at zero or at the last edit of its closed prefix.
The landing is at one or at the first edit of the remaining suffix. -/
theorem FlightAt.covers (f : z.FlightAt (τ-s)) (hτ : τ ∈ Ioo l r)
    (hl : s ≤ l) (hr : r ≤ s+1) (clear : ∀ u ∈ Ioo l r, u-s ∉ z.ticketTimes) :
    s + f.u ≤ l ∧ r ≤ s + (f.u + f.Δ) := by
  have avoid (u : ℝ) (hu : s+u ∈ Ioo l r) : u ∉ z.ticketTimes := by
    simpa only [add_sub_cancel_left] using clear (s+u) hu
  constructor
  · by_cases empty : f.x.log = []
    · rwa [(f.depart.links.closed.1 empty).2.1, add_zero]
    have last := f.depart.links.closed.2 (f.x.log.getLast empty)
      (by rw [List.getLast?_eq_some_getLast empty]; rfl)
    refine le_of_not_gt fun lt => avoid f.u ⟨lt,by linarith only [f.pos,hτ.2]⟩ ?_
    exact z.mem_ticketTimes.mpr ⟨_,f.land.prefix.subset (List.getLast_mem empty),last.2.1.symm⟩
  · rcases f.land with ⟨e,x,split,time,_,_⟩ | ⟨_,time,_⟩
    · refine le_of_not_gt fun lt => avoid (f.u + f.Δ) ⟨by linarith only [f.lt,hτ.1],lt⟩ ?_
      exact z.mem_ticketTimes.mpr ⟨e,by simp [split],time⟩
    rwa [time]

variable (models : LineFans L) (R : ℝ) (other : ℝ → Row)

/-- Motion between any two observations of this flight, in either time direction. -/
theorem FlightAt.timeline_translate (f : z.FlightAt (τ-s))
    (pos : 0 < t-s-f.u) (lt : t-s-f.u < f.Δ) :
    Nonempty (Translate (z.timelineRow s models R other τ)
      (z.timelineRow s models R other t) (t-τ)) := by
  let g := f.atTime pos lt
  rw [timelineRow, f.read_eq, timelineRow, g.read_eq]
  have tr := (gapLabels models R ((f.F.withSpeeds f.v).move (τ-s-f.u)) f.x.entries).translate
    (gapLabels models R ((f.F.withSpeeds f.v).move (t-s-f.u)) f.x.entries)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at tr
  exact tr

/-- Physical speeds have a strict margin below the residual speed.
A residual front itself moves at exactly that speed. -/
theorem timeline_speed (ht : z.OrdinaryTime (t-s)) (large : d.A.c ≤ C) :
    ∀ i, |((z.timelineRow s models R other t).front i).speed| ≤ C := by
  obtain ⟨f⟩ := ht.flight
  rw [timelineRow, f.read_eq]
  intro i
  let p := gapLabels models R ((f.F.withSpeeds f.v).move (t-s-f.u)) f.x.entries
  refine le_trans ?_ large
  change |f.v (p.label i)| ≤ d.A.c
  have gap := f.tune.gap _ (p.label i).property
  unfold Entry.SpeedGap at gap
  split at gap
  · rw [gap,abs_of_nonneg ((zero_le_one.trans m.one).trans d.A.upper)]
  · exact (le_add_of_nonneg_right f.tune.positive.le).trans gap.1.le

variable (b : State) (fallback : Flow)

/-- The zero-offset trace uses the ordinary gap states, including the
constant state when the row is empty. -/
theorem timeline_trace (ht : z.OrdinaryTime (t-s)) :
    Trace (z.timeline s b fallback t) (z.timeline s b fallback t 0)
      (z.timelineRow s models R other t) 0 := by
  have lifts : ∀ i, ((z.timelineRow s models R other t).front i).x ∈
      Ico (FrontConvergence.start L) (FrontConvergence.start L+1) := by
    obtain ⟨f⟩ := ht.flight
    rw [timelineRow, f.read_eq]
    exact gapRow_lifts models R _ _
  have trace := (timeline_gaps s b fallback models R other ht).trace lifts
  intro g
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa only [add_zero, EntropyStep.Jump.trace, Row.jumps, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, Drift.position, zero_mul] using trace g x (Ioc_subset_Icc_self hx)

/-- Every observation in a ticket-free open interval lies on the actual
flight through any one of its points. -/
theorem timeline_translate (hl : s ≤ l) (hr : r ≤ s+1)
    (clear : ∀ u ∈ Ioo l r, u-s ∉ z.ticketTimes) (hτ : τ ∈ Ioo l r) (ht : t ∈ Ioo l r) :
    Nonempty (Translate (z.timelineRow s models R other τ)
      (z.timelineRow s models R other t) (t-τ)) := by
  have ord : z.OrdinaryTime (τ-s) :=
    ⟨⟨sub_pos.mpr (hl.trans_lt hτ.1),by linarith only [hτ.2,hr]⟩,clear _ hτ⟩
  obtain ⟨f⟩ := ord.flight
  obtain ⟨lo,hi⟩ := f.covers hτ hl hr clear
  exact f.timeline_translate models R other (by linarith only [lo,ht.1])
    (by linarith only [hi,ht.2])

/-- Split one ticket-free interval at all its moving seam passages. Only
the lifted trace, including both endpoints, remains to be supplied. -/
theorem timeline_splitSeams (large : d.A.c ≤ C) (hl : s ≤ l) (hr : r ≤ s+1)
    (clear : ∀ u ∈ Ioo l r, u-s ∉ z.ticketTimes) (mid : τ ∈ Ioo l r)
    (travel : ∀ t ∈ Icc l r, LiftTrace (z.timeline s b fallback t)
      (z.timeline s b fallback τ 0) (z.timelineRow s models R other τ) (t-τ)) :
    Nonempty (FlightHistory.History
      (z.tracks.diagram.runAt z.data.size s (z.timeline s b fallback))
      (z.timelineRow s models R other) C l r) := by
  have ord (u : ℝ) (hu : u ∈ Ioo l r) : z.OrdinaryTime (u-s) :=
    ⟨⟨sub_pos.mpr (hl.trans_lt hu.1),by linarith only [hu.2,hr]⟩,clear _ hu⟩
  exact FlightHistory.History.splitSeams mid
    (timeline_speed models R other (ord _ mid) large) travel
    (fun _ hu => timeline_translate models R other hl hr clear mid hu)
    (fun _ hu => timeline_trace models R other b fallback (ord _ hu))

/-- Cut the unit interval at the translated times of all edits. The row
at each midpoint is ordinary even for the initial and terminal pieces. -/
theorem timeline_history (large : d.A.c ≤ C)
    (travel : ∀ l r, s ≤ l → l < r → r ≤ s+1 →
      (∀ u ∈ Ioo l r, u-s ∉ z.ticketTimes) →
      ∀ t ∈ Icc l r, LiftTrace (z.timeline s b fallback t)
        (z.timeline s b fallback ((l+r)/2) 0)
        (z.timelineRow s models R other ((l+r)/2)) (t-(l+r)/2)) :
    Nonempty (FlightHistory.History
      (z.tracks.diagram.runAt z.data.size s (z.timeline s b fallback))
      (z.timelineRow s models R other) C s (s+1)) := by
  apply FlightHistory.History.ofCuts (z.ticketTimes.finite_toSet.image (s + ·))
    (lt_add_one s)
  intro l r hl lt hr skip
  have clear (u : ℝ) (hu : u ∈ Ioo l r) : u-s ∉ z.ticketTimes :=
    fun mem => skip u hu ⟨u-s,mem,add_sub_cancel _ _⟩
  have mid : (l+r)/2 ∈ Ioo l r := ⟨by linarith only [lt],by linarith only [lt]⟩
  exact timeline_splitSeams models R other b fallback large hl hr clear mid
    (travel l r hl lt hr clear)

end Driver.End
end Cycle
end PeriodicEuler
end
end
