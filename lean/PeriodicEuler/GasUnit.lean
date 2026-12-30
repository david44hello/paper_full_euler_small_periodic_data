-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagExecution
public import PeriodicEuler.CycleTravel
public import PeriodicEuler.CycleRegion

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Classical
namespace PeriodicEuler

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}
    {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ}

namespace Cycle
open FreeFlight FlightHistory FrontConvergence

/-- A row of the tracking approximation itself. The similarity profile
here is the travelling step at the actual speed of the label. No line
comparison or choice of exact similarity solutions is needed. -/
def trackedRow (G : Gas) (c : ℝ) (F : Scene ℕ) (f : Data) : RunInput.Row where
  m := F.labels.card
  front i :=
    let k := F.labels.equivFin.symm i
    let e := f k
    let v := F.speed k
    { x := F.x k
      left := e.left
      right := e.right
      speed := v
      fan := jump e.left e.right v
      kind := match e.kind with
        | none => .nonphysical (-c) c
        | some w =>
          if w.1 = .contact then .contact
          else if w.2 < 0 then .shock w.2 (e.nominal G c)
          else .rare w.2 (LaunchSpeeds.characteristic G w.1 e.left)
            (LaunchSpeeds.characteristic G w.1 e.right) }
  family i := (f (F.labels.equivFin.symm i)).gapFamily

def trackedLabels (G : Gas) (c : ℝ) (F : Scene ℕ) (f : Data) :
    GapRow F f (trackedRow G c F f) where
  label := F.labels.equivFin.symm
  site _ := rfl
  speed _ := rfl
  left _ := rfl
  right _ := rfl

namespace Driver.End
variable {d : Driver m plan j} {z : d.End} {s τ t : ℝ}

/-- Select the actual flight, the completed group, or the clear final scene
from the very same log as the physical profile. -/
def trackedRows (z : d.End) (s τ : ℝ) : RunInput.Row :=
  z.readFlight (τ-s) (fun f =>
    trackedRow G d.A.c ((f.F.withSpeeds f.v).move (τ-s-f.u)) f.x.entries)
    (z.readSpecial (τ-s) (fun F x =>
      trackedRow G d.A.c (F.withSpeeds (nominal G d.A.c x)) x)
      (trackedRow G d.A.c z.final z.data.entries))

namespace FlightAt
variable (f : z.FlightAt (τ-s))

include f in
private theorem tracked_speed : ∀ i, |((z.trackedRows s τ).front i).speed| ≤ d.A.c := by
  rw [trackedRows,f.read_eq]
  intro i
  let k := f.F.labels.equivFin.symm i
  change |f.v k| ≤ d.A.c
  have gap := f.tune.gap _ k.property
  unfold Entry.SpeedGap at gap
  split at gap
  · rw [gap,abs_of_nonneg ((zero_le_one.trans m.one).trans d.A.upper)]
  · exact (le_add_of_nonneg_right f.tune.positive.le).trans gap.1.le

private theorem tracked_translate (pos : 0 < t-s-f.u) (lt : t-s-f.u < f.Δ) :
    Nonempty (Translate (z.trackedRows s τ) (z.trackedRows s t) (t-τ)) := by
  let g := f.atTime pos lt
  rw [trackedRows,f.read_eq,trackedRows,g.read_eq]
  have tr := (trackedLabels G d.A.c ((f.F.withSpeeds f.v).move (τ-s-f.u)) f.x.entries).translate
    (trackedLabels G d.A.c ((f.F.withSpeeds f.v).move (t-s-f.u)) f.x.entries)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at tr
  exact tr

include f in
private theorem tracked_trace :
    Trace ((z.physicalRun s).profile τ) ((z.physicalRun s).profile τ 0) (z.trackedRows s τ) 0 := by
  let cut := f.depart.endpoint (u ((plan.grid j).grid.cut 0))
  have eq := f.timeline_closed s cut (a := τ-s-f.u) ⟨f.pos.le,f.lt.le⟩
  rw [add_sub_cancel,add_sub_cancel] at eq
  have ord := cut.order.fly_clear f.tune.adjustment f.pos.le (f.clear _ f.lt)
  change Trace (z.timeline s z.fallback (fun r => z.specialFlow (r-s)) τ)
    (z.timeline s z.fallback (fun r => z.specialFlow (r-s)) τ 0) _ _
  rw [eq,trackedRows,f.read_eq]
  intro g
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa only [add_zero, EntropyStep.Jump.trace, RunInput.Row.jumps, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply, Drift.position, zero_mul] using
    ord.chainTrace cut.chain (trackedLabels G d.A.c _ _) g x (Ioc_subset_Icc_self hx)

/-- A single interior row also determines the profiles at both endpoints.
The weak order at landing allows tied fronts at the seam. -/
private theorem tracked_travel (ht : t-s-f.u ∈ Icc 0 f.Δ) :
    LiftTrace ((z.physicalRun s).profile t) ((z.physicalRun s).profile τ 0)
      (z.trackedRows s τ) (t-τ) := by
  let cut := f.depart.endpoint (u ((plan.grid j).grid.cut 0))
  have src := f.timeline_closed s cut (a := τ-s-f.u) ⟨f.pos.le,f.lt.le⟩
  have dest := f.timeline_closed s cut ht
  rw [add_sub_cancel,add_sub_cancel] at src dest
  change LiftTrace (z.timeline s z.fallback (fun r => z.specialFlow (r-s)) t)
    (z.timeline s z.fallback (fun r => z.specialFlow (r-s)) τ 0) _ _
  rw [dest,src,trackedRows,f.read_eq]
  have ord := cut.order.fly_clear f.tune.adjustment f.pos.le (f.clear _ f.lt)
  refine ord.liftTrace_of_motion cut.chain (trackedLabels G d.A.c _ _) ?_ ?_
  · intro i _
    change cut.lift i + f.v i * (t-s-f.u) =
      cut.lift i + f.v i * (τ-s-f.u) + (t-τ) * f.v i
    ring
  rcases ht.1.eq_or_lt with zero | pos
  · rw [← zero]
    simpa only [mul_zero,add_zero] using cut.order.pairs.imp (fun e => And.intro e.left e.right)
  exact (cut.order.flight_pairs f.tune.adjustment pos
    (fun a ha => f.clear a (ha.2.trans_le ht.2) a ⟨ha.1,le_rfl⟩)).imp fun e => ⟨e.left,e.right⟩

end FlightAt

/-- Finite flight history on the closed unit interval, including the
crossings of the seam, with the driver's own speed bound. -/
theorem tracked_history (z : d.End) (s : ℝ) :
    Nonempty (FlightHistory.History (z.physicalRun s) (z.trackedRows s) d.A.c s (s+1)) := by
  apply FlightHistory.History.ofCuts (z.ticketTimes.finite_toSet.image (s + ·)) (lt_add_one s)
  intro l r hl lt hr skip
  have clear (t : ℝ) (ht : t ∈ Ioo l r) : t-s ∉ z.ticketTimes :=
    fun mem => skip t ht ⟨t-s,mem,add_sub_cancel _ _⟩
  have ord (t : ℝ) (ht : t ∈ Ioo l r) : z.OrdinaryTime (t-s) :=
    ⟨⟨sub_pos.mpr (hl.trans_lt ht.1),by linarith only [ht.2,hr]⟩,clear _ ht⟩
  have mid : (l+r)/2 ∈ Ioo l r := ⟨by linarith only [lt],by linarith only [lt]⟩
  obtain ⟨f⟩ := (ord _ mid).flight
  obtain ⟨lo,hi⟩ := f.covers mid hl hr clear
  refine FlightHistory.History.splitSeams mid f.tracked_speed (fun t ht => f.tracked_travel ?_)
    (fun t ht => f.tracked_translate ?_ ?_) (fun t ht => (ord t ht).flight.some.tracked_trace)
  · exact ⟨by linarith only [lo,ht.1],by linarith only [hi,ht.2]⟩
  · linarith only [lo,ht.1]
  · linarith only [hi,ht.2]

end Driver.End

/-- Certification of one driver at the requested threshold. The event
bound holds for every finite prefix, even with simultaneous arrivals
still pending. The profiles and flights use its actual terminal log. -/
structure TrackedUnit (p : Scale m) (θ : ℝ) (d : Driver m plan j) : Prop where
  box : d.A.D = p.D
  speed : d.A.c = p.c
  threshold : d.A.θ = θ
  mesh : d.A.ε = plan.η j
  margin : d.γ = p.γ
  radius : d.R = p.R
  errors : d.endState.PrefixErrors
  finished : d.A.Ends d.γ d.endState.n d.endState.data d.endState.final
  layout : d.endState.tracks.diagram.Layout d.endState.data.size
  events : d.endState.data.log.length ≤ d.l.allEvents (Finiteness.frontBound d.l d.D d.Δ θ)
  prefixes : ∀ {n t x F q}, d.A.tracker.Prefix 1 n t x F q →
    n ≤ d.l.allEvents (Finiteness.frontBound d.l d.D d.Δ θ) ∧
      PrefixBook.Bounds (d.read.book x) d.l d.D d.Δ (plan.η j) θ
  initial : ∀ s, (d.endState.physicalRun s).profile s = plan.sample j
  periodic : ∀ s t, Function.Periodic ((d.endState.physicalRun s).profile t) 1
  states : ∀ s t x, (d.endState.physicalRun s).profile t x ∈ closedBall base p.R
  history : ∀ s, Nonempty (FlightHistory.History (d.endState.physicalRun s)
    (d.endState.trackedRows s) p.c s (s+1))

/-- Choose the mesh and its signed samples only once. Each sufficiently
fine mesh has a single cutoff working for all smaller positive thresholds. -/
structure TrackedSamples (p : Scale m) (η : ℕ → ℝ) (bad : Set Circle)
    (plan : Sampling.Plan m.F u) : Prop where
  grid : plan.η = η
  avoid : plan.bad = bad
  coeff : plan.coeff = 2*m.L*m.K^2
  signed : ∀ n, Sampling.SignedSamples (plan.grid n).mesh (Sampling.packet (plan.sampled n))
    (Sampling.packet plan.exact) plan.W plan.coeff (η n)
  cells : ∀ n, Drift.Cells u (plan.sample n) (η n)
  initial : Tendsto (fun n => gap 0 1 (plan.sample n) u) atTop (𝓝 0)
  drivers : ∀ᶠ j in atTop, ∃ θ₀ > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∃ d : Driver m plan j, TrackedUnit p θ d

namespace Scale

/-- Increase the crossing coefficient before boosting the stopping bound.
Both inequalities hold independently of the initial data. -/
theorem unit_scale (m : GasSolver G base) :
    ∃ p : Scale m, (p.c+2) * max m.J m.K ≤ p.H ∧ p.c + m.J < p.C := by
  obtain ⟨p₀⟩ := scale_exists m
  let q := p₀.resize (p₀.c + m.J + 1) p₀.room.1
  exact ⟨q.boost,q.boost_cost,(lt_add_one (p₀.c + m.J)).trans_le (le_max_right _ _)⟩

/-- The two initial wave measures have a common linear bound on the
unit BV ball inside the solver chart. -/
theorem initial_linear (m : GasSolver G base) :
    ∃ L ≥ (1 : ℝ), ∀ {δ : ℝ}, δ ≤ 1 → ∀ {u : Profile}, Small base u δ →
      (∀ x, u x ∈ closedBall base m.radius) →
      (m.F.measurements u).1.total ≤ L*δ ∧ (m.F.measurements u).2 ≤ L*δ := by
  let L := max 1 (max (2 + 2*m.B + m.M) (1 + m.D * (1 + 2*m.B)^3 * (1:ℝ)^2))
  refine ⟨L,le_max_left _ _,?_⟩
  intro δ hd u hu inside
  have h := m.estimates.solver.onProfile m.estimates.nonneg hu.1 inside
  rw [h.measurements_eq]
  exact h.initial_bounds_of_invSpeed hu.2.2 hd (fun x => m.estimates.solver.upper _ (inside x))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

/-- Fix the ball and both caps before the profile, including for constant
data. The gain is separate from the speed margin of the driver. -/
theorem small_caps (p : Scale m) :
    ∃ δ > (0 : ℝ), ∃ α κ : ℝ, OneStep.Scale α κ (64*p.C^2) ∧
      2*α + (2*κ + α^2) ≤ p.Δ ∧
      ∀ {u : Profile}, Small base u δ →
        (∀ x, u x ∈ closedBall base m.radius) ∧
        (∀ x, u x ∈ closedBall base p.launchBall) ∧
        (m.F.measurements u).1.total ≤ α ∧ (m.F.measurements u).2 ≤ κ := by
  obtain ⟨L,one,bounds⟩ := initial_linear m
  have pos := zero_lt_one.trans_le one
  let α := p.Δ / 5
  have ha : 0 < α := div_pos p.mass (by norm_num)
  have size : 2*α + (2*α + α^2) ≤ p.Δ := by
    have le : α ≤ 1 := by unfold α; linarith only [p.small.le_one]
    have sq : α^2 ≤ α := by simpa [sq] using mul_le_mul_of_nonneg_left le ha.le
    unfold α at *
    linarith only [sq]
  have gain : 64*p.C^2 ≤ p.H^2 := by
    have two : 2 ≤ p.C := by linarith only [m.one,p.upper,p.relative]
    have large : 16 ≤ 4*p.C^2 := by nlinarith only [two]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) p.jumps 2)
    linarith only [mul_le_mul_of_nonneg_right large (sq_nonneg p.C)]
  obtain ⟨scale,cap⟩ := p.caps_of_size ha ha.le le_rfl gain size
  let δ := min (min m.radius p.launchBall) (min 1 (α/L))
  have hd : 0 < δ :=
    lt_min (lt_min m.positive p.launchBall_pos) (lt_min one_pos (div_pos ha pos))
  have fit : L * δ ≤ α :=
    (le_div_iff₀' pos).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,hd,α,α,scale,cap,?_⟩
  intro u hu
  have ball (x : ℝ) : u x ∈ closedBall base (min m.radius p.launchBall) :=
    mem_closedBall.mpr ((hu.2.1 x).trans (min_le_left _ _))
  have inside (x : ℝ) := closedBall_subset_closedBall (min_le_left _ _) (ball x)
  obtain ⟨sound,contact⟩ :=
    bounds ((min_le_right _ _).trans (min_le_left _ _)) hu inside
  exact ⟨inside,fun x => closedBall_subset_closedBall (min_le_right _ _) (ball x),
    sound.trans fit,contact.trans fit⟩

end Scale

end Cycle

/-- From gas regularity alone, fix the solver, stopping scale, ball
and wave caps before the data. The sampling grid can be prescribed
independently and can avoid any given null set on the circle. -/
theorem Gas.Regular.tracked_unit_on (gas : G.Regular base) :
    let m := gas.solver
    ∃ p : Cycle.Scale m, ∃ δ > (0 : ℝ), ∃ α κ : ℝ,
      OneStep.Scale α κ (64*p.C^2) ∧ 2*α + (2*κ + α^2) ≤ p.Δ ∧
      ∀ u : Profile, Small base u δ →
        (m.F.measurements u).1.total ≤ α ∧ (m.F.measurements u).2 ≤ κ ∧
        ∀ {η : ℕ → ℝ}, (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
        ∀ {bad : Set Circle}, volume bad = 0 →
          ∃ plan : Sampling.Plan m.F u, Cycle.TrackedSamples p η bad plan := by
  let m := gas.solver
  obtain ⟨p,cost,strict⟩ := Cycle.Scale.unit_scale m
  obtain ⟨δ,hd,α,κ,scale,size,small⟩ := p.small_caps
  refine ⟨p,δ,hd,α,κ,scale,size,?_⟩
  intro u hu
  obtain ⟨inside,close,sound,contacts⟩ := small hu
  refine ⟨sound,contacts,?_⟩
  intro η pos vanish bad null
  obtain ⟨plan,grid,avoid,coeff,signed,cells,initial⟩ :=
    m.sampling_sequence hu.1 inside pos vanish null
  refine ⟨plan,grid,avoid,coeff,signed,cells,initial,?_⟩
  filter_upwards [p.unit cost strict plan close scale le_rfl sound contacts size] with j hj
  obtain ⟨θ₀,hθ,drivers⟩ := hj
  refine ⟨θ₀,hθ,?_⟩
  intro θ ht le
  obtain ⟨d,box,speed,threshold,margin,radius,errors,count⟩ := drivers θ ht le
  have anchor : u ((plan.grid j).grid.cut 0) ∈ closedBall base d.R := by
    rw [radius]
    have sub : p.launchBall ≤ p.R :=
      (min_le_right _ _).trans (by linarith only [p.room.1])
    exact closedBall_subset_closedBall sub (close _)
  refine ⟨d,box,speed,threshold,d.mesh,margin,radius,errors,
    ⟨_,_,d.endState.history,d.endState.endTime⟩,d.endState.tracks.layout,
    (Cycle.Clock.invariant d.endState.history.forget).1.trans_le count,?_,
    d.endState.physicalRun_start,fun s => d.endState.timeline_periodic s d.endState.fallback,?_,?_⟩
  · intro n t x F q prev
    obtain ⟨length,_,bounds⟩ := (d.script.conclusion d.scale).prefixes prev
    rw [← threshold,← d.mesh]
    exact ⟨length.ge.trans bounds.events,bounds⟩
  · rw [← radius]
    exact fun s => d.endState.timeline_ball s anchor
  · rw [← speed]
    exact d.endState.tracked_history

/-- Unit-time periodic front tracking for every small profile, with
mesh tolerances 1/(n+1). The initial samples converge in L¹, and the
driver at each admissible threshold has a finite flight history. -/
theorem Gas.Regular.tracked_unit (gas : G.Regular base) :
    let m := gas.solver
    ∃ p : Cycle.Scale m, ∃ δ > (0 : ℝ), ∃ α κ : ℝ,
      OneStep.Scale α κ (64*p.C^2) ∧ 2*α + (2*κ + α^2) ≤ p.Δ ∧
      ∀ u : Profile, Small base u δ →
        (m.F.measurements u).1.total ≤ α ∧ (m.F.measurements u).2 ≤ κ ∧
        ∃ plan : Sampling.Plan m.F u,
          Cycle.TrackedSamples p (fun n => 1 / ((n : ℝ) + 1)) ∅ plan := by
  obtain ⟨p,δ,hd,α,κ,scale,size,tracked⟩ := gas.tracked_unit_on
  refine ⟨p,δ,hd,α,κ,scale,size,?_⟩
  intro u hu
  obtain ⟨sound,contacts,sample⟩ := tracked u hu
  exact ⟨sound,contacts,sample (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (measure_empty)⟩

end PeriodicEuler
end
end
