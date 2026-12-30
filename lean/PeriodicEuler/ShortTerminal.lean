-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortNoise
public import PeriodicEuler.SlabEndpoint
public import PeriodicEuler.ContactRoster

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
open EntropyStep (Factors Jump)
open Localize

set_option autoImplicit false

/-! At a terminal cut inside a flight the two sound families are already
separated. Keep the original labels until the signed jumps have been read. -/

namespace Cycle

/-- A negative contact is still a contact. Only the two sound families
supply terminal shocks. -/
def Entry.SoundShock (e : Entry) (w : Bool) : Prop :=
  match e.kind with
  | some a => a.1 = PassageWindow.family w ∧ a.2 < 0
  | none => False

namespace Driver.End.FlightAt

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {t : ℝ} (f : z.FlightAt t) {i : ℕ} {w : Bool}

def shockLabels (w : Bool) : Finset ℕ :=
  f.F.labels.filter fun i => (f.x.entries i).SoundShock w

def shockJumps (w : Bool) : List Jump :=
  (f.shockLabels w).toList.map f.entropyJump

theorem mem_shockLabels :
    i ∈ f.shockLabels w ↔ i ∈ f.F.labels ∧
      (f.x.entries i).kind = some (PassageWindow.family w, f.F.σ i) ∧ f.F.σ i < 0 := by
  rw [shockLabels, Finset.mem_filter]
  refine and_congr_right fun hi => ?_
  have row := Clock.tight f.depart.forget (d.script.safe d.scale f.depart.forget)
  rw [row.strength i hi]
  cases kind : (f.x.entries i).kind with
  | none => simp [Entry.SoundShock, kind]
  | some a =>
    obtain ⟨k, σ⟩ := a
    simp [Entry.SoundShock, Entry.strength, kind]

private theorem meeting_ball (d : Driver m plan j) :
    closedBall base d.R ⊆ closedBall base d.A.D.q.radius :=
  closedBall_subset_closedBall (d.script.limit.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))

/-- The meeting chart recovers both coordinates of the solver branch from
the actual left and right states for either sign of the strength. -/
theorem sound_branch {σ : ℝ} (hi : i ∈ f.F.labels)
    (kind : (f.x.entries i).kind = some (PassageWindow.family w, σ)) :
    StripHistory.branch m.F w (f.x.entries i).left (f.x.entries i).right =
      (σ, (f.entropyJump i).change) := by
  have safe := d.script.safe d.scale f.depart.forget
  have hl := meeting_ball d (f.live_ball i hi).1
  have hr := meeting_ball d (f.live_ball i hi).2
  have curve := d.A.D.q.curve hl hr ((Clock.tight f.depart.forget safe).edge hi kind)
  have recov := d.A.D.p.recovers _ (d.A.D.p.toBox.subset (d.A.D.q.subset hl))
    _ (d.A.D.p.toBox.subset (d.A.D.q.subset hr))
  cases w
  · obtain ⟨hz, _, _, hs, _⟩ := recov.z (σ := σ) (Eq.symm curve)
    exact Prod.ext hz hs
  · obtain ⟨_, hw, _, _, hs, _⟩ := recov.w (σ := σ) (Eq.symm curve)
    exact Prod.ext hw hs

/-- The state witnesses for `StripHistory.Last.read` lie in the driver's
own ball. The strength is the one on the live scene. -/
theorem shock_read (hi : i ∈ f.shockLabels w) :
    f.F.σ i < 0 ∧ ∃ l ∈ closedBall base d.R, ∃ r ∈ closedBall base d.R,
      StripHistory.branch m.F w l r = (f.F.σ i, (f.entropyJump i).change) := by
  obtain ⟨live, kind, neg⟩ := f.mem_shockLabels.mp hi
  obtain ⟨hl, hr⟩ := f.live_ball i live
  exact ⟨neg, _, hl, _, hr, f.sound_branch live kind⟩

/-- Use the same state region as the contact replacements. -/
theorem shock_read_event (hi : i ∈ f.shockLabels w) :
    f.F.σ i < 0 ∧ ∃ l ∈ closedBall base d.A.D.p.d, ∃ r ∈ closedBall base d.A.D.p.d,
      StripHistory.branch m.F w l r = (f.F.σ i, (f.entropyJump i).change) := by
  have sub := (meeting_ball d).trans (d.A.D.q.subset.trans d.A.D.p.toBox.subset)
  obtain ⟨neg, l, hl, r, hr, read⟩ := f.shock_read hi
  exact ⟨neg, l, sub hl, r, sub hr, read⟩

/-- At an interior observation the lifted jump position still determines
the scene label, including the label at the seam. -/
theorem entropyJump_inj :
    InjOn (fun i => ((f.entropyJump i).pos : Circle)) (f.F.labels : Set ℕ) := by
  let site := fun i => (f.F.withSpeeds f.v).site i (t-f.u)
  have lift (i : ℕ) :
      (AddCircle.equivIco (1 : ℝ) 0 ((f.entropyJump i).pos : Circle)).val = site i := by
    rw [show ((f.entropyJump i).pos : Circle) = (site i : Circle) from
      AddCircle.coe_equivIoc (p := (1:ℝ)) (a := 0) (y := (site i : Circle))]
    apply AddCircle.equivIco_coe_of_mem
    rw [zero_add]
    exact FreeFlight.Scene.site_mem _ _ _
  intro i hi j hj eq
  apply f.tune.adjustment.regular.separated.injective
    (f.clear _ f.lt _ ⟨f.pos, le_rfl⟩) hi hj
  change site i = site j
  dsimp only at eq
  rw [← lift i, ← lift j, eq]

theorem shockJumps_distinct (w : Bool) :
    ((f.shockJumps w).map fun a => (a.pos : Circle)).Nodup := by
  rw [shockJumps, List.map_map]
  apply List.Nodup.map_on _ (Finset.nodup_toList _)
  intro i hi j hj
  exact f.entropyJump_inj (f.mem_shockLabels.mp (Finset.mem_toList.mp hi)).1
    (f.mem_shockLabels.mp (Finset.mem_toList.mp hj)).1

/-- Given the geometric incidence of each shock with a level-zero segment,
construct the last trace with exactly the jumps of the flight. The slow
strip uses reflected positions. Distinctness follows from separation. -/
theorem exists_last {D : AssignedStrips.Run} {σ : AssignedStrips.Segment D → ℝ}
    (hit : ∀ i ∈ f.shockLabels w, ∃ a : AssignedStrips.Segment D,
      a.i.val = 0 ∧ σ a = f.F.σ i ∧ (a.top.x : Circle) =
        if w then ((f.entropyJump i).pos : Circle) else -((f.entropyJump i).pos : Circle)) :
    ∃ last : StripHistory.Last m.F (closedBall base d.A.D.p.d) σ w,
      last.shocks.map Prod.fst = f.shockJumps w := by
  let l := (f.shockLabels w).toList
  have mem (i : {i // i ∈ l}) : i.val ∈ f.shockLabels w := Finset.mem_toList.mp i.property
  choose seg hs using fun i : {i // i ∈ l} => hit i (mem i)
  let pairs := l.attach.map fun i : {i // i ∈ l} => (f.entropyJump i.val, seg i)
  refine ⟨⟨pairs, ?_, ?_⟩, ?_⟩
  · unfold pairs
    rw [List.map_map]
    apply List.Nodup.map_on _ (Finset.nodup_toList (f.shockLabels w)).attach
    intro i _ j _ eq
    have pos : ((seg i).top.x : Circle) = ((seg j).top.x : Circle) :=
      congrArg (fun p : AssignedStrips.Point => (p.x : Circle)) eq
    rw [(hs i).2.2, (hs j).2.2] at pos
    apply Subtype.ext
    apply f.entropyJump_inj (f.mem_shockLabels.mp (mem i)).1 (f.mem_shockLabels.mp (mem j)).1
    split at pos <;> simpa using pos
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    refine ⟨(hs i).1, ?_⟩
    dsimp only
    rw [(hs i).2.1]
    exact f.shock_read_event (mem i)
  · change pairs.map Prod.fst = l.map f.entropyJump
    unfold pairs
    rw [List.map_map]
    change (l.attach.map fun i => f.entropyJump i.val) = l.map f.entropyJump
    rw [List.attach_map_val]

variable {L : LineSolver G base}

/-- A single physical entry contributes either one shock increment or
the stationary increment. The rarefaction case uses isentropy. -/
private theorem split_entry (e : Entry) (models : LineFans L) (R y v : ℝ)
    {ε : ℝ} (legal : e.Legal G base ε) :
    (if RunInput.Row.isResidual (e.gapFront models R y v) then 0
      else entropy e.right - entropy e.left) =
      (if e.SoundShock true then entropy e.right - entropy e.left else 0) +
      (if e.SoundShock false then entropy e.right - entropy e.left else 0) +
      Drift.stationary (e.gapFront models R y v) := by
  cases kind : e.kind with
  | none =>
    simp [Entry.gapFront, Entry.SoundShock, kind, RunInput.Row.isResidual,
      FanReadout.extra, Drift.stationary]
  | some a =>
    rw [Entry.Legal, kind] at legal
    simp only [Entry.gapFront, Entry.SoundShock, kind, FanReadout.physical,
      RunInput.Row.isResidual, Drift.stationary, PassageWindow.family]
    generalize e.left = l at legal ⊢
    generalize e.right = r at legal ⊢
    cases legal with
    | shock drop _ dir =>
      rcases dir with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [drop]
    | rare rise _ _ iso law =>
      rcases law with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [rise.not_gt, iso]
    | stationary => simp

private theorem trace_physical (q : RunInput.Row) (x : ℝ) :
    Jump.trace q.physicalEntropyJumps x =
      ∑ i, if periodLift ((q.front i).x : Circle) ≤ x then
        (if RunInput.Row.isResidual (q.front i) then 0
          else entropy (q.front i).right - entropy (q.front i).left) else 0 := by
  let read := fun a : FrontConvergence.Front =>
    if periodLift (a.x : Circle) ≤ x then
      (if RunInput.Row.isResidual a then 0 else entropy a.right - entropy a.left) else 0
  have aux (l : List FrontConvergence.Front) :
      Jump.trace ((l.filter fun a => !RunInput.Row.isResidual a).map RunInput.Row.frontJump) x =
        (l.map read).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases h : RunInput.Row.isResidual a <;>
        simp [Jump.trace, read, RunInput.Row.frontJump, h] at ih ⊢ <;> exact ih
  rw [RunInput.Row.physicalEntropyJumps, aux, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem trace_contacts (q : RunInput.Row) (x : ℝ) :
    Jump.trace ((ContactRoster.contacts q).map fun a =>
      (⟨periodLift (a.x : Circle), a.σ⟩ : Jump)) x =
      ∑ i, if periodLift ((q.front i).x : Circle) ≤ x then Drift.stationary (q.front i) else 0 := by
  rw [Jump.trace, List.map_map]
  refine (ContactRoster.trace q x).trans ?_
  simp only [Jump.trace, Drift.jumps, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

private theorem trace_shocks (w : Bool) (x : ℝ) :
    Jump.trace (f.shockJumps w) x =
      ∑ i ∈ f.F.labels, if (f.x.entries i).SoundShock w then
        (if (f.entropyJump i).pos ≤ x then (f.entropyJump i).change else 0) else 0 := by
  rw [shockJumps, Jump.trace, List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, shockLabels, Finset.sum_filter]
  rfl

private theorem trace_append (a b : List Jump) (x : ℝ) :
    Jump.trace (a ++ b) x = Jump.trace a x + Jump.trace b x := by simp [Jump.trace]

/-- The physical row at the observation time, with the seam represented at
one. No error budget or bounds on the evaluation point are needed. -/
theorem physicalEntropyJumps_trace (s : ℝ) (fans : LineModels L) (x : ℝ) :
    Jump.trace (z.physicalRows s fans (s+t)).physicalEntropyJumps x =
      Jump.trace (f.shockJumps true ++ f.shockJumps false ++
        (ContactRoster.contacts (z.physicalRows s fans (s+t))).map fun a =>
          (⟨periodLift (a.x : Circle), a.σ⟩ : Jump)) x := by
  rw [physicalRows, f.timelineRow_eq, trace_physical, trace_append, trace_append,
    trace_contacts, f.trace_shocks, f.trace_shocks]
  let F := (f.F.withSpeeds f.v).move (t-f.u)
  let r : GapRow F f.x.entries (f.row fans.models fans.cone) :=
    gapLabels fans.models fans.cone F f.x.entries
  have sum (g : ℕ → ℝ) : ∑ i ∈ f.F.labels, g i = ∑ i, g (r.label i) := (r.sum g).symm
  rw [sum, sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have site : (f.entropyJump (r.label i)).pos =
      periodLift (((f.row fans.models fans.cone).front i).x : Circle) := by
    rw [r.site]
    simp only [entropyJump, FreeFlight.Scene.site, AddCircle.coe_fract]
    rfl
  rw [site]
  split
  · have row := Clock.tight f.depart.forget (d.script.safe d.scale f.depart.forget)
    exact split_entry _ fans.models fans.cone (gapLift L (F.x (r.label i))) (F.speed (r.label i))
      (row.legal _ (r.label i).property)
  · simp

/-- Terminal entropy formula including the active nonphysical fronts,
in the order used by `StripHistory.Observed.finish`. -/
theorem physicalRun_entropy_terminal (errors : z.PrefixErrors) {k : Factors}
    (hk : 1/2 ≤ k.defect) (s : ℝ) (fans : LineModels L) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    entropy ((z.physicalRun s).profile (s+t) x) =
      entropy ((z.physicalRun s).profile (s+t) 0) + Jump.trace
        (f.shockJumps true ++ f.shockJumps false ++
          ((ContactRoster.contacts (z.physicalRows s fans (s+t))).map fun a =>
            (⟨periodLift (a.x : Circle), a.σ⟩ : Jump)) ++
          ((f.extraTraces errors).active d.A.pos.le hk).noise) x := by
  rw [f.physicalRun_entropy errors hk s fans x hx, trace_append,
    f.physicalEntropyJumps_trace s fans x, ← trace_append]

end Driver.End.FlightAt
end Cycle
end PeriodicEuler
end
end
