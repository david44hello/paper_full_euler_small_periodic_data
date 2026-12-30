-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalHistory
public import PeriodicEuler.SpatialRun
public import PeriodicEuler.StripProduct
public import PeriodicEuler.CycleContact

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace ShortContacts

open Crossings
open PrefixLink.CrossingGeometry (Diagram)
open AssignedStrips (Run Event)
open EntropyStep (Jump)
open StripHistory (Matches Replacements live)

set_option autoImplicit false

/-! Lemma 4.8. Follow the signed contact list across the physical events
in order, including events at the same time. Only the matching of the
incoming strip segments is supplied by the two strips. -/

variable {d : Diagram} {i j n N : ℕ} {s t : List Front}

/-- Read a front in physical coordinates, with the seam at one. -/
def jump (f : Front) : Jump := ⟨periodLift (f.x : Circle), f.σ⟩

def contacts (s : List Front) := s.map jump

def stage (d : Diagram) (i : ℕ) := contacts (d.stage i .contact)

theorem jump_rep (f : Front) : jump f.rep = jump f := by
  simp only [jump, Front.rep, AddCircle.coe_fract]

theorem contacts_same (h : Same s t) : (contacts s).Perm (contacts t) := by
  simpa only [contacts, List.map_map, Function.comp_def, jump_rep] using
    (List.Perm.map jump h)

theorem trace_contacts (s : List Front) (x : ℝ) :
    Jump.trace (contacts s) x = ContactRoster.partialSum s x := by
  rw [Jump.trace, contacts, List.map_map]
  rfl

theorem trace_same (h : Same s t) (x : ℝ) :
    Jump.trace (contacts s) x = Jump.trace (contacts t) x := by
  rw [trace_contacts, trace_contacts, ContactRoster.same h]

/-- An absent contact contributes no entry, even at a compound site. -/
theorem contacts_packet (x : ℝ) {p : List ℝ} {a : ℝ}
    (h : (p : Multiset ℝ) = UnitInteractions.front a) :
    contacts (packet x p) = live (periodLift (x : Circle)) a := by
  have perm : p.Perm (InitialFans.single a) :=
    Multiset.coe_eq_coe.mp (h.trans (InitialFans.single_coe a).symm)
  have eq : p = InitialFans.single a := by
    by_cases ha : a = 0 <;> simpa [InitialFans.single, ha] using perm
  rw [eq]
  by_cases ha : a = 0 <;> simp [contacts, packet, InitialFans.single, jump, live, ha]

/-- Both permutations use precisely the bystanders at the end of the flight. -/
theorem step (layout : d.Layout N) (hi : i < N)
    (fixed : ∀ f ∈ d.paths i .contact, f.x (d.dt i) = f.x 0) (lab : d.Labels i) :
    (stage d i).Perm (live (periodLift (d.site i : Circle)) (d.event i).k ++
      contacts (d.change i .contact).rest) ∧
    (stage d (i+1)).Perm (live (periodLift (d.site i : Circle)) (d.event i).l ++
      contacts (d.change i .contact).rest) := by
  have flight : d.start i .contact = d.finish i .contact := by
    apply List.map_congr_left
    intro f hf
    simp only [snapshot, fixed f hf]
  have before := contacts_same (layout.launch i hi .contact).same
  rw [flight] at before
  have hin := before.trans (contacts_same (d.before i .contact))
  have hout := (contacts_same (layout.after hi .contact)).symm
  have app (l r : List Front) : contacts (l ++ r) = contacts l ++ contacts r :=
    List.map_append
  rw [Change.before, app, contacts_packet _ lab.k] at hin
  rw [Change.after, app, contacts_packet _ lab.l] at hout
  exact ⟨hin, hout⟩

variable {D E : Run} {σ : AssignedStrips.Segment D → ℝ} {τ : AssignedStrips.Segment E → ℝ}
  {xs : List (Event D E)} {Ω : Set State} {δ L : ℝ}

/-- Each strip event keeps its own physical index, also when the change
vanishes or the same site is visited again. -/
def events (d : Diagram) (xs : List (Event D E)) (start : ℕ := 0) :
    List (Jump × Event D E) :=
  (xs.zipIdx start).map fun z =>
    (Drift.change d.history (fun k => d.site k) z.2, z.1)

@[simp] theorem length_events (d : Diagram) (xs : List (Event D E)) (j : ℕ) :
    (events d xs j).length = xs.length := by simp [events]

theorem getElem_events (d : Diagram) (hi : i < xs.length) :
    (events d xs)[i]'(by simpa using hi) =
      (⟨periodLift (d.site i : Circle), (d.event i).l - (d.event i).k⟩, xs[i]) := by
  simp only [events, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  rfl

theorem events_take (d : Diagram) (xs : List (Event D E)) (n : ℕ) :
    events d (xs.take n) = (events d xs).take n := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [events, List.getElem_map, List.getElem_zipIdx, List.getElem_take]

theorem events_ofFn (d : Diagram) (f : Fin n → Event D E) :
    events d (List.ofFn f) = List.ofFn (fun i : Fin n =>
      (⟨periodLift (d.site i : Circle), (d.event i).l - (d.event i).k⟩, f i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [events, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add]
  rfl

@[simp] theorem events_snd (d : Diagram) (xs : List (Event D E)) (j : ℕ) :
    (events d xs j).map Prod.snd = xs := by
  rw [events, List.map_map]
  exact List.zipIdx_map_fst _ _

theorem events_fst (d : Diagram) (xs : List (Event D E)) :
    (events d xs).map Prod.fst =
      (List.range xs.length).map (Drift.change d.history (fun k => d.site k)) := by
  rw [events, List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 xs, List.map_map]
  rfl

theorem wItems_events (d : Diagram) (xs : List (Event D E)) (τ : AssignedStrips.Segment E → ℝ) :
    AssignedStrips.wItems τ (events d xs) = xs.flatMap (fun a => a.w τ) := by
  exact (List.flatMap_map Prod.snd (fun a : Event D E => a.w τ) (events d xs)).symm.trans
    (by rw [events_snd])

theorem zItems_events (d : Diagram) (xs : List (Event D E)) (σ : AssignedStrips.Segment D → ℝ) :
    AssignedStrips.zItems σ (events d xs) = xs.flatMap (fun a => a.z σ) := by
  exact (List.flatMap_map Prod.snd (fun a : Event D E => a.z σ) (events d xs)).symm.trans
    (by rw [events_snd])

/-- The remaining events of a prefix, starting at stage j. Matching is
indexed by the occurrence in the list, so equal events need no uniqueness. -/
theorem replacementsFrom (layout : d.Layout N) (hn : n ≤ N)
    (fixed : ContactRoster.Fixed d n) (labels : ∀ i < n, d.Labels i)
    (resolve : ∀ i < n, PrefixLink.Resolution Ω δ L (d.event i))
    (stop : j + xs.length = n)
    (matchIn : ∀ i (hi : i < xs.length), Matches (d.event (j+i)) (xs[i].interaction σ τ)) :
    Replacements Ω δ L σ τ (stage d j) (events d xs j) (stage d n) := by
  induction xs generalizing j with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at stop
    rw [stop]
    exact .nil _
  | cons a xs ih =>
    rw [List.length_cons] at stop
    have lt : j < n := by omega
    obtain ⟨hin, hout⟩ := step layout (lt.trans_le hn) (fixed j lt) (labels j lt)
    have head : Matches (d.event j) (a.interaction σ τ) := matchIn 0 (by simp)
    refine .step (resolve j lt) head hin hout (ih (j := j+1) (by omega) ?_)
    intro i hi
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact matchIn (i+1) (by simpa using hi)

/-- The contact field of an observation after the first n physical events. -/
theorem replacements (layout : d.Layout N) (hn : n ≤ N)
    (fixed : ContactRoster.Fixed d n) (labels : ∀ i < n, d.Labels i)
    (resolve : ∀ i < n, PrefixLink.Resolution Ω δ L (d.event i))
    (len : xs.length = n)
    (matchIn : ∀ i (hi : i < xs.length), Matches (d.event i) (xs[i].interaction σ τ)) :
    Replacements Ω δ L σ τ (stage d 0) (events d xs) (stage d n) := by
  refine replacementsFrom layout hn fixed labels resolve (by simpa using len) ?_
  simpa only [Nat.zero_add] using matchIn

theorem ofControl {A K v C : ℝ} (ctrl : StripProduct.Control d N A K v C)
    (hn : n ≤ N) (fixed : ContactRoster.Fixed d n)
    (resolve : ∀ i < n, PrefixLink.Resolution Ω δ L (d.event i))
    (len : xs.length = n)
    (matchIn : ∀ i (hi : i < xs.length), Matches (d.event i) (xs[i].interaction σ τ)) :
    Replacements Ω δ L σ τ (stage d 0) (events d xs) (stage d n) :=
  replacements ctrl.layout hn fixed (fun i hi => ctrl.labels i (hi.trans_le hn))
    resolve len matchIn

variable {G : Gas} {base : State} {m : GasSolver G base} {p : PhysicalEvents.Box m}
  {r : OneStep.Run} {C b l : ℝ}

theorem ofLog (layout : d.Layout N) (fixed : ContactRoster.Fixed d N)
    (log : BinaryChoice.Log p d N) (hn : n ≤ N) (len : xs.length = n)
    (matchIn : ∀ i (hi : i < xs.length), Matches (d.event i) (xs[i].interaction σ τ)) :
    Replacements (closedBall base p.d) (2*p.d) p.L σ τ
      (stage d 0) (events d xs) (stage d n) :=
  replacements layout hn (fun i hi => fixed i (hi.trans_le hn))
    (fun i hi => log.labels i (hi.trans_le hn))
    (fun i hi => log.resolution i (hi.trans_le hn)) len matchIn

/-- The same recorded binary meetings provide both the labels and the
physical or simplified resolutions, with no additional bootstrap assumptions. -/
theorem ofSpatialRun (run : SpatialRun p d r C b l) (hn : n ≤ r.last)
    (len : xs.length = n)
    (matchIn : ∀ i (hi : i < xs.length), Matches (d.event i) (xs[i].interaction σ τ)) :
    Replacements (closedBall base p.d) (2*p.d) p.L σ τ
      (stage d 0) (events d xs) (stage d n) :=
  ofLog run.layout run.fixed run.events.some hn len matchIn

/-- A list can be supplied for a longer run. Matching is required only
up to the observation, with no conditions on the unused suffix. -/
theorem ofSpatialRun_take (run : SpatialRun p d r C b l) (hn : n ≤ r.last)
    (len : n ≤ xs.length) (matchIn : ∀ i (hi : i < n),
      Matches (d.event i) ((xs[i]'(hi.trans_le len)).interaction σ τ)) :
    Replacements (closedBall base p.d) (2*p.d) p.L σ τ
      (stage d 0) ((events d xs).take n) (stage d n) := by
  rw [← events_take]
  refine ofSpatialRun run hn (List.length_take_of_le len) ?_
  intro i hi
  rw [List.getElem_take]
  exact matchIn i (by simpa only [List.length_take_of_le len] using hi)

/-- Direct form for one assigned event per index of the physical prefix. -/
theorem ofSpatialRun_ofFn (run : SpatialRun p d r C b l) (hn : n ≤ r.last)
    (f : Fin n → Event D E)
    (matchIn : ∀ i : Fin n, Matches (d.event i) ((f i).interaction σ τ)) :
    Replacements (closedBall base p.d) (2*p.d) p.L σ τ (stage d 0)
      (List.ofFn fun i : Fin n =>
        (⟨periodLift (d.site i : Circle), (d.event i).l - (d.event i).k⟩, f i)) (stage d n) := by
  rw [← events_ofFn]
  refine ofSpatialRun run hn List.length_ofFn ?_
  intro i hi
  rw [List.getElem_ofFn]
  exact matchIn _

/-! At the cuts, compare the list with the sampled launch and with the
actual fronts on the observed row. Zero stationary entries on a row can
come from moving fronts or from contacts with zero entropy change. -/

theorem contacts_row (q : RunInput.Row) :
    contacts (ContactRoster.contacts q) =
      (Drift.jumps q Drift.stationary).filter (fun a => decide (a.change ≠ 0)) := by
  have filter (l : List Front) :
      (l.filter (fun f => decide (f.σ ≠ 0))).map jump =
        (l.map jump).filter (fun a => decide (a.change ≠ 0)) := by
    rw [List.filter_map]
    rfl
  rw [contacts, ContactRoster.contacts, filter, List.map_ofFn]
  rfl

theorem stage_row {q : RunInput.Row} (h : Same (d.stage i .contact) (ContactRoster.contacts q)) :
    (stage d i).Perm ((Drift.jumps q Drift.stationary).filter (fun a => decide (a.change ≠ 0))) := by
  rw [← contacts_row]
  exact contacts_same h

theorem trace_row {q : RunInput.Row} (h : Same (d.stage i .contact) (ContactRoster.contacts q))
    (x : ℝ) : Jump.trace (stage d i) x = Jump.trace (Drift.jumps q Drift.stationary) x := by
  rw [stage, trace_same h, trace_contacts, ContactRoster.trace]

/-- After reading the stage, only the moving part of the row remains
to be split into shocks and nonphysical jumps. -/
theorem row_entropy {q : RunInput.Row} {t x₀ ε : ℝ} (row : q.Represents r t x₀ C ε)
    (h : Same (d.stage i .contact) (ContactRoster.contacts q))
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    entropy (r.profile t x) = entropy (r.profile t 0) +
      Jump.trace (Drift.jumps q Drift.moving ++ stage d i) x := by
  have app (a b : List Jump) : Jump.trace (a ++ b) x = Jump.trace a x + Jump.trace b x := by
    simp [Jump.trace]
  rw [row.trace entropy x hx, app, trace_row h]
  simp only [Jump.trace, RunInput.Row.jumps, Drift.jumps, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by split <;> simp [Drift.moving]

section Driver
open Localize

variable {u : Profile} {plan : Sampling.Plan m.F u} {a : Cycle.Driver m plan j}
  (z : a.End)

/-- The driver's own tracks and log suffice for every prefix. -/
theorem ofDriver (hn : n ≤ z.data.size) (len : xs.length = n)
    (matchIn : ∀ i (hi : i < xs.length), Matches (z.drawing.event i) (xs[i].interaction σ τ)) :
    Replacements (closedBall base a.A.D.p.d) (2*a.A.D.p.d) a.A.D.p.L σ τ
      (stage z.drawing 0) (events z.drawing xs) (stage z.drawing n) := by
  refine ofLog z.tracks.layout ?_ z.tracks.log hn len matchIn
  intro i hi f hf
  exact z.tracks.stationary hi hf _ ⟨sub_nonneg.mpr (z.tracks.layout.forward i hi), le_rfl⟩

/-- At the initial cut the list is in launch order, with no permutation. -/
theorem driver_start :
    stage z.drawing 0 = (plan.initialStage j (plan.η j) .contact).map
      (fun f => (⟨periodLift (f.x : Circle), f.σ⟩ : Jump)) := by
  rw [stage, show z.drawing.stage 0 = _ from z.tracks.start]
  rfl

/-- The prefix length is read from the physical clock of this same run. -/
theorem driver_at (s t : ℝ) (len : xs.length = ((z.physicalRun s).stage t).val)
    (matchIn : ∀ i (hi : i < xs.length), Matches (z.drawing.event i) (xs[i].interaction σ τ)) :
    Replacements (closedBall base a.A.D.p.d) (2*a.A.D.p.d) a.A.D.p.L σ τ
      (stage z.drawing 0) (events z.drawing xs)
      (stage z.drawing ((z.physicalRun s).stage t)) :=
  ofDriver z (Nat.le_of_lt_succ ((z.physicalRun s).stage t).isLt) len matchIn

theorem driver_finish {L : LineSolver G base} (models : LineModels L) {s t : ℝ}
    (ht : z.OrdinaryTime (t-s)) (x : ℝ) :
    Jump.trace (stage z.drawing ((z.physicalRun s).stage t)) x =
      Jump.trace (Drift.jumps (z.physicalRows s models t) Drift.stationary) x :=
  trace_row (z.contacts s models ht) x

end Driver
end ShortContacts
end PeriodicEuler
end
end
