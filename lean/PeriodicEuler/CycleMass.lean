-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleGaps
public import PeriodicEuler.CycleProjection
public import PeriodicEuler.SliceInitial

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Localize RunInput FrontConvergence

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {F : Scene ℕ} {f : Data} {x : Memory} {n i j : ℕ} {t : ℝ} {s : Pending}
    {u : Profile} {plan : Sampling.Plan m.F u} {ε δ : ℝ}

/-- Each live physical label contributes one occurrence to exactly one family. -/
def Entry.familySign (e : Entry) (k : Family) : Multiset ℝ :=
  match e.kind with
  | none => 0
  | some y => if y.1 = k then {y.2} else 0

def familyRoster (F : Scene ℕ) (f : Data) (k : Family) : Multiset ℝ :=
  ∑ i ∈ F.labels, (f i).familySign k

theorem familyRoster_mem {y : Family × ℝ} (hi : i ∈ F.labels)
    (kind : (f i).kind = some y) : y.2 ∈ familyRoster F f y.1 := by
  rw [familyRoster, ← Finset.add_sum_erase _ _ hi]
  exact Multiset.mem_add.mpr (.inl (by simp [Entry.familySign, kind]))

/-- A cut displays each occurrence exactly once, even for equal strengths. -/
theorem familyRoster_display {l : List ℕ} (nd : l.Nodup) (labels : l.toFinset = F.labels)
    (f : Data) (k : Family) :
    familyRoster F f k = roster (display F f l k) := by
  rw [familyRoster, ← labels]
  clear labels
  induction l with
  | nil => simp [display, roster]
  | cons i l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using fresh), ih rest]
    cases kind : (f i).kind with
    | none => simp [Entry.familySign, kind, display, roster]
    | some y =>
      by_cases same : y.1 = k <;> simp [Entry.familySign, kind, same, display, roster]

/-- The same multiset can be read from the scene strengths themselves.
Filtering acts on labels before the strengths are read. -/
theorem StateRow.familyRoster_eq {c : ℝ} (row : StateRow G base c ε F s f) (k : Family) :
    familyRoster F f k =
      (F.labels.filter fun i => ∃ σ, (f i).kind = some (k, σ)).val.map F.σ := by
  have eq (i : ℕ) (hi : i ∈ F.labels) : (f i).familySign k =
      if ∃ σ, (f i).kind = some (k, σ) then {F.σ i} else 0 := by
    rw [row.strength i hi]
    cases kind : (f i).kind with
    | none => simp [Entry.familySign, kind]
    | some y =>
      obtain ⟨a, σ⟩ := y
      simp [Entry.familySign, Entry.strength, kind]
  rw [familyRoster, Finset.sum_congr rfl eq, ← Finset.sum_filter, Finset.sum_eq_multiset_sum]
  symm
  exact (Multiset.sum_map_singleton _).symm.trans (by rw [Multiset.map_map]; rfl)

/-- Erase the incoming residual and wave. The fresh names carry the same
wave and a residual, and all other names keep their original entries. -/
theorem Ticket.Valid.family_mixed {e : Ticket} (h : e.Valid A)
    (mixed : e.physical = false) (k : Family) :
    familyRoster (e.after A) e.next k = familyRoster e.before e.trace k := by
  obtain ⟨y, jump, wave, names, output, out⟩ := h.extra mixed
  let rest := (e.before.labels.erase e.pair.1).erase e.pair.2
  have second : e.pair.2 ∈ e.before.labels.erase e.pair.1 :=
    Finset.mem_erase.mpr ⟨fun eq => h.incoming.faster.ne (congrArg e.before.speed eq),
      h.incoming.right⟩
  have old {i : ℕ} (hi : i ∈ rest) : i ∉ e.names := by
    rw [names]
    exact out.packet.old (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have apart : Disjoint rest e.names.toFinset :=
    Finset.disjoint_left.mpr fun _ hi hj => old hi (List.mem_toFinset.mp hj)
  have keep : (∑ i ∈ rest, (e.next i).familySign k) =
      ∑ i ∈ rest, (e.trace i).familySign k :=
    Finset.sum_congr rfl fun i hi => by rw [next, splice, ite_eq_right (old hi)]
  unfold familyRoster
  rw [← Finset.add_sum_erase _ _ h.incoming.left, ← Finset.add_sum_erase _ _ second]
  change (∑ i ∈ rest ∪ e.names.toFinset, (e.next i).familySign k) = _
  rw [Finset.sum_union apart, keep, add_comm, next, names, output]
  simp [Mixed.names, splice, Mixed.output, Entry.familySign, jump, wave, rest]

/-- Flights and arbitrarily many mixed crossings leave the family roster
of the most recent physical splice intact. Before the first such splice
the roster is the one at launch. -/
theorem Clock.prefix_family (prev : A.tracker.Prefix 1 n t x F s) (k : Family) :
    familyRoster F x.entries k =
      match (Ticket.steps x).getLast? with
      | none => familyRoster A.scene A.entries k
      | some e => familyRoster (e.after A) e.next k := by
  induction prev with
  | start => rfl
  | fly _ _ _ _ ih => exact ih
  | @replace n t x y F H s p prev hp rule loc ih =>
    obtain ⟨g, new, sol, rfl, rfl⟩ := rule
    let e : Ticket := ⟨t, F, p, x.entries, g, new⟩
    have live : e.Valid A :=
      ⟨⟨(prefix_history prev).started ⟨p,hp⟩, (prev.clock zero_le_one).2⟩,
        prev.pending.incoming p hp, sol, loc⟩
    change familyRoster (e.after A) e.next k =
      match ((x.log ++ [e]).filter Ticket.physical).getLast? with
      | none => familyRoster A.scene A.entries k
      | some a => familyRoster (a.after A) a.next k
    rw [List.filter_append]
    cases phys : e.physical with
    | false =>
      rw [live.family_mixed phys]
      simpa [phys, Ticket.steps] using ih
    | true => simp [phys]

theorem Clock.initial_roster
    (launch : ∃ l, LaunchSpeeds.Initial m plan j ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l) (k : Family) :
    familyRoster A.scene A.entries k = roster (plan.initialStage j ε k) := by
  obtain ⟨l, init, scene, entries⟩ := launch
  rw [scene, entries, ← initial_display init]
  exact familyRoster_display List.nodup_range (List.toFinset_range _) _ _

namespace Reel
variable (r : Reel A x) (prev : A.tracker.Prefix 1 n t x F s)
include prev

theorem last_roster {init : Family → List Crossings.Front}
    (start : ∀ k, familyRoster A.scene A.entries k = roster (init k)) (k : Family) :
    familyRoster F x.entries k = roster (r.stages init x.size k) := by
  rw [Clock.prefix_family prev, List.getLast?_eq_getElem?]
  cases len : x.size with
  | zero =>
    have nil : Ticket.steps x = [] := List.length_eq_zero_iff.mp len
    rw [nil]
    exact start k
  | succ i =>
    have hi : i < x.size := by omega
    have index : (Ticket.steps x).length - 1 = i := by
      change x.size - 1 = i
      omega
    rw [index, List.getElem?_eq_getElem hi, stages, dite_eq_left hi]
    have ord := (r.cut i hi).order_after (r.tape.valid_at hi).1
    exact familyRoster_display ord.unique ord.labels _ _

variable (launch : ∃ l, LaunchSpeeds.Initial m plan j ε δ l ∧
  A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
include launch

theorem prefix_roster (k : Family) :
    familyRoster F x.entries k = roster (r.stages (plan.initialStage j ε) x.size k) :=
  r.last_roster prev (Clock.initial_roster launch) k

/-- The same projection applies at every point of the subsequent flight. -/
theorem flight_roster (v : Speed) (h : ℝ) (k : Family) :
    familyRoster ((F.withSpeeds v).move h) x.entries k =
      roster (r.stages (plan.initialStage j ε) x.size k) :=
  r.prefix_roster prev launch k

/-- Read the cyclic word in any cut of the moving scene. -/
theorem flight_family {v : Speed} {h : ℝ} {ids : List ℕ}
    (nd : ids.Nodup) (labels : ids.toFinset = ((F.withSpeeds v).move h).labels)
    (k : Family) :
    (↑(Physical.family x.entries ids k) : Multiset ℝ) =
      roster (r.stages (plan.initialStage j ε) x.size k) := by
  rw [← r.flight_roster prev launch v h, familyRoster_display nd labels]
  clear labels nd
  apply congrArg (fun l : List ℝ => (↑l : Multiset ℝ))
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases kind : (x.entries i).kind with
    | none => simpa [Physical.family, Physical.waves, display, kind] using ih
    | some y =>
      by_cases eq : y.1 = k <;>
        simpa [Physical.family, Physical.waves, display, kind, eq] using ih

theorem marks (i : ℕ) (hi : i ∈ F.labels) (y : Family × ℝ)
    (kind : (x.entries i).kind = some y) :
    ∃ z ∈ r.stages (plan.initialStage j ε) x.size y.1, z.σ = y.2 := by
  have mem := familyRoster_mem (F := F) hi kind
  rw [r.prefix_roster prev launch] at mem
  exact List.mem_map.mp (Multiset.mem_coe.mp mem)

theorem current {D Δ : ℝ} {v : PrefixBook.Read Memory}
    {a : PathLedger.Physical plan j A.D.p D Δ}
    (agree : a.d.stage a.n = r.stages (plan.initialStage j ε) x.size)
    (states : Inside (closedBall base (v.radius x)) F x.entries) :
    Clock.Current A v x F a := by
  refine ⟨states, ?_⟩
  intro i hi y kind _
  rw [agree]
  exact r.marks prev launch i hi y kind

end Reel

variable {L : LineSolver G base}

theorem familyRoster_mass (F : Scene ℕ) (f : Data) (k : Family) :
    UnitInteractions.mass (familyRoster F f k) =
      ∑ i ∈ F.labels, UnitInteractions.mass ((f i).familySign k) := by
  let mass : Multiset ℝ →+ ℝ :=
    ⟨⟨UnitInteractions.mass, by simp [UnitInteractions.mass]⟩, UnitInteractions.mass_add⟩
  exact map_sum mass (fun i => (f i).familySign k) F.labels

private theorem Entry.gap_sound (e : Entry) (models : LineFans L) (R z v : ℝ) :
    (e.gapFront models R z v).sound =
      UnitInteractions.mass (e.familySign .fast) + UnitInteractions.mass (e.familySign .slow) := by
  cases kind : e.kind with
  | none => simp [gapFront, kind, Front.sound, FanReadout.extra, familySign, UnitInteractions.mass]
  | some y =>
    rw [gapFront, kind]
    change (FanReadout.physical models ⟨z, e.left, e.right, y⟩ v).sound = _
    rw [FanReadout.physical_sound]
    obtain ⟨k, σ⟩ := y
    cases k <;> simp [familySign, kind, UnitInteractions.mass]

private theorem Entry.gap_contact (e : Entry) (models : LineFans L) (R z v : ℝ)
    (legal : e.Legal G base ε) :
    contact (e.gapFront models R z v) = UnitInteractions.mass (e.familySign .contact) := by
  cases kind : e.kind with
  | none => simp [gapFront, kind, contact, FanReadout.extra, familySign, UnitInteractions.mass]
  | some y =>
    rw [gapFront, kind]
    rw [Legal, kind] at legal
    change contact (FanReadout.physical models ⟨z, e.left, e.right, y⟩ v) = _
    rw [FanReadout.physical_contact legal]
    by_cases eq : y.1 = .contact <;> simp [familySign, kind, eq, UnitInteractions.mass]

private theorem Entry.gap_extra (e : Entry) (models : LineFans L) (R z v : ℝ) :
    (e.gapFront models R z v).extra = if e.kind = none then dist e.left e.right else 0 := by
  cases kind : e.kind with
  | none => simp [gapFront, kind, Front.extra, FanReadout.extra]
  | some y =>
    rw [gapFront, kind, ite_eq_right (by simp)]
    exact FanReadout.physical_extra (models := models) (f := ⟨z, e.left, e.right, y⟩) (v := v)

private theorem gapRow_sum (models : LineFans L) (R : ℝ) (F : Scene ℕ) (f : Data)
    (read : Front → ℝ) (g : ℕ → ℝ)
    (atLabel : ∀ i ∈ F.labels, read ((f i).gapFront models R (gapLift L (F.x i)) (F.speed i)) = g i) :
    ∑ i, read ((gapRow models R F f).front i) = ∑ i ∈ F.labels, g i :=
  ((gapLabels models R F f).sum fun i =>
    read ((f i).gapFront models R (gapLift L (F.x i)) (F.speed i))).trans
      (Finset.sum_congr rfl atLabel)

theorem gapRow_sound (models : LineFans L) (R : ℝ) (F : Scene ℕ) (f : Data) :
    ∑ i, ((gapRow models R F f).front i).sound =
      UnitInteractions.mass (familyRoster F f .fast) +
      UnitInteractions.mass (familyRoster F f .slow) := by
  rw [familyRoster_mass, familyRoster_mass, ← Finset.sum_add_distrib]
  exact gapRow_sum models R F f Front.sound _ fun i _ => (f i).gap_sound _ _ _ _

theorem gapRow_contacts (models : LineFans L) (R : ℝ)
    (legal : ∀ i ∈ F.labels, (f i).Legal G base ε) :
    ∑ i, contact ((gapRow models R F f).front i) =
      UnitInteractions.mass (familyRoster F f .contact) := by
  rw [familyRoster_mass]
  exact gapRow_sum models R F f contact _ fun i hi => (f i).gap_contact _ _ _ _ (legal i hi)

def residualLabels (F : Scene ℕ) (f : Data) := F.labels.filter fun i => (f i).kind = none

theorem gapRow_extras (models : LineFans L) (R : ℝ) (F : Scene ℕ) (f : Data) :
    ∑ i, ((gapRow models R F f).front i).extra =
      ∑ i ∈ residualLabels F f, dist (f i).left (f i).right := by
  rw [residualLabels, Finset.sum_filter]
  exact gapRow_sum models R F f Front.extra _ fun i _ => (f i).gap_extra _ _ _ _

/-- No restrictions on the flight time or speed are needed for these two
equalities. The scene's live labels and entries are constant in flight. -/
theorem Reel.runAt_masses (r : Reel A x) (prev : A.tracker.Prefix 1 n t x F s)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
    {d : Diagram} {N : ℕ} {start τ : ℝ} (U : Flow)
    (obs : (d.observe N start τ).val = x.size)
    (agree : d.stage x.size = r.stages (plan.initialStage j ε) x.size)
    (models : LineFans L) (R : ℝ) (v : Speed) (h : ℝ) :
    let q := gapRow models R ((F.withSpeeds v).move h) x.entries
    (∑ i, (q.front i).sound) = (d.runAt N start U).sound τ ∧
    (∑ i, contact (q.front i)) = (d.runAt N start U).contacts τ := by
  obtain ⟨η, row⟩ := (Clock.invariant prev).2.2
  have mass (k : Family) :
      UnitInteractions.mass (familyRoster ((F.withSpeeds v).move h) x.entries k) =
        Crossings.mass (d.stage (d.observe N start τ) k) := by
    rw [obs, agree, r.flight_roster prev launch, mass_roster]
  dsimp only
  rw [gapRow_sound, gapRow_contacts (F := (F.withSpeeds v).move h) (ε := η) models R row.legal,
    mass, mass, mass]
  exact ⟨rfl, rfl⟩

/-- Only the active residuals need birth indices. A single visit on each
of the corresponding paths suffices to account for this slice. -/
structure ErrorMap (F : Scene ℕ) (f : Data) (b : Finiteness.Book) where
  birth : ℕ → ℕ
  distinct : InjOn birth (residualLabels F f : Set ℕ)
  traced : ∀ i ∈ residualLabels F f, birth i < b.n ∧
    ∃ j ≤ (b.error (birth i)).last, dist (f i).left (f i).right ≤ (b.error (birth i)).size j

namespace ErrorMap
variable {b : Finiteness.Book} (e : ErrorMap F f b)

def flight (v : Speed) (h : ℝ) : ErrorMap ((F.withSpeeds v).move h) f b :=
  ⟨e.birth, e.distinct, e.traced⟩

include e

theorem le_nonphysical (positive : ∀ i < b.n, 0 ≤ (b.error i).size 0) :
    ∑ i ∈ residualLabels F f, dist (f i).left (f i).right ≤ b.nonphysical := by
  have peak (p : Finiteness.Path) {j : ℕ} (hj : j ≤ p.last) : p.size j ≤ p.peak :=
    Finset.le_sup' p.size (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have sub : (residualLabels F f).image e.birth ⊆ Finset.range b.n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (e.traced j hj).1
  calc
    _ ≤ ∑ i ∈ (residualLabels F f).image e.birth, (b.error i).peak := by
      rw [Finset.sum_image e.distinct]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨j, hj, le⟩ := (e.traced i hi).2
      exact le.trans (peak _ hj)
    _ ≤ b.nonphysical := Finset.sum_le_sum_of_subset_of_nonneg sub fun i hi _ =>
      (positive i (Finset.mem_range.mp hi)).trans (peak _ (Nat.zero_le _))

theorem extra {l : Finiteness.Limits} {C Δ θ : ℝ}
    (bounds : PrefixBook.Bounds b l C Δ ε θ)
    (positive : ∀ i < b.n, 0 ≤ (b.error i).size 0) (models : LineFans L) (R : ℝ) :
    ∑ i, ((gapRow models R F f).front i).extra ≤ ε := by
  rw [gapRow_extras]
  have le := (e.le_nonphysical positive).trans bounds.errors
  have nn := (Finset.sum_nonneg (fun _ _ => dist_nonneg)).trans le
  exact le.trans (half_le_self (by linarith only [nn]))

end ErrorMap

namespace Driver
variable (p : Driver m plan j) (prev : p.A.tracker.Prefix 1 n t x F ∅)
    (r : Reel p.A x) {d : Diagram} {N : ℕ} {start τ : ℝ}
    (obs : (d.observe N start τ).val = x.size)
    (agree : d.stage x.size = r.stages (plan.initialStage j (plan.η j)) x.size)
    (errors : ErrorMap F x.entries (p.read.book x))

include prev obs agree errors

/-- The three numerical premises of `StateRow.gapData` on a flight.
The same prefix supplies both the book bound and nonnegativity of
all paths, including any whose birth indices are unused on this row. -/
theorem flight_masses (models : LineFans L) (R : ℝ) (U : Flow) (v : Speed) (h : ℝ) :
    let q := gapRow models R ((F.withSpeeds v).move h) x.entries
    (∑ i, (q.front i).sound) = (d.runAt N start U).sound τ ∧
    (∑ i, contact (q.front i)) = (d.runAt N start U).contacts τ ∧
    (∑ i, (q.front i).extra) ≤ p.A.ε := by
  obtain ⟨sound, contacts⟩ := r.runAt_masses prev p.launched U obs agree models R v h
  have evidence := p.script.ledger.evidence p.scale prev
  exact ⟨sound, contacts, (errors.flight v h).extra (evidence.bounds p.scale)
    evidence.positive models R⟩

/-- An ordinary observation strictly after launch, before any new arrival.
This includes the final clear flight. -/
theorem gapData {v : Speed} {h : ℝ} {a : State} {U : Flow}
    (tune : SafeAdjustment G p.A.c p.γ p.A.ε F x.entries v)
    (pos : 0 < h) (clear : (F.withSpeeds v).Clear h)
    (profile : U τ = gapFlow (F.withSpeeds v) x.entries a h)
    (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models p.A.domain R p.A.c p.A.ε (d.runAt N start U) τ
      (gapRow models R ((F.withSpeeds v).move h) x.entries) := by
  have safe := p.script.safe p.scale prev
  have row := (Clock.tight prev safe).fly_clear tune.adjustment pos.le clear
  have distinct : InjOn (fun i => ((F.withSpeeds v).move h).site i 0) (F.labels : Set ℕ) := by
    simp only [Scene.move_site_zero]
    exact tune.adjustment.regular.separated.injective (clear h ⟨pos, le_rfl⟩)
  obtain ⟨sound, contacts, extra⟩ := p.flight_masses prev r obs agree errors models R U v h
  exact row.gapData (a := a) distinct models R safe.1 tune.fits
    (fun i hi => (tune.adjustment.small i hi).le) profile sound contacts extra

end Driver

end Cycle
end PeriodicEuler
end
end
