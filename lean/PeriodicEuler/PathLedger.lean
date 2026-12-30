-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BinaryChoice
public import PeriodicEuler.MixedLoad
public import PeriodicEuler.RareLoad
public import PeriodicEuler.PrefixBook

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace PathLedger

open PrefixLink.CrossingGeometry Finiteness LocalGeneration TransverseGeneration TurnCount
open BornTags BornTags.History Metric
open scoped Classical
set_option autoImplicit false

/-! Lemma 2.5 on one branch. The diagram counts physical replacements only.
The marked rows carry signs until projection to the book. A separate clock
locates mixed replacements, including those on the final partial flight. -/

variable {G : Gas} {base : State} {m : GasSolver G base} {p : PhysicalEvents.Box m}
  {u : Profile} {plan : Sampling.Plan m.F u} {k i n : ℕ} {D Δ ε θ R C : ℝ}
  {h : History} {x : Extras} {l : Finiteness.Limits}

/-- The bystanders of the signed edit and of the diagram have the same
strength multiset by cancellation. This also recovers the terminal row,
which need not have a subsequent launch. -/
theorem signed_rows (updates : h.Updates n C) (layout : h.d.Layout n)
    (initial : h.row 0 = firstRow h.d)
    (labels : ∀ i < n, h.d.Labels i)
    (split : ∀ i < n, (h.d.event i).z = 0 →
      h.d.output i (h.d.secondary i) = ↑(InitialFans.split h.ε (h.d.event i).v))
    (hi : i ≤ n) :
    Roster.values (h.row i) = h.d.history.sounds i + h.d.history.contacts i := by
  induction i with
  | zero => rw [initial, firstRow_values]
  | succ i ih =>
    have live := updates.live hi
    have pat := live.pattern (updates.solver i hi)
    obtain ⟨rest, pre, post⟩ := updates.step i hi
    obtain ⟨w, before, after⟩ :=
      SignedStep.of_layout layout hi (labels i hi) live (split i hi)
    have eq := ih (Nat.le_of_succ_le hi)
    rw [pre, values_add, Tags.signed_in _ pat, before] at eq
    rw [post, values_add, Tags.signed_out _ _ _ pat, after, add_left_cancel eq]

/-- One common coefficient for the physical solver and physical relative
speeds. The ledger coefficient D may be larger. Initial measurements and
the sampling error refer to the data before splitting. -/
structure Physical (plan : Sampling.Plan m.F u) (k : ℕ) (p : PhysicalEvents.Box m)
    (D Δ : ℝ) where
  d : Diagram
  n : ℕ
  log : BinaryChoice.Log p d n
  layout : d.Layout n
  start : d.stage 0 = plan.initialStage k log.ε
  row : ℕ → List (ℕ × Crossings.Track)
  parents : ℕ → ℕ × ℕ
  family : ℕ → Family
  first : signedRow (row 0) = firstRow d
  sites : (sequential d log.ε (fun i => signedRow (row i)) parents).Sites row n
  paths : ∀ i < n, ∀ q, ((row i).filter (fun z => decide (family z.1 = q))).map
    Prod.snd = d.paths i q
  C : ℝ
  α : ℝ
  κ : ℝ
  γ : ℝ
  scale : OneStep.Scale α κ γ
  solver : 44 * p.L ^ 2 ≤ C
  gain : 64 * C ^ 2 ≤ γ
  sound : (m.F.measurements u).1.total ≤ α
  contacts : (m.F.measurements u).2 ≤ κ
  accuracy : PrefixLink.samplingError plan.W plan.coeff (plan.η k) ≤ α^2 / 2
  size : 2 * α + (2 * κ + α^2) ≤ Δ
  coefficient : 4 * C ^ 2 ≤ D
  move : ∀ i < n, 0 < d.dt i → ∃ v, 0 < v ∧ d.Motion v C i

namespace Physical

variable (a : Physical plan k p D Δ)

def history : History :=
  sequential a.d a.log.ε (fun i => signedRow (a.row i)) a.parents

def book (x : Extras) := a.history.book a.n x

/-- Only the stage-indexed sound and contact masses are used here. No
observation map or time-dependent profile is required for this prefix. -/
def run := a.d.toRun a.n (fun _ => 0) 0

theorem constants : PrefixLink.Constants p.L (2*p.d) a.C a.γ :=
  ⟨p.scale, a.solver, a.gain⟩

theorem execution : a.d.Execution a.run (closedBall base p.d) (2*p.d) p.L a.C a.α a.κ :=
  ⟨a.layout, a.d.reads_toRun _ _ _, a.log.labels, fun i hi _ => a.log.resolution i hi,
    fun i hi dt _ => a.move i hi dt⟩

theorem sample : a.run.Sample (m.F.measurements u).1.total (m.F.measurements u).2
    (a.α^2 / 2) :=
  (plan.packets (plan.initialFans k a.log.mesh a.start)
    (Diagram.physical a.layout a.log.labels a.execution.reads)).sample a.accuracy

theorem control : ∃ v, StripProduct.Control a.d a.n (2*a.α) (2*a.κ + a.α^2) v a.C :=
  StripProduct.Control.of_execution a.execution a.scale a.constants
    a.sound a.contacts le_rfl a.sample

theorem updates : a.history.Updates a.n a.C := by
  apply a.sites.updates (sequential_allocated _ _ _ _ _) _ a.log.binary
    (fun i hi => (a.log.resolution i hi).solver p.scale a.solver)
  have init := firstRow_nodup a.d
  rw [← a.first, signedRow, Multiset.map_coe, List.map_map, Multiset.coe_nodup] at init
  exact init

theorem values (hi : i ≤ a.n) :
    Roster.values (a.history.row i) = a.d.history.sounds i + a.d.history.contacts i :=
  signed_rows a.updates a.layout a.first a.log.labels a.log.fan hi

theorem mass (hi : i ≤ a.n) : UnitInteractions.mass (Roster.values (a.history.row i)) ≤ Δ := by
  obtain ⟨_, ctrl⟩ := a.control
  obtain ⟨sound, contacts⟩ := ctrl.caps i hi
  rw [a.values hi]
  simp only [Diagram.history, UnitInteractions.mass_add, mass_roster]
  exact (add_le_add sound contacts).trans a.size

theorem total (x : Extras) (hi : i ≤ a.n) :
    UnitInteractions.mass (Roster.values ((a.book x).live i)) ≤ Δ := by
  simpa [book, History.book, UnitInteractions.mass, Roster.values, magnitudes] using a.mass hi

theorem initial (x : Extras) : (a.book x).live 0 = plan.initialRoster k a.log.ε := by
  change magnitudes (signedRow (a.row 0)) = _
  rw [a.first, firstRow_plan plan a.start]

theorem nodup (x : Extras) : (((a.book x).live 0).map Prod.fst).Nodup := by
  rw [a.initial]
  exact plan.initial_nodup _ _

theorem product (x : Extras) (hi : i < a.n) :
    ((a.book x).event i).product = (a.log.meeting i hi).product := by
  rw [show ((a.book x).event i).product =
    (a.d.event i).X₁ + (a.d.event i).X₂ + (a.d.event i).X₃ from a.updates.product x hi,
    (a.log.record i hi).event, BinaryChoice.Meeting.threshold]

/-- The branch on the physical states uses exactly the product in the
generation-sorted book. Equality at the threshold selects the accurate solver. -/
theorem branch (x : Extras) (hi : i < a.n) :
    let z := a.log.meeting i hi
    a.d.event i = if a.log.θ ≤ ((a.book x).event i).product then z.accurate else
      SimpleFront.superposed z.accurate.x z.accurate.y z.accurate.z z.accurate.k := by
  rw [a.product x hi, (a.log.record i hi).event]
  rfl

theorem tagged (x : Extras) :
    Tagged a.d (a.book x) a.history.tags a.log.ε a.log.θ :=
  a.updates.tagged x a.log.small

theorem edits (x : Extras) (hd : Δ ≤ 1) : Edits (a.book x) D Δ := by
  have one := a.constants.one
  have le : 2 * a.C ≤ D := by nlinarith only [one, a.coefficient]
  exact a.updates.edits x a.log.mesh (zero_le_one.trans one) le hd (fun _ => a.mass)

/-- The two incident labels have the same family precisely when both
occupy the primary packet. Multiplicities matter for equal strengths. -/
theorem same (i : ℕ) (hi : i < a.n) :
    merge (a.d.event i) = true ↔ a.family (a.parents i).1 = a.family (a.parents i).2 := by
  let q := a.d.primary i
  let e := a.d.event i
  have live : Live e := a.updates.live hi
  have inc : packetAt (a.d.site i) (a.d.dt i) (a.row i) =
      ↑[((a.parents i).1, e.x), ((a.parents i).2, partner e)] := by
    have eq : packetAt (a.d.site i) (a.d.dt i) (a.row i) =
        (a.history.tags i).incoming e := a.sites.incoming i hi
    rw [eq, Tags.incoming, Roster.one, Roster.one, ite_eq_right live.first,
      ite_eq_right live.other]
    rfl
  rw [packetAt, signedRow] at inc
  have len := ((Multiset.coe_eq_coe.mp inc).filter (fun z =>
    decide (a.family z.1 = q))).length_eq
  have count : (a.d.input i q).card =
      ([((a.parents i).1, e.x), ((a.parents i).2, partner e)].filter
        fun z => decide (a.family z.1 = q)).length := by
    rw [← len]
    simp only [Diagram.input, Diagram.change, Diagram.finish, ← a.paths i hi q,
      localSigns, Multiset.coe_card, List.filter_map, List.length_map, List.filter_filter,
      Function.comp_def, Marks.frame, Bool.and_comm]
  have lab : a.d.input i q = UnitInteractions.front e.x + UnitInteractions.front e.y :=
    (a.log.labels i hi).xy
  rw [lab] at count
  change merge e = true ↔ _
  by_cases one : a.family (a.parents i).1 = q <;>
    by_cases two : a.family (a.parents i).2 = q <;> by_cases hy : e.y = 0 <;>
    simp [UnitInteractions.front, live.first, one, two, hy, merge] at count ⊢
  exact Ne.symm two

theorem labeling (x : Extras) : ∃ t : Marks,
    t.row = a.row ∧ t.family = a.family ∧ t.Labels a.d (a.book x) :=
  a.sites.labels a.updates x a.family a.paths a.same

def marks (x : Extras) := (a.labeling x).choose

@[simp] theorem marks_row (x : Extras) : (a.marks x).row = a.row :=
  (a.labeling x).choose_spec.1

@[simp] theorem marks_family (x : Extras) : (a.marks x).family = a.family :=
  (a.labeling x).choose_spec.2.1

theorem labels (x : Extras) : (a.marks x).Labels a.d (a.book x) :=
  (a.labeling x).choose_spec.2.2

theorem rules : RareLoad.Rules a.d a.n a.log.ε := by
  obtain ⟨_, ctrl⟩ := a.control
  apply RareLoad.Rules.of_sample plan ctrl a.log.mesh a.start a.log.binary a.log.fan
  intro i hi
  exact RareLoad.apart_of_input (a.log.meeting i hi).allowed
    (((a.log.record i hi).incoming (a.d.primary i)).symm.trans (a.log.labels i hi).xy)

theorem sizes : 2 * a.α ≤ Δ ∧ 2 * a.κ + a.α^2 ≤ Δ := by
  constructor <;> linarith only [a.scale.pos, a.scale.nonneg, sq_nonneg a.α, a.size]

/-- Every positive occurrence in the diagram is controlled, even when
the stored table names only a selection of lifetimes. -/
theorem stage {q : Family} {z : Crossings.Front} (hi : i ≤ a.n) (hq : q ≠ .contact)
    (mem : z ∈ a.d.stage i q) (pos : 0 < z.σ) : z.σ ≤ 2 * a.log.ε := by
  obtain ⟨_, ctrl⟩ := a.control
  exact RareLoad.stage_le ctrl a.rules a.log.mesh hi hq mem pos

/-- Read a stored lifetime, permitting a change of generation tag at a merger. -/
def Fans (x : Extras) : Prop :=
  ∀ f ∈ x.rare, ∃ q j z, j ≤ a.n ∧ RareLoad.Trace a.d q j z ∧
    x.fan f = z.path a.d q j (2*a.α) a.C

/-- Construct a table instead by naming just the last live occurrences. -/
theorem endpoints (x : Extras) (family : ℕ → Family) (stop : ℕ → ℕ)
    (wave : ℕ → Crossings.Front)
    (live : ∀ f ∈ x.rare, stop f ≤ a.n ∧ family f ≠ .contact ∧
      wave f ∈ a.d.stage (stop f) (family f) ∧ 0 < (wave f).σ) :
    ∃ fan, a.Fans {x with fan := fan} ∧
      ∀ f ∈ x.rare, ∃ z, RareLoad.Trace a.d (family f) (stop f) z ∧
        z.row (stop f) = wave f ∧ fan f = z.path a.d (family f) (stop f) (2*a.α) a.C := by
  obtain ⟨_, ctrl⟩ := a.control
  obtain ⟨fan, read, _⟩ := RareLoad.fans_of_endpoints ctrl a.rules a.log.mesh a.sizes.1
    a.sizes.2 a.coefficient x.rare family stop wave live
  refine ⟨fan, ?_, read⟩
  intro f hf
  obtain ⟨z, tr, _, eq⟩ := read f hf
  exact ⟨_, _, z, (live f hf).1, tr, eq⟩

end Physical

variable {a : Physical plan k p D Δ}

/-- Local readout at mixed crossings. The visits specify a partner, a stamp
and a distinct event index at each hop. At birth only the actual pair of
traces is read. The accurate/simplified test is performed by the log. -/
structure MixedRead (a : Physical plan k p D Δ) (x : Extras) where
  box : MixedFront.Box a.log.simplified
  stamp : ℕ → Stamp
  H : ℝ
  V : ℝ
  v : ℝ
  B : ℝ
  mixed : Mixed a.d (a.book x) (a.marks x) stamp H V v B
  positive : 0 < v
  nonneg : 0 ≤ B
  speed : B ≤ D
  horizon : a.d.time a.n ≤ H
  birthCoeff : a.log.simplified.K ≤ D
  transport : box.K * MixedLoad.coeff B ≤ D
  trace : ∀ i, i < a.n → MixedFront.Track box
  visits : ∀ i, ∀ hi : i < a.n, MixedLoad.Visits a.d (a.book x) (a.marks x) stamp V i
    (trace i hi)
  path : ∀ i, ∀ hi : i < a.n, x.error i = (trace i hi).path
  left : ∀ i, ∀ hi : i < a.n, (trace i hi).left 0 = (a.log.meeting i hi).point a.log.θ
  right : ∀ i, ∀ hi : i < a.n, (trace i hi).right 0 = (a.log.meeting i hi).right

theorem raiseSpeed {v B T : ℝ} {y : ℝ → ℝ} (le : B ≤ D)
    (h : Crossings.Relative v B T y) : Crossings.Relative v D T y := by
  refine ⟨h.continuous, ?_⟩
  intro s t hs st ht
  obtain ⟨lo, up⟩ := h.speed s t hs st ht
  exact ⟨lo, up.trans (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr st.le))⟩

namespace MixedRead

variable (r : MixedRead a x)

def birth (hi : i < a.n) :
    MixedLoad.Birth a.d (a.book x) (a.marks x) r.stamp r.V a.log.θ r.box i := by
  let z := a.log.meeting i hi
  have recd := a.log.record i hi
  have sub := closedBall_subset_closedBall (x := base)
    (min_le_left a.log.simplified.radius a.log.physical.radius)
  refine ⟨r.trace i hi, r.visits i hi, r.path i hi, z.left, z.middle, z.right,
    sub z.start, sub z.center, sub z.finish, ?_, ?_, r.right i hi⟩
  · rw [recd.order, recd.event, BinaryChoice.Meeting.choose]
    split <;> exact z.input
  · rw [r.left i hi, a.product x hi, recd.order, recd.event]
    unfold BinaryChoice.Meeting.point BinaryChoice.Meeting.choose
    split <;> rfl

include r in
theorem error_nonneg (i : ℕ) (hi : i < (a.book x).n) :
    0 ≤ ((a.book x).error i).size 0 := by
  change 0 ≤ (x.error i).size 0
  rw [r.path i hi]
  exact dist_nonneg

private theorem size : 2*a.α + (2*a.κ + a.α^2) ≤ 2*Δ := by
  linarith only [a.size, a.scale.pos, a.scale.nonneg, sq_nonneg a.α]

/-- The load bound retains the particular recorded sequence of partners. -/
theorem load (hd : Δ ≤ 1) (hi : i < a.n) :
    (r.trace i hi).load ≤ MixedLoad.coeff r.B * Δ ∧
      (x.error i).Growth
        (if a.log.θ ≤ ((a.book x).event i).product then 0
         else D * ((a.book x).event i).product) (D * Δ) :=
  MixedLoad.of_execution a.execution rfl a.scale a.constants a.sound a.contacts le_rfl
    a.sample (a.tagged x) (a.edits x hd) (a.labels x)
    (a.nodup x) r.mixed r.positive r.nonneg r.horizon size
    r.birthCoeff r.transport hi (r.birth hi)

include r in
theorem paths (hd : Δ ≤ 1) (fans : a.Fans x) :
    (a.book x).Paths D Δ a.log.θ a.log.ε := by
  obtain ⟨_, ctrl⟩ := a.control
  exact MixedLoad.paths ctrl (a.tagged x) (a.edits x hd) (a.labels x) (a.nodup x)
    r.mixed r.positive r.nonneg r.horizon size (fun _ hi => ⟨r.birth hi⟩)
    r.birthCoeff r.transport (RareLoad.fans (b := a.book x) ctrl a.rules a.log.mesh
      a.sizes.1 a.sizes.2 a.coefficient fans)

/-- Both speed ceilings are enlarged only for the counting certificate.
In the load estimate the original relative speed B is retained. -/
def raw (r : MixedRead a x) (hd : Δ ≤ 1) :
    PrefixBook.Raw (a.book x) D Δ a.log.ε a.log.θ := by
  refine ⟨a.d, a.marks x, a.history.tags, a.tagged x, a.edits x hd, a.layout, a.labels x,
    a.updates.toAllocated.genOne x, ?_, ?_⟩
  · intro i hi dt
    obtain ⟨v, pos, move⟩ := a.move i hi dt
    have le : a.C ≤ D := by nlinarith only [a.constants.one, a.coefficient]
    exact ⟨v, pos, fun _ hf _ hg => raiseSpeed le (move.right _ hf _ hg),
      fun _ hf _ hg => raiseSpeed le (move.left _ hf _ hg),
      fun _ hf _ hg => raiseSpeed le (move.both _ hf _ hg)⟩
  · exact ⟨r.stamp, r.H, r.V, r.v, ⟨r.mixed.horizon, r.mixed.born, r.mixed.row,
      r.mixed.fits, r.mixed.hit, r.mixed.distinct,
      fun i hi z hz => raiseSpeed r.speed (r.mixed.speed i hi z hz)⟩, r.positive⟩

include r in
theorem evidence (hd : Δ ≤ 1) (fans : a.Fans x) :
    PrefixBook.Evidence (plan.initialRoster k a.log.ε) (a.book x) D Δ a.log.ε a.log.θ :=
  ⟨a.initial x, ⟨r.raw hd⟩, r.paths hd fans, r.error_nonneg⟩

include r in
theorem certificates (small : Smallness D Δ)
    (seed : PrefixBook.Seed l D Δ a.log.ε (plan.initialRoster k a.log.ε)) :
    (a.book x).Accounts D Δ ∧ (a.book x).Counting l a.log.θ :=
  (r.raw small.le_one).certificates small (a.initial x ▸ seed)

/-- Selecting the lifetimes after recording the mixed crossings changes
neither the physical partners nor the stamps. -/
def withFan (fan : ℕ → Finiteness.Path) : MixedRead a {x with fan := fan} := by
  let y := {x with fan := fan}
  have rows : (a.marks y).row = (a.marks x).row := by simp
  have family : (a.marks y).family = (a.marks x).family := by simp
  have tracks (f j : ℕ) : track (a.marks y) f j = track (a.marks x) f j := by
    simp only [track, rows]
  refine ⟨r.box, r.stamp, r.H, r.V, r.v, r.B, ?_, r.positive, r.nonneg, r.speed, r.horizon,
    r.birthCoeff, r.transport, r.trace, ?_, r.path, r.left, r.right⟩
  · refine ⟨r.mixed.horizon, r.mixed.born, r.mixed.row, r.mixed.fits, ?_,
      r.mixed.distinct, ?_⟩
    · intro i hi
      change mixedHit a.d (a.marks y) r.V (x.mixed i).1 (x.mixed i).2 (r.stamp i)
      rw [mixedHit, rows]
      exact r.mixed.hit i hi
    · intro j hj z hz
      apply r.mixed.speed j hj z
      rwa [← rows]
  · intro i hi
    let v := r.visits i hi
    refine ⟨v.index, v.valid, v.birth, ?_, v.once, v.clear⟩
    intro j hj
    change (r.trace i hi).wave j = ((a.marks y).family (x.mixed (v.index j)).2,
      (track (a.marks y) (x.mixed (v.index j)).2 (r.stamp (v.index j)).row).σ)
    rw [family, tracks]
    exact v.wave j hj

include r in
/-- The caller may supply only the terminal occurrences. The chosen
paths are returned with the endpoint identities and the full certificate. -/
theorem of_endpoints (hd : Δ ≤ 1) (family : ℕ → Family) (stop : ℕ → ℕ)
    (wave : ℕ → Crossings.Front)
    (live : ∀ f ∈ x.rare, stop f ≤ a.n ∧ family f ≠ .contact ∧
      wave f ∈ a.d.stage (stop f) (family f) ∧ 0 < (wave f).σ) :
    ∃ fan, PrefixBook.Evidence (plan.initialRoster k a.log.ε) (a.book {x with fan := fan})
        D Δ a.log.ε a.log.θ ∧
      ∀ f ∈ x.rare, ∃ z, RareLoad.Trace a.d (family f) (stop f) z ∧
        z.row (stop f) = wave f ∧ fan f = z.path a.d (family f) (stop f) (2*a.α) a.C := by
  obtain ⟨fan, read, eq⟩ := a.endpoints x family stop wave live
  exact ⟨fan, (r.withFan fan).evidence hd read, eq⟩

end MixedRead

/-! The remaining state incidence for the ledger is a walk along a regular
vertical cut. Each jump uses one passage of a sound or of a birth label.
The cut need only see radii approaching the supremum. This allows limiting
states at an interaction and a running radius over earlier stages. -/

namespace Cut

open Crossings Family

abbrev Entry := ℝ ⊕ ℕ

/-- One copy per passage, including all laps of the same sound. The unused
last flight can be prolonged to time one for this upper bound. -/
def sounds (d : Diagram) (n : ℕ) (y : ℝ) : List Entry :=
  (List.range (n+1)).flatMap fun i =>
    (d.paths i fast ++ d.paths i slow).flatMap fun f =>
      List.replicate (PassageCap.hits (PassageCap.span d n i) y f).ncard (.inl f.σ)

/-- Extend the rigid ray for up to a full unit from its birth site. -/
def laps (x V y : ℝ) := (meetingTimes 1 (fun t => y - (x + V*t))).ncard

def errors (d : Diagram) (n : ℕ) (V y : ℝ) : List Entry :=
  (List.range n).flatMap fun i => List.replicate (laps (d.site i) V y) (.inr i)

def cost (b : Book) (J : ℝ) : Entry → ℝ
  | .inl σ => J * |σ|
  | .inr i => max 0 (b.error i).peak

/-- An individual physical jump uses its strength. A mixed trace uses
one actual entry, including the initial one if it has had no encounters. -/
inductive Walk (b : Book) (J : ℝ) : State → List Entry → State → Prop
  | nil (U) : Walk b J U [] U
  | sound {U P W σ rest} (jump : dist U P ≤ J * |σ|) (tail : Walk b J P rest W) :
      Walk b J U (.inl σ :: rest) W
  | error {U P W i j rest} (time : j ≤ (b.error i).last)
      (jump : dist U P = (b.error i).size j) (tail : Walk b J P rest W) :
      Walk b J U (.inr i :: rest) W

variable {b : Book} {J V y : ℝ} {U W : State} {e : List Entry}

theorem Walk.bound (h : Walk b J U e W) :
    dist U W ≤ (e.map (cost b J)).sum := by
  induction h with
  | nil => simp
  | sound jump _ ih =>
    rw [List.map_cons, List.sum_cons]
    exact (dist_triangle _ _ _).trans (add_le_add jump ih)
  | @error _ _ _ i j _ time jump _ ih =>
    have le : (b.error i).size j ≤ (b.error i).peak :=
      Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le time))
    rw [List.map_cons, List.sum_cons]
    exact (dist_triangle _ _ _).trans
      (add_le_add (jump.trans_le (le.trans (le_max_right _ _))) ih)

private theorem sum_flat {α : Type*} (l : List α) (f : α → List Entry) (w : Entry → ℝ) :
    ((l.flatMap f).map w).sum = (l.map fun z => ((f z).map w).sum).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem sum_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ _ ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem sound_sum {d : Diagram} (lay : d.Layout n) (tr : PassageCap.Travel d n C)
    (b : Book) (J y : ℝ) :
    ((sounds d n y).map (cost b J)).sum = J * ((PassageCap.crossing d n 0 y).mass : ℝ) := by
  rw [sounds, sum_flat, sum_range, ← PassageCap.value_univ, PassageCap.crossing,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨hx, _, he⟩ := PassageCap.clock lay hn
  let mulJ : ℝ →+ ℝ := ⟨⟨fun r => J * r, mul_zero J⟩, mul_add J⟩
  rw [sum_flat, PassageCap.flightTime, map_list_sum]
  change _ = mulJ _
  rw [map_list_sum, List.map_map, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun f hf => ?_
  simp only [Function.comp_apply, PassageCap.mass_track 0 hx he (tr.finite lay hn y hf),
    List.map_replicate, List.sum_replicate, nsmul_eq_mul, cost]
  change _ = J * _
  ring

theorem laps_le (x y : ℝ) (hv : 0 < V) : (laps x V y : ℝ) ≤ V + 1 := by
  have rel : Relative V V 1 (fun t => y - (x + V*t)) := by
    simpa only [zero_mul, add_zero] using
      (Relative.affine (T := 1) x y V 0 (by simp : V ≤ V - 0) (by simp : V - 0 ≤ V))
  rw [laps, rel.count hv zero_le_one]
  linarith only [rel.rate hv zero_le_one, (saw_bounds (y - (x + V*0))).1,
    (saw_bounds (y - (x + V*1))).2]

theorem error_sum (d : Diagram) (hv : 0 < V) (hd : V + 1 ≤ D)
    (pos : ∀ i < b.n, 0 ≤ (b.error i).size 0) (J y : ℝ) :
    ((errors d b.n V y).map (cost b J)).sum ≤ D * b.nonphysical := by
  rw [errors, sum_flat, sum_range, Book.nonphysical, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have nn : 0 ≤ (b.error i).peak := (pos i (Finset.mem_range.mp hi)).trans
    (Finset.le_sup' _ (Finset.mem_range.mpr (Nat.succ_pos _)))
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, cost, max_eq_right nn]
  exact mul_le_mul_of_nonneg_right ((laps_le _ _ hv).trans hd) nn

end Cut

/-- Local incidence with the same drawing and the same nonphysical
labels as the book. A subpermutation uses distinct copies of passages.
No estimate for the sum of jumps on a line is required. -/
structure Lines (r : MixedRead a x) (initial radius : ℝ) where
  travel : PassageCap.Travel a.d a.n a.C
  J : ℝ
  nonneg : 0 ≤ J
  physical : J * (8 * a.C) ≤ D
  positive : 0 < r.V
  rigid : r.V + 1 ≤ D
  read : ∀ ρ < radius, ∃ y U W e, dist U base ≤ initial ∧ ρ < dist W base ∧
    Cut.Walk (a.book x) J U e W ∧
    e.Subperm (Cut.sounds a.d a.n y ++ Cut.errors a.d a.n r.V y)

theorem Lines.bound {r : MixedRead a x} {initial radius : ℝ} (h : Lines r initial radius) :
    radius ≤ initial + D * Δ + D * (a.book x).nonphysical := by
  obtain ⟨_, ctrl⟩ := a.control
  by_contra! lt
  obtain ⟨y, U, W, e, start, finish, walk, sub⟩ := h.read _ lt
  obtain ⟨_, perm, sl⟩ := List.subperm_iff.mp sub
  have cost := (sl.map (Cut.cost (a.book x) h.J)).sum_le_sum (by
    intro z hz
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hz
    cases z with
    | inl => exact mul_nonneg h.nonneg (abs_nonneg _)
    | inr => exact le_max_left _ _)
  rw [(perm.map _).sum_eq, List.map_append, List.sum_append,
    Cut.sound_sum a.layout h.travel] at cost
  have sounds := mul_le_mul_of_nonneg_left (PassageCap.mass_crossing ctrl h.travel 0 y) h.nonneg
  rw [← mul_assoc] at sounds
  have cap := sounds.trans (mul_le_mul h.physical a.sizes.1
    (by linarith only [a.scale.pos]) (by linarith only [h.positive, h.rigid]))
  have errors := Cut.error_sum a.d h.positive h.rigid r.error_nonneg h.J y
  have total := walk.bound.trans (cost.trans (add_le_add cap errors))
  rw [dist_comm U W] at total
  linarith only [start, finish, total, dist_triangle W U base]


/-! Between prefixes, the target need not yet satisfy either bootstrap
bound. Only the newly appended jump or the new pair of traces is used. -/

variable {b c : Book}

/-- A physical replacement leaves old paths alone. A mixed replacement
appends one crossing to the path of its birth label. No growth or
smallness estimate on the resulting book is included. -/
inductive Edit (p : PhysicalEvents.Box m) (b c : Book) (D ε θ : ℝ) : Prop
  | physical {s : SimpleFront.Box p} {q : MeetingRule.Box p}
      (z : BinaryChoice.Meeting s q ε) (coeff : s.K ≤ D)
      (old : ∀ i < b.n, c.error i = b.error i)
      (next : c.n = b.n + 1) (product : (c.event b.n).product = z.product)
      (first : (c.error b.n).last = 0)
      (traces : (c.error b.n).size 0 = dist (z.point θ) z.right) : Edit p b c D ε θ
  | mixed {s : SimpleFront.Box p} {box : MixedFront.Box s} {f : ℕ}
      (t : MixedFront.Track box) (same : c.n = b.n) (hf : f < b.n)
      (old : ∀ i < b.n, i ≠ f → c.error i = b.error i)
      (path : c.error f = t.path) (last : t.last = (b.error f).last + 1)
      (keep : ∀ j ≤ (b.error f).last, t.path.size j = (b.error f).size j) :
      Edit p b c D ε θ

theorem Edit.error (e : Edit p b c D ε θ) : PrefixBook.ErrorEdit b c D θ := by
  cases e with
  | physical z coeff old next product first traces =>
    refine ⟨fun i hi => .inl (old i hi), .inr ⟨next, first, ?_⟩⟩
    rw [traces, product]
    apply (z.residual θ).trans
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right coeff (abs_nonneg _)
  | @mixed _ box f t same hf old path last keep =>
    refine ⟨?_, .inl same⟩
    intro i hi
    by_cases eq : i = f
    · subst i
      rw [path]
      refine .inr ⟨last, keep, ?_⟩
      let j := (b.error f).last
      have hj : j < t.last := last.symm ▸ Nat.lt_succ_self j
      have step := t.growth.step j hj
      have small : t.path.factor j ≤ 1 :=
        box.scaled (t.inside j hj.le).2 (t.inside (j+1) hj).2 (t.incoming j hj)
      change t.path.size t.last ≤ 2 * (b.error f).size j
      rw [last, ← keep j le_rfl]
      exact step.trans (mul_le_mul_of_nonneg_right (by linarith only [small]) dist_nonneg)
    exact .inl (old i hi eq)

/-- The actual book of a prefix, including its stored fan table. The
two scalar equalities prevent a change of mesh or threshold along a branch. -/
def Readout (plan : Sampling.Plan m.F u) (k : ℕ) (p : PhysicalEvents.Box m)
    (D Δ ε θ : ℝ) (b : Book) (initial radius : ℝ) : Prop :=
  ∃ (a : Physical plan k p D Δ) (x : Extras) (r : MixedRead a x),
    a.log.ε = ε ∧ a.log.θ = θ ∧ b = a.book x ∧ a.Fans x ∧ Nonempty (Lines r initial radius)

theorem Readout.prefixData {initial radius : ℝ}
    (h : Readout plan k p D Δ ε θ b initial radius) (hd : Δ ≤ 1) :
    PrefixBook.Evidence (plan.initialRoster k ε) b D Δ ε θ ∧
    radius ≤ initial + D * Δ + D * b.nonphysical := by
  obtain ⟨a, x, r, rfl, rfl, rfl, fans, ⟨lines⟩⟩ := h
  exact ⟨r.evidence hd fans, lines.bound⟩

/-- A new extreme is seen at an outgoing state of this one replacement.
The local chart estimate uses only the incident packet of the last row
and the mesh allowance. Old extrema require no solver estimate. -/
def LocalState (base : State) (b : Book) (D ε before after : ℝ) : Prop :=
  ∀ ρ < after, ρ < before ∨ ∃ U W packet, dist U base ≤ before ∧ ρ < dist W base ∧
    packet ≤ b.live b.n ∧
    dist U W ≤ D * (UnitInteractions.mass (Roster.values packet) + ε)

theorem Readout.change {initial before after : ℝ}
    (h : Readout plan k p D Δ ε θ b initial before)
    (step : LocalState base b D ε before after) : after ≤ before + D * (Δ + ε) := by
  obtain ⟨a, x, _, rfl, _, rfl, _⟩ := h
  have nn : 0 ≤ D := le_trans (by positivity) a.coefficient
  have nd : 0 ≤ Δ := by linarith only [a.sizes.1, a.scale.pos]
  have inc := mul_nonneg nn (add_nonneg nd a.log.mesh.le)
  by_contra! lt
  rcases step _ lt with old | ⟨U, W, packet, hu, hw, sub, jump⟩
  · linarith only [old, inc]
  obtain ⟨rest, eq⟩ := Multiset.le_iff_exists_add.mp sub
  have total := a.total x (i := a.n) le_rfl
  change (a.book x).live a.n = packet + rest at eq
  rw [eq, values_add, UnitInteractions.mass_add] at total
  have cap := (le_add_of_nonneg_right (UnitInteractions.mass_nonneg _)).trans total
  have le := jump.trans (mul_le_mul_of_nonneg_left (add_le_add cap le_rfl) nn)
  rw [dist_comm U W] at le
  linarith only [hu, hw, le, dist_triangle W U base]

open FreeFlight

variable {ι α : Type*} [DecidableEq ι] {A : Tracker ι α} {v : PrefixBook.Read α}

/-- Local responsibilities of the tracker. The count is structural, even
outside the controlled region. At a safe source the radius check concerns
only the new states of a single solver call. -/
structure Script (plan : Sampling.Plan m.F u) (k : ℕ) (p : PhysicalEvents.Box m)
    (A : Tracker ι α) (v : PrefixBook.Read α) (D R Δ ε θ : ℝ) : Prop where
  empty : (v.book A.data).n + (v.book A.data).m = 0
  initial : v.radius A.data ≤ R / 4
  read : ∀ {n t x F pending}, A.Prefix 1 n t x F pending → v.Safe R ε x →
    Readout plan k p D Δ ε θ (v.book x) (v.radius A.data) (v.radius x)
  count : ∀ {n x y}, PrefixBook.Replaces A n x y →
    (v.book y).n + (v.book y).m = (v.book x).n + (v.book x).m + 1
  step : ∀ {n x y}, PrefixBook.Replaces A n x y → v.Safe R ε x →
    LocalState base (v.book x) D ε (v.radius x) (v.radius y) ∧
    Edit p (v.book x) (v.book y) D ε θ

namespace Script

variable (s : Script plan k p A v D R Δ ε θ)

include s in
theorem ledger (hd : Δ ≤ 1) :
    PrefixBook.Ledger A v (plan.initialRoster k ε) D R Δ ε θ := by
  refine ⟨s.empty, s.initial, fun prev ok => (s.read prev ok).prefixData hd,
    fun step => ⟨s.count step, ?_⟩⟩
  intro safe
  obtain ⟨radius, edit⟩ := s.step step safe
  obtain ⟨_, _, _, _, _, prev, _⟩ := step
  exact ⟨(s.read prev safe).change radius, edit.error⟩

include s in
theorem conclusion (scale : PrefixBook.Scale (plan.initialRoster k ε) l D R Δ ε θ)
    (ready : PrefixBook.Ready A v R ε) : PrefixBook.Result A v l D R Δ ε θ :=
  (s.ledger scale.small.le_one).conclusion scale ready

/-- Choose a threshold from the sampled data before the order of simultaneous
meetings, the branch or even the tracker is chosen. -/
theorem eventual (plan : Sampling.Plan m.F u) (p : PhysicalEvents.Box m)
    (small : Smallness D Δ) (hr : 0 < R) (size : D * Δ ≤ R / 8) :
    ∀ᶠ k in Filter.atTop, ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {ι α : Type*} [DecidableEq ι] (A : Tracker ι α) (v : PrefixBook.Read α),
        Script plan k p A v D R Δ (plan.η k) θ → PrefixBook.Ready A v R (plan.η k) →
        PrefixBook.Result A v (planLimits plan Δ D (plan.η k)) D R Δ (plan.η k) θ := by
  filter_upwards [PrefixBook.eventual_threshold plan small hr size] with k h
  obtain ⟨t, pos, scale⟩ := h
  exact ⟨t, pos, fun θ ht le _ _ _ _ _ script => script.conclusion (scale θ ht le)⟩

end Script

end PathLedger
end PeriodicEuler
end
end
