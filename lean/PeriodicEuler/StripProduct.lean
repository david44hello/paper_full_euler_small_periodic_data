-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.AssignedStrips
public import PeriodicEuler.CrossingGeometry
public import PeriodicEuler.Charge

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace StripProduct

open AssignedStrips (Segment Item Index Joins Point owner entries)
open PrefixLink (loss)
open PrefixLink.CrossingGeometry
open Family
open Crossings
open scoped Classical
set_option autoImplicit false

/-! Lemma 4.8, crossings of a maximal strip. Orient space so that the
family of the strip is fast. Only that family is restricted. Count a
pair at the incoming end of its flight, keeping the spacetime point
until multiplicities have been checked. -/

inductive Kind
  | contact | opposite

def Kind.partner : Kind → Family
  | .contact => Family.contact
  | .opposite => slow

def Kind.cap (A K : ℝ) : Kind → ℝ
  | .contact => K
  | .opposite => A

/-- The curve estimate for the partner family, plus twice its mass
cap for the decreases of the family in the strip. -/
def Kind.coeff (A K C : ℝ) : Kind → ℝ
  | .contact => 64 * C ^ 2 * (K + A ^ 3) + 2 * K
  | .opposite => 8 * C * A + 2 * A

def losses (d : Diagram) (p : Family) (j : ℕ) :=
  ∑ i ∈ Finset.range j, (d.change i p).loss

variable {d : Diagram} {n j i : ℕ} {A K v C m : ℝ}

/-- Whole-period data, before selecting a strip. -/
structure Control (d : Diagram) (n : ℕ) (A K v C : ℝ) : Prop where
  layout : d.Layout n
  labels : ∀ i < n, d.Labels i
  motion : ∀ i < n, d.Motion v C i
  caps : ∀ i ≤ n, mass (d.stage i fast) + mass (d.stage i slow) ≤ A ∧
    mass (d.stage i contact) ≤ K
  solver : ∀ i < n, UnitInteractions.Event.Solver C (d.event i)
  positive : 0 < v
  speed : v ≤ C
  one : 1 ≤ C
  small : 32 * C ^ 2 * (A + K) ≤ 1

/-- A labeled execution and the usual initial sample suffice. Bootstrap
the two mass caps and choose a single relative speed floor on the run. -/
theorem Control.of_execution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {r : OneStep.Run} {δ L b l c a k ε : ℝ}
    (run : d.Execution r Ω δ L C b l) (scale : OneStep.Scale b l c)
    (num : PrefixLink.Constants L δ C c) (ha : a ≤ b) (hk : k ≤ l)
    (he : ε ≤ b^2 / 2) (sample : r.Sample a k ε) :
    ∃ v, Control d r.last (2*b) (2*l + b^2) v C := by
  have hc := zero_lt_one.trans_le num.one
  have stages := (run.geometry hc).stages scale num ha hk he sample
  have wide (i : ℕ) (hi : i ≤ r.last) :=
    OneStep.Run.widen scale.pos.le scale.nonneg (stages i hi).narrow
  obtain ⟨v, hv, hC, motion⟩ := Diagram.Motion.uniform run.layout le_rfl hc
    fun i hi ht => run.move i hi ht fun m hm => wide m (hm.trans hi.le)
  refine ⟨v, run.layout, run.labels, motion, ?_, ?_, hv, hC, num.one, ?_⟩
  · intro i hi
    rw [← run.reads.sound i hi, ← run.reads.contactMass i hi]
    exact (stages i hi).narrow
  · exact fun i hi => (run.solve i hi (wide i hi.le)).solver num.chart num.solver
  · exact le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [scale.pos, scale.nonneg, sq_nonneg b] :
        2*b + (2*l + b^2) ≤ 3*b + (3*l + 2*b^2)) (by positivity)) (num.small scale)

/-- Apply Lemma 2.4 to the full spatial record, even when the selected
strip ends at an earlier event. -/
theorem Control.unit (a : Control d n A K v C) :
    UnitInteractions.Estimates A K C (UnitInteractions.totals d.event n) := by
  let r := d.toRun n (fun _ => 0) 0
  have read : d.Reads r := d.reads_toRun _ _ _
  have fits : ∀ i ≤ r.last, r.Fits A K i := a.caps
  have phys := Diagram.physical a.layout a.labels read
  have sch := Diagram.schedules a.layout read (le_refl n) fits a.labels
    (a.positive.trans_le a.speed) (fun i hi _ => ⟨v, a.positive, a.motion i hi⟩)
  exact UnitInteractions.unit_interactions (phys.unitPrefix le_rfl fits a.solver)
    ((mass_nonneg _).trans (a.caps 0 (Nat.zero_le _)).2) a.one a.small sch.crossings

theorem Control.partner (a : Control d n A K v C) (b : Kind) (hj : j ≤ n) :
    (∀ i ≤ j, mass (d.stage i b.partner) ≤ b.cap A K) ∧
    (1 + C) * b.cap A K + 2 * losses d b.partner j + 2 * b.cap A K ≤ b.coeff A K C := by
  have total := a.unit
  cases b with
  | contact =>
    refine ⟨fun i hi => (a.caps i (hi.trans hj)).2, ?_⟩
    have hl : losses d contact j ≤ (UnitInteractions.totals d.event n).D := by
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        (f := fun i => (d.event i).D) fun i _ _ => le_max_right _ _)
      apply Finset.sum_le_sum
      intro i hi
      have eq := congrArg loss (a.labels i ((Finset.mem_range.mp hi).trans_le hj)).masses.2.1
      exact eq.le
    simp only [Kind.cap, Kind.partner, Kind.coeff]
    linarith only [total.contactCurve, hl]
  | opposite =>
    refine ⟨fun i hi => (le_add_of_nonneg_left (mass_nonneg _)).trans
      (a.caps i (hi.trans hj)).1, ?_⟩
    have hl : losses d slow j ≤ (UnitInteractions.totals d.event n).L := by
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        (f := fun i => (d.event i).L) fun i _ _ =>
          add_nonneg (le_max_right _ _) (le_max_right _ _))
      apply Finset.sum_le_sum
      intro i hi
      have eq := congrArg loss (a.labels i ((Finset.mem_range.mp hi).trans_le hj)).masses.2.2
      exact eq.le.trans (d.history.losses i).2
    simp only [Kind.cap, Kind.partner, Kind.coeff]
    linarith only [total.soundCurve, hl]

/-- The source trace uses the actual selected stages. Its last stage
is the incoming trace if the strip ends in a cancellation. -/
def Supply (d : Diagram) (j : ℕ) (m : ℝ) : Prop :=
  ∃ (r : Charge.Run) (S : Charge.Strip r),
    S.Trace (fun i => roster (d.stage i fast)) j ∧
    mass (d.stage 0 fast) + S.source j ≤ m

/-- It suffices to identify the signed packets at each site. Layout
already supplies the unchanged multiset on both sides. -/
theorem Supply.of_packets {r : Charge.Run} (S : Charge.Strip r)
    (lay : d.Layout n) (hj : j ≤ n)
    (packets : ∀ i < j, d.input i fast = (r.vertex i).inputs (S.cut i) ∧
      d.output i fast = (r.vertex i).outputs (S.cut i))
    (cap : mass (d.stage 0 fast) + S.source j ≤ m) : Supply d j m := by
  refine ⟨r, S, ?_, cap⟩
  intro i hi
  obtain ⟨hin, hout⟩ := packets i hi
  obtain ⟨before, after⟩ := lay.rosters (hi.trans_le hj) fast
  rw [hin] at before
  rw [hout] at after
  exact ⟨_, before, after⟩

/-- Both F and the *sum* of its decreases come from the same initial
mass and source. No estimate on losses is required as input. -/
theorem Supply.bounds (s : Supply d j m) (lay : d.Layout n) (hj : j ≤ n) :
    (∀ i ≤ j, mass (d.stage i fast) ≤ m) ∧ losses d fast j ≤ m := by
  obtain ⟨r, S, tr, cap⟩ := s
  constructor
  · intro i hi
    have h := (tr.bounds (Nat.zero_le i) hi).2
    simp only [mass_roster] at h
    exact h.trans cap
  · let V := fun i => mass (d.stage i fast)
    have step (i : ℕ) (hi : i ∈ Finset.range j) :
        V (i+1) - V i + (d.change i fast).loss ≤ S.q i := by
      have lt := Finset.mem_range.mp hi
      have h := (tr.step lt).2
      simp only [mass_roster] at h
      rw [lay.loss_eq (lt.trans_le hj), decrease, add_max, max_le_iff]
      unfold V
      constructor <;> linarith only [h, S.q_nonneg i]
    have h := Finset.sum_le_sum step
    rw [Finset.sum_add_distrib, Finset.sum_range_sub, ← Charge.Strip.source, ← losses] at h
    unfold V at h
    linarith only [h, cap, mass_nonneg (d.stage j fast)]

variable {D : AssignedStrips.Run} {h : Joins D} {σ : Segment D → ℝ}
  {L : List (Item D)} {P : Index D}

abbrev Visit (D : AssignedStrips.Run) := Segment D × ℝ

def Kind.pick : Kind → Item D → Option (Visit D)
  | .contact, .contact f a | .opposite, .opposite f a => some (f, a)
  | _, _ => none

def Kind.read : Kind → AssignedStrips.Entries → EntropyStep.Crossings
  | .contact, e => e.contacts
  | .opposite, e => e.opposite

/-- Keep the incoming segment until the geometric incidence check. The
fast member comes first in the crossing schedule, second in the entries. -/
def pair (σ : Segment D → ℝ) (u : Visit D) := (σ u.1, u.2)

def active (σ : Segment D → ℝ) (L : List (Item D)) (b : Kind) :=
  (L.filterMap b.pick).filter fun u => decide (σ u.1 * u.2 ≠ 0)

def visits (h : Joins D) (σ : Segment D → ℝ) (L : List (Item D)) (P : Index D) (b : Kind) :=
  (active σ L b).filter fun u => decide (owner h u.1 = P)

theorem entries_products (h : Joins D) (σ : Segment D → ℝ) (L : List (Item D))
    (P : Index D) (b : Kind) :
    EntropyStep.products (b.read (entries h σ L P)) =
      (((visits h σ L P b).map (pair σ)).map PrefixLink.product).sum := by
  have post : (b.read (entries h σ L P)).map Prod.swap =
      ((L.filterMap b.pick).filter fun u => decide (owner h u.1 = P)).map (pair σ) := by
    induction L with
    | nil => cases b <;> rfl
    | cons u L ih =>
      by_cases he : u.index h = P <;> cases b <;> cases u <;>
        simp only [AssignedStrips.Item.index] at he <;>
        simp [entries, AssignedStrips.Item.index, he, AssignedStrips.Entries.post,
          Kind.read, List.filterMap_cons, Kind.pick, pair] at ih ⊢ <;> exact ih
  have drop (l : List (Visit D)) :
      ((l.map (pair σ)).map PrefixLink.product).sum =
        (((l.filter fun u => decide (σ u.1 * u.2 ≠ 0)).map (pair σ)).map PrefixLink.product).sum := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.filter_cons, List.map_cons, List.map_cons, List.sum_cons, ih]
      split
      · rfl
      · next hz =>
        have zero : σ u.1 * u.2 = 0 := by simpa only [decide_eq_true_eq, ne_eq, not_not] using hz
        rw [show PrefixLink.product (pair σ u) = 0 from (congrArg abs zero).trans abs_zero,
          zero_add]
  have swap (l : EntropyStep.Crossings) :
      EntropyStep.products l = ((l.map Prod.swap).map PrefixLink.product).sum := by
    simp [EntropyStep.products, Function.comp_def, PrefixLink.product, mul_comm]
  rw [swap, post, drop]
  simp only [visits, active, List.filter_filter, Bool.and_comm]

def place (date : ℕ → ℝ) (u : Visit D) := (date u.1.top.level, u.1.top.x)

/-- A physical occurrence at each listed point. In particular two
different sites at a simultaneous interaction remain distinguishable. -/
def Incident (d : Diagram) (j : ℕ) (p : Family) (date : ℕ → ℝ)
    (σ : Segment D → ℝ) (l : List (Visit D)) : Prop :=
  (l.map (place date)).Nodup ∧ ∀ u ∈ l, ∃ i < j, d.point i = place date u ∧
    σ u.1 ∈ d.input i fast ∧ u.2 ∈ d.input i p

/-- Give distinct arrivals to the listed occurrences before forgetting
their positions. Repeated strength pairs need no distinctness assumption. -/
theorem Incident.hits {date : ℕ → ℝ} {l : List (Visit D)} {p : Family}
    (z : Incident d j p date σ l) (lay : d.Layout n) (hj : j ≤ n) :
    (l.map (pair σ)).Subperm ((d.steps fast p j).flatMap PrefixLink.arrivals) := by
  let tag := fun u : Visit D => (place date u, pair σ u)
  have nd : (l.map tag).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [List.map_map]
    exact z.1
  have sub : (l.map tag).Subperm ((List.range j).flatMap (d.tagged fast p)) := by
    apply nd.subperm
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, eq, hf, hg⟩ := z.2 u hu
    change (place date u, pair σ u) ∈ _
    rw [← eq]
    exact lay.tagged_mem hj hi hf hg
  obtain ⟨t, perm, sl⟩ := List.subperm_iff.mp sub
  rw [← Diagram.forget_tags]
  refine List.subperm_iff.mpr ⟨t.map Prod.snd, perm.map _, ?_⟩
  simpa only [List.map_map, Function.comp_def, tag] using sl.map Prod.snd

private theorem sum_list (f : ℕ → ℝ) (j : ℕ) :
    ((List.range j).map f).sum = ∑ i ∈ Finset.range j, f i := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem schedule_losses (d : Diagram) (p : Family) (j : ℕ) :
    lossesF (d.steps fast p j) = losses d fast j ∧
    lossesG (d.steps fast p j) = losses d p j := by
  obtain ⟨s, t⟩ := PrefixLink.schedule_losses (d.steps fast p j)
  rw [Diagram.replacements, List.map_map, Function.comp_def, sum_list] at s t
  exact ⟨s, t⟩

/-- The crossing estimate on the restricted diagram. Both the motion
schedule and the injection into its arrivals are consequences of layout
and pointwise incidence. -/
theorem product_of_geometry {p : Family} {G B : ℝ} {date : ℕ → ℝ} {l : List (Visit D)}
    (lay : d.Layout n) (hj : j ≤ n) (hv : 0 < v) (hC : v ≤ C)
    (motion : ∀ i < j, Speeds v C (d.dt i) (d.paths i fast) (d.paths i p))
    (s : Supply d j m) (caps : ∀ i ≤ j, mass (d.stage i p) ≤ G)
    (coeff : (1 + C) * G + 2 * losses d p j + 2 * G ≤ B)
    (z : Incident d j p date σ l) :
    ((l.map (pair σ)).map PrefixLink.product).sum ≤ B * m := by
  obtain ⟨f, lf⟩ := s.bounds lay hj
  have sched := Diagram.schedule (p := fast) (q := p) lay hj
    (fun i hi => ⟨f i hi, caps i hi⟩) motion
  obtain ⟨t, perm, sub⟩ := List.subperm_iff.mp (z.hits lay hj)
  have mono := (sub.map PrefixLink.product).sum_le_sum (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  rw [(perm.map PrefixLink.product).sum_eq] at mono
  have ht : duration (d.steps fast p j) ≤ 1 := by
    rw [lay.duration_eq]
    exact (lay.time_le hj le_rfl).trans lay.horizon
  obtain ⟨hs, hg⟩ := schedule_losses d p j
  refine (mono.trans (PrefixLink.arrivals_le hv sched)).trans
    ((sched.crossings_le hv hC ht (hs.le.trans lf) hg.le).trans ?_)
  have hm := (mass_nonneg _).trans (f 0 (Nat.zero_le _))
  linarith only [mul_le_mul_of_nonneg_right coeff hm]

/-! Put the actual segment names on the fast tracks of the full
diagram. The list at n is used only at time zero, as the final stage.
An unchanged front can acquire a new segment name at a slab boundary. -/

abbrev Mark (D : AssignedStrips.Run) := Segment D × (ℝ → ℝ)
abbrev Tracks (D : AssignedStrips.Run) := ℕ → List (Mark D)

def track (σ : Segment D → ℝ) (f : Mark D) : Track := ⟨f.2, σ f.1⟩

def frame (σ : Segment D → ℝ) (t : ℝ) (f : Mark D) := snapshot t (track σ f)

def keep (h : Joins D) (P : Index D) (f : Mark D) : Bool := decide (owner h f.1 = P)

def others (σ : Segment D → ℝ) (t x : ℝ) (l : List (Mark D)) :=
  l.filter fun f => !(atSite x (frame σ t f))

/-- A flight between physical events can pass several slab boundaries
at nonphysical interactions. Continuation works across all of them. -/
def Follows (f g : Segment D) : Prop :=
  Relation.ReflTransGen (fun a b : Segment D => a.top = b.foot) f g

theorem Follows.owner_eq {f g : Segment D} (w : Follows f g) (h : Joins D) :
    owner h f = owner h g := by
  induction w with
  | refl => rfl
  | tail _ step ih => exact ih.trans (AssignedStrips.owner_through h step)

def Continues (σ : Segment D → ℝ) (T : ℝ) (f g : Mark D) : Prop :=
  (frame σ T f).rep = (frame σ 0 g).rep ∧ Follows f.1 g.1

/-- Bystanders in circular order, allowing a change of cut. -/
def Aligned (σ : Segment D → ℝ) (T : ℝ) (l r : List (Mark D)) : Prop :=
  ∃ a b, l = a ++ b ∧ List.Forall₂ (Continues σ T) (b ++ a) r

structure Marking (d : Diagram) (n : ℕ) (σ : Segment D → ℝ) (t : Tracks D) : Prop where
  /-- Actual paths, with a choice of order for the marked strands. An
  instantaneous transition has no motion. Its two incident packets and
  bystanders are still accounted for in the strip. -/
  paths : ∀ i < n, 0 < d.dt i → ((t i).map (track σ)).Perm (d.paths i fast)
  unchanged : ∀ i < n, Aligned σ (d.dt i)
    (others σ (d.dt i) (d.site i) (t i)) (others σ 0 (d.site i) (t (i+1)))

variable {t : Tracks D} {T : ℝ} {l r : List (Mark D)}

private theorem filter_match (h : Joins D) (P : Index D)
    (w : List.Forall₂ (Continues σ T) l r) :
    ((l.filter (keep h P)).map (frame σ T)).map Front.rep =
      ((r.filter (keep h P)).map (frame σ 0)).map Front.rep := by
  induction w with
  | nil => rfl
  | @cons f g l r rel _ ih =>
    have own := rel.2.owner_eq h
    have eq : keep h P f = keep h P g := by simp only [keep, own]
    rw [List.filter_cons, List.filter_cons, eq]
    split <;> simp only [List.map_cons, ih, rel.1]

theorem Aligned.cyclic (w : Aligned σ T l r) (h : Joins D) (P : Index D) :
    Cyclic ((l.filter (keep h P)).map (frame σ T))
      ((r.filter (keep h P)).map (frame σ 0)) := by
  obtain ⟨a, b, rfl, hw⟩ := w
  unfold Cyclic
  rw [← filter_match h P hw]
  simp only [List.filter_append, List.map_append]
  exact ⟨_, List.rotate_append_length_eq _ _⟩

private theorem away_frame (σ : Segment D → ℝ) (t x : ℝ) (l : List (Mark D))
    (h : Joins D) (P : Index D) :
    away x ((l.filter (keep h P)).map (frame σ t)) =
      ((others σ t x l).filter (keep h P)).map (frame σ t) := by
  simp only [away, others, List.filter_map, List.filter_filter, Function.comp_def, Bool.and_comm]

/-- Read each stage at the launch of its next flight. The other
two families, the clock and all the event sites are unchanged. -/
def restrict (d : Diagram) (t : Tracks D) (h : Joins D) (σ : Segment D → ℝ)
    (P : Index D) : Diagram :=
  { d with
    stage := fun i p => match p with
      | .fast => ((t i).filter (keep h P)).map (frame σ 0)
      | _ => d.stage i p
    paths := fun i p => match p with
      | .fast => ((t i).filter (keep h P)).map (track σ)
      | _ => d.paths i p }

theorem Marking.layout (a : Marking d n σ t) (lay : d.Layout n) (h : Joins D) (P : Index D) :
    (restrict d t h σ P).Layout n := by
  refine ⟨lay.zero, lay.forward, lay.later, lay.horizon, lay.distinct, ?_, ?_⟩
  · intro i hi p
    cases p with
    | fast =>
      refine ⟨0, ?_⟩
      simp only [List.rotate_zero, Diagram.start, restrict, List.map_map, Function.comp_def, frame]
    | contact => exact lay.launch i hi contact
    | slow => exact lay.launch i hi slow
  · intro i hi p
    cases p with
    | fast =>
      have eq : (restrict d t h σ P).finish i fast =
          ((t i).filter (keep h P)).map (frame σ (d.dt i)) := by
        simp only [Diagram.finish, restrict, List.map_map]
        rfl
      rw [eq]
      change Cyclic (away (d.site i) _) (away (d.site i)
        (((t (i+1)).filter (keep h P)).map (frame σ 0)))
      rw [away_frame, away_frame]
      exact (a.unchanged i hi).cyclic h P
    | contact => exact lay.unchanged i hi contact
    | slow => exact lay.unchanged i hi slow

theorem Marking.motion (a : Marking d n σ t) (c : Control d n A K v C)
    (h : Joins D) (P : Index D) (b : Kind) (hi : i < n) :
    Speeds v C (d.dt i) ((restrict d t h σ P).paths i fast)
      ((restrict d t h σ P).paths i b.partner) := by
  intro f hf g hg
  by_cases active : 0 < d.dt i
  case neg =>
    have zero : d.dt i = 0 := le_antisymm (le_of_not_gt active)
      (sub_nonneg.mpr (c.layout.forward i hi))
    exact ⟨by rw [zero, Set.Icc_self]; exact continuousOn_singleton _ _,
      fun _ _ hu lt hv => ((hu.trans_lt lt).not_ge (hv.trans_eq zero)).elim⟩
  have mem : f ∈ d.paths i fast := by
    apply (a.paths i hi active).subset
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
    exact List.mem_map.mpr ⟨u, (List.mem_filter.mp hu).1, rfl⟩
  cases b with
  | contact => exact (c.motion i hi).right f mem g hg
  | opposite => exact (c.motion i hi).both f mem g hg

theorem Control.restrict_partner (c : Control d n A K v C) (b : Kind) (hj : j ≤ n)
    (t : Tracks D) (h : Joins D) (σ : Segment D → ℝ) (P : Index D) :
    (∀ i ≤ j, mass ((restrict d t h σ P).stage i b.partner) ≤ b.cap A K) ∧
    (1 + C) * b.cap A K + 2 * losses (restrict d t h σ P) b.partner j +
      2 * b.cap A K ≤ b.coeff A K C := by
  cases b with
  | contact => exact c.partner .contact hj
  | opposite => exact c.partner .opposite hj

variable {date : ℕ → ℝ} {stop : Index D → ℕ} {b : Kind}

/-- Check the original list, once per kind, against the full diagram.
Only nonzero entries are relevant. The position of an arriving track
is compared modulo one, also for a flight of duration zero. -/
def Placed (d : Diagram) (t : Tracks D) (h : Joins D) (σ : Segment D → ℝ)
    (L : List (Item D)) (date : ℕ → ℝ) (stop : Index D → ℕ) (b : Kind) : Prop :=
  ((active σ L b).map (place date)).Nodup ∧
    ∀ u ∈ active σ L b, ∃ i < stop (owner h u.1), d.point i = place date u ∧
      u.2 ∈ d.input i b.partner ∧
      ∃ f ∈ t i, f.1 = u.1 ∧ Int.fract (f.2 (d.dt i)) = Int.fract (d.site i)

theorem Placed.incident (a : Placed d t h σ L date stop b) (P : Index D) :
    Incident (restrict d t h σ P) (stop P) b.partner date σ (visits h σ L P b) := by
  constructor
  · exact a.1.sublist ((List.filter_sublist ..).map _)
  intro u hu
  obtain ⟨hu, hu'⟩ := List.mem_filter.mp hu
  have hp : owner h u.1 = P := of_decide_eq_true hu'
  obtain ⟨i, hi, he, hg, f, hf, eq, hx⟩ := a.2 u hu
  rw [hp] at hi
  refine ⟨i, hi, he, ?_, ?_⟩
  · have mem : f ∈ (t i).filter (keep h P) :=
      List.mem_filter.mpr ⟨hf, by simp [keep, eq, hp]⟩
    have endmem : frame σ (d.dt i) f ∈ (restrict d t h σ P).finish i fast :=
      List.mem_map.mpr ⟨track σ f, List.mem_map.mpr ⟨f, mem, rfl⟩, rfl⟩
    have hit : atSite (d.site i) (frame σ (d.dt i) f) = true := decide_eq_true hx
    apply Multiset.mem_coe.mpr
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨endmem, hit⟩, congrArg σ eq⟩
  · cases b <;> exact hg

variable {M : Point → ℝ} {k : EntropyStep.Factors}

/-- Single-strip application. The two choices of partner use the same
owner selection, time interval and source trace. -/
theorem product (c : Control d n A K v C) (a : Marking d n σ t)
    (z : Placed d t h σ L date stop b) (P : Index D) (hj : stop P ≤ n)
    (s : Supply (restrict d t h σ P) (stop P) m) {B : ℝ} (hk : b.coeff A K C ≤ B) :
    EntropyStep.products (b.read (entries h σ L P)) ≤ B * m := by
  rw [entries_products]
  obtain ⟨caps, coeff⟩ := c.restrict_partner b hj t h σ P
  exact product_of_geometry (a.layout c.layout h P) hj c.positive c.speed
    (fun i hi => a.motion c h P b (hi.trans_le hj)) s caps (coeff.trans hk) (z.incident P)

/-- Geometric and source data shared by the two product fields. Each
strip uses a prefix ending before its terminal interaction. -/
structure Geometry (h : Joins D) (σ : Segment D → ℝ) (L : List (Item D))
    (M : Point → ℝ) (k : EntropyStep.Factors) where
  d : Diagram
  n : ℕ
  A : ℝ
  K : ℝ
  v : ℝ
  C : ℝ
  tracks : Tracks D
  date : ℕ → ℝ
  stop : Index D → ℕ
  control : Control d n A K v C
  marking : Marking d n σ tracks
  prefix_le : ∀ P, stop P ≤ n
  supply : ∀ P, Supply (restrict d tracks h σ P) (stop P) (M P.val)
  placed : ∀ b, Placed d tracks h σ L date stop b
  contactCoeff : 64 * C ^ 2 * (K + A ^ 3) + 2 * K ≤ k.contact
  oppositeCoeff : 8 * C * A + 2 * A ≤ k.opposite

theorem Geometry.contacts (g : Geometry h σ L M k) (P : Index D) :
    EntropyStep.products (entries h σ L P).contacts ≤ k.contact * M P.val :=
  product g.control g.marking (g.placed .contact) P (g.prefix_le P) (g.supply P) g.contactCoeff

theorem Geometry.opposite (g : Geometry h σ L M k) (P : Index D) :
    EntropyStep.products (entries h σ L P).opposite ≤ k.opposite * M P.val :=
  product g.control g.marking (g.placed .opposite) P (g.prefix_le P) (g.supply P) g.oppositeCoeff

end StripProduct
end PeriodicEuler
end
end
