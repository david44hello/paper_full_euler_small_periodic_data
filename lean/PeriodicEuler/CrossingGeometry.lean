-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PrefixLink

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace PeriodicEuler
namespace PrefixLink
set_option autoImplicit false

namespace CrossingGeometry

open Crossings
open UnitInteractions (Event Output front)
open OneStep (Run)
open scoped Classical

/-! A finite spatial record for Lemmas 2.3 and 2.4. A stage lists the fronts
just after the preceding event. Interval i ends at event i, before its local
replacement. All three projections use the same clock and the same fronts.
At a simultaneous group only its first interval has positive length. -/

inductive Family
  | fast | contact | slow

open Family

/-- Agreement in circular order, allowing a new cut and independent lifts. -/
def Cyclic (s t : List Front) : Prop :=
  ∃ n : ℕ, (s.map Front.rep).rotate n = t.map Front.rep

theorem Cyclic.same {s t : List Front} (h : Cyclic s t) : Same s t := by
  obtain ⟨n, hn⟩ := h
  unfold Same
  rw [← hn]
  exact (List.rotate_perm _ _).symm

def atSite (x : ℝ) (f : Front) : Bool := decide (Int.fract f.x = Int.fract x)

def localSigns (x : ℝ) (s : List Front) := (s.filter (atSite x)).map Front.σ

def away (x : ℝ) (s : List Front) := s.filter fun f => !(atSite x f)

/-- Move the whole packet to a common lift of its site. -/
theorem split_site (x : ℝ) (s : List Front) :
    Same s (packet x (localSigns x s) ++ away x s) := by
  have eq : (packet x (localSigns x s)).map Front.rep =
      (s.filter (atSite x)).map Front.rep := by
    simp only [packet, localSigns, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro f hf
    have hx : Int.fract f.x = Int.fract x :=
      of_decide_eq_true (List.mem_filter.mp hf).2
    simp only [Front.rep, hx]
  rw [Same, List.map_append, eq, ← List.map_append]
  exact ((List.filter_append_perm (atSite x) s).map Front.rep).symm

def roster (s : List Front) : Multiset ℝ := ↑(s.map Front.σ)

theorem roster_same {s t : List Front} (h : Same s t) : roster s = roster t := by
  apply Multiset.coe_eq_coe.mpr
  simpa only [List.map_map, Function.comp_def, Front.rep] using
    (List.Perm.map Front.σ h)

theorem mass_roster (s : List Front) : UnitInteractions.mass (roster s) = mass s := by
  simp only [UnitInteractions.mass, roster, Multiset.map_coe, Multiset.sum_coe,
    List.map_map, Function.comp_def, mass]
  rfl

theorem mass_signs (u : List ℝ) : UnitInteractions.mass ↑u = strength u := by
  simp only [UnitInteractions.mass, Multiset.map_coe, Multiset.sum_coe, strength]

theorem roster_packet (x : ℝ) (u : List ℝ) (s : List Front) :
    roster (packet x u ++ s) = (u : Multiset ℝ) + roster s := by
  simp [roster, packet, Function.comp_def, Multiset.coe_add]

theorem mass_same {s t : List Front} (h : Same s t) : mass s = mass t := by
  rw [← mass_roster, ← mass_roster, roster_same h]

/-- Times are relative to the beginning of the unit interval. Only stages
0 through n and flights 0 through n-1 are read on a prefix of length n. -/
structure Diagram where
  time : ℕ → ℝ
  site : ℕ → ℝ
  stage : ℕ → Family → List Front
  paths : ℕ → Family → List Track
  event : ℕ → Event
  primaryFast : ℕ → Bool

namespace Diagram

variable (D : Diagram)

def dt (i : ℕ) := D.time (i+1) - D.time i
def point (i : ℕ) := (D.time (i+1), Int.fract (D.site i))
def start (i : ℕ) (p : Family) := (D.paths i p).map (snapshot 0)
def finish (i : ℕ) (p : Family) := (D.paths i p).map (snapshot (D.dt i))

/-- The pre-event bystanders come from the actual final positions. -/
def change (i : ℕ) (p : Family) : Change where
  incoming := localSigns (D.site i) (D.finish i p)
  outgoing := localSigns (D.site i) (D.stage (i+1) p)
  rest := away (D.site i) (D.finish i p)

def input (i : ℕ) (p : Family) : Multiset ℝ := ↑(D.change i p).incoming
def output (i : ℕ) (p : Family) : Multiset ℝ := ↑(D.change i p).outgoing
def primary (i : ℕ) := if D.primaryFast i then fast else slow
def secondary (i : ℕ) := if D.primaryFast i then slow else fast

def history : History where
  event := D.event
  fast := D.primaryFast
  sounds i := roster (D.stage i fast) + roster (D.stage i slow)
  contacts i := roster (D.stage i contact)

/-- Only positions, strengths, order and time. Events at equal times have
distinct sites modulo one. The initial data are already resolved. -/
structure Layout (n : ℕ) : Prop where
  zero : D.time 0 = 0
  forward : ∀ i < n, D.time i ≤ D.time (i+1)
  later : 0 < n → 0 < D.time 1
  horizon : D.time n ≤ 1
  distinct : ∀ i < n, ∀ j < n, D.point i = D.point j → i = j
  launch : ∀ i < n, ∀ p, Cyclic (D.stage i p) (D.start i p)
  unchanged : ∀ i < n, ∀ p, Cyclic (away (D.site i) (D.finish i p))
    (away (D.site i) (D.stage (i+1) p))

/-- Read the local solver labels at the site, including absent fronts
and the fan convention. These conditions involve no bystanders. -/
structure Labels (i : ℕ) : Prop where
  xy : D.input i (D.primary i) = front (D.event i).x + front (D.event i).y
  z : D.input i (D.secondary i) = front (D.event i).z
  k : D.input i contact = front (D.event i).k
  u : Output (|(D.event i).x| + |(D.event i).y|) (D.event i).u (D.output i (D.primary i))
  v : Output |(D.event i).z| (D.event i).v (D.output i (D.secondary i))
  l : D.output i contact = front (D.event i).l

/-- Match the two scalar run totals to the spatial stages. -/
structure Reads (r : Run) : Prop where
  sound : ∀ i ≤ r.last, r.A i = mass (D.stage i fast) + mass (D.stage i slow)
  contactMass : ∀ i ≤ r.last, r.K i = mass (D.stage i contact)

variable {D} {n i j : ℕ} {p q : Family} {r : Run} {a k v C F G : ℝ}

theorem before (D : Diagram) (i : ℕ) (p : Family) :
    Same (D.finish i p) ((D.change i p).before (D.site i)) :=
  split_site _ _

theorem Layout.after (h : D.Layout n) (hi : i < n) (p : Family) :
    Same ((D.change i p).after (D.site i)) (D.stage (i+1) p) := by
  apply List.Perm.trans _ (List.Perm.symm (split_site (D.site i) (D.stage (i+1) p)))
  simp only [Change.after, change, List.map_append]
  exact List.Perm.append_left _ (h.unchanged i hi p).same

theorem Layout.rosters (h : D.Layout n) (hi : i < n) (p : Family) :
    roster (D.stage i p) = D.input i p + roster (D.change i p).rest ∧
    roster (D.stage (i+1) p) = D.output i p + roster (D.change i p).rest := by
  have move : roster (D.start i p) = roster (D.finish i p) := by
    simp only [start, finish, roster, List.map_map, Function.comp_def, snapshot]
  rw [roster_same (h.launch i hi p).same, move, roster_same (D.before i p),
    ← roster_same (h.after hi p), Change.before, Change.after, roster_packet, roster_packet]
  exact ⟨rfl, rfl⟩

/-- The family mass difference on the actual stages is exactly the
difference of packet masses. The entire flight has constant strength. -/
theorem Layout.mass_change (h : D.Layout n) (hi : i < n) (p : Family) :
    mass (D.stage i p) - mass (D.stage (i+1) p) =
      strength (D.change i p).incoming - strength (D.change i p).outgoing := by
  obtain ⟨hin, hout⟩ := h.rosters hi p
  rw [← mass_roster, ← mass_roster, hin, hout, UnitInteractions.mass_add,
    UnitInteractions.mass_add, add_sub_add_right_eq_sub, input, output, mass_signs, mass_signs]

theorem Layout.loss_eq (h : D.Layout n) (hi : i < n) (p : Family) :
    (D.change i p).loss = decrease (mass (D.stage i p)) (mass (D.stage (i+1) p)) := by
  unfold Change.loss decrease
  rw [h.mass_change hi]

theorem sound_order (D : Diagram) (i j : ℕ) :
    D.history.sounds j =
      roster (D.stage j (D.primary i)) + roster (D.stage j (D.secondary i)) := by
  cases h : D.primaryFast i <;> simp [history, primary, secondary, h, add_comm]

theorem physical (h : D.Layout r.last) (lab : ∀ i < r.last, D.Labels i)
    (read : D.Reads r) : Physical r D.history := by
  constructor
  · intro i hi
    simp only [read.sound i hi, history, UnitInteractions.mass_add, mass_roster]
  · intro i hi
    simp only [read.contactMass i hi, history, mass_roster]
  · intro i hi
    have e := lab i hi
    obtain ⟨h₁, h₂⟩ := h.rosters hi (D.primary i)
    obtain ⟨h₃, h₄⟩ := h.rosters hi (D.secondary i)
    rw [D.sound_order i i, D.sound_order i (i+1), h₁, h₂, h₃, h₄, e.xy, e.z,
      add_add_add_comm, add_add_add_comm (D.output _ _)]
    exact .mk _ _ _ e.u e.v
  · intro i hi
    obtain ⟨h₁, h₂⟩ := h.rosters hi contact
    rw [(lab i hi).k] at h₁
    rw [(lab i hi).l] at h₂
    exact ⟨_, h₁, h₂⟩

theorem Labels.masses (e : D.Labels i) :
    packetMass (D.change i fast) = D.history.fastPacket i ∧
    packetMass (D.change i contact) = D.history.contactPacket i ∧
    packetMass (D.change i slow) = D.history.slowPacket i := by
  have eq (p : Family) : packetMass (D.change i p) =
      (UnitInteractions.mass (D.input i p), UnitInteractions.mass (D.output i p)) := by
    simp only [packetMass, input, output, mass_signs]
  have hp : packetMass (D.change i (D.primary i)) = D.history.primary i := by
    rw [eq, e.xy, UnitInteractions.mass_add, UnitInteractions.mass_front,
      UnitInteractions.mass_front, e.u.total]
    rfl
  have hs : packetMass (D.change i (D.secondary i)) = D.history.secondary i := by
    rw [eq, e.z, UnitInteractions.mass_front, e.v.total]
    rfl
  have hk : packetMass (D.change i contact) = D.history.contactPacket i := by
    rw [eq, e.k, e.l, UnitInteractions.mass_front, UnitInteractions.mass_front]
    rfl
  cases hb : D.primaryFast i <;>
    simp only [primary, secondary, History.fastPacket, History.slowPacket, history,
      hb, Bool.false_eq_true, ↓reduceIte] at hp hs hk ⊢ <;> exact ⟨by assumption, hk, by assumption⟩

/-! Two steps per event, even if the clock does not advance. -/

def flight (D : Diagram) (p q : Family) (i : ℕ) : Step :=
  .motion (D.dt i) (D.paths i p) (D.paths i q)

def edit (D : Diagram) (p q : Family) (i : ℕ) : Step :=
  .interaction (D.site i) (D.change i p) (D.change i q)

def steps (D : Diagram) (p q : Family) (j : ℕ) : List Step :=
  (List.range j).flatMap fun i => [D.flight p q i, D.edit p q i]

def state (D : Diagram) (p q : Family) (j : ℕ) : Config :=
  ⟨D.stage j p, D.stage j q⟩

def lastState (D : Diagram) (p q : Family) : ℕ → Config
  | 0 => D.state p q 0
  | i+1 => (D.edit p q i).finish

theorem steps_succ (D : Diagram) (p q : Family) (j : ℕ) :
    D.steps p q (j+1) = D.steps p q j ++ [D.flight p q j, D.edit p q j] := by
  simp [steps, List.range_succ]

theorem Layout.time_le (h : D.Layout n) (hij : i ≤ j) (hj : j ≤ n) :
    D.time i ≤ D.time j := by
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (h.forward j hj)

theorem Layout.duration_eq (h : D.Layout n) (p q : Family) (j : ℕ) :
    duration (D.steps p q j) = D.time j := by
  induction j with
  | zero => simp [steps, duration, h.zero]
  | succ j ih =>
    rw [steps_succ]
    simp only [duration, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, flight, edit, Step.time, add_zero] at ih ⊢
    rw [ih, dt]
    ring

theorem replacements (D : Diagram) (p q : Family) (j : ℕ) :
    (D.steps p q j).filterMap replacement = (List.range j).map fun i =>
      (packetMass (D.change i p), packetMass (D.change i q)) := by
  induction j with
  | zero => simp [steps]
  | succ j ih =>
    rw [steps_succ, List.filterMap_append, ih, List.range_succ]
    simp [flight, edit, List.filterMap_cons, replacement]

private theorem schedule_append {s t u : Config} {es fs : List Step}
    (h : Schedule v C F G s es t) (k : Schedule v C F G t fs u) :
    Schedule v C F G s (es ++ fs) u := by
  induction h with
  | nil => exact k
  | cons join bound speed _ ih => exact .cons join bound speed (ih k)

theorem Layout.last_matches (h : D.Layout n) (hj : j ≤ n) (p q : Family) :
    (D.lastState p q j).Matches (D.state p q j) := by
  cases j with
  | zero => exact ⟨List.Perm.rfl, List.Perm.rfl⟩
  | succ i => exact ⟨h.after (i := i) hj p, h.after (i := i) hj q⟩

private theorem bound_of_match {s t : Config} (h : s.Matches t) (b : t.Bounded F G) :
    s.Bounded F G := by
  rw [Config.Bounded, mass_same h.1, mass_same h.2]
  exact b

theorem mass_move (D : Diagram) (i : ℕ) (p : Family) :
    mass (D.finish i p) = mass (D.start i p) := by
  simp only [start, finish, mass, List.map_map, Function.comp_def, snapshot, Front.weight]

/-- The only estimates here are on the actual front masses at stages and
the relative speeds of paths inside a single interval. -/
theorem schedule (h : D.Layout n) (hj : j ≤ n)
    (caps : ∀ i ≤ j, (D.state p q i).Bounded F G)
    (speed : ∀ i < j, Speeds v C (D.dt i) (D.paths i p) (D.paths i q)) :
    Schedule v C F G (D.state p q 0) (D.steps p q j) (D.lastState p q j) := by
  induction j with
  | zero => exact .nil (caps 0 le_rfl)
  | succ i ih =>
    have hi : i < n := hj
    have hb := caps i (Nat.le_succ _)
    have launch : (D.state p q i).Matches (D.flight p q i).start :=
      ⟨(h.launch i hi p).same, (h.launch i hi q).same⟩
    have prev := h.last_matches hi.le p q
    have link : (D.lastState p q i).Matches (D.flight p q i).start :=
      ⟨List.Perm.trans prev.1 launch.1, List.Perm.trans prev.2 launch.2⟩
    have startBound : (D.flight p q i).start.Bounded F G :=
      bound_of_match (t := D.state p q i)
        ⟨List.Perm.symm launch.1, List.Perm.symm launch.2⟩ hb
    have endBound : (D.flight p q i).finish.Bounded F G := by
      change mass (D.finish i p) ≤ F ∧ mass (D.finish i q) ≤ G
      rw [mass_move, mass_move]
      exact startBound
    have join : (D.flight p q i).finish.Matches (D.edit p q i).start :=
      ⟨D.before i p, D.before i q⟩
    rw [steps_succ]
    refine schedule_append (ih hi.le (fun m hm => caps m (hm.trans (Nat.le_succ _)))
      (fun m hm => speed m (hm.trans (Nat.lt_succ_self _)))) ?_
    exact .cons link startBound ⟨sub_nonneg.mpr (h.forward i hi), speed i (Nat.lt_succ_self i)⟩
      (.cons join (bound_of_match ⟨List.Perm.symm join.1, List.Perm.symm join.2⟩ endBound)
        trivial (.nil (bound_of_match (h.last_matches hj p q) (caps _ le_rfl))))

/-! Locate each incident pair in the flight that actually brought it to
the site. Intervening replacements at that time occur at different sites. -/

def present (s : List Front) (x σ : ℝ) : Prop := ⟨x, σ⟩ ∈ s.map Front.rep

variable {x σ : ℝ}

theorem present_input (hm : σ ∈ D.input i p) :
    present (D.finish i p) (Int.fract (D.site i)) σ := by
  change σ ∈ (↑(localSigns (D.site i) (D.finish i p)) : Multiset ℝ) at hm
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hm)
  obtain ⟨hf, hx⟩ := List.mem_filter.mp hf
  have he : Int.fract f.x = Int.fract (D.site i) := of_decide_eq_true hx
  exact List.mem_map.mpr ⟨f, hf, by simp [Front.rep, he]⟩

theorem Layout.previous (h : D.Layout n) (hi : i < n)
    (hx : x ≠ Int.fract (D.site i)) (hm : present (D.stage (i+1) p) x σ) :
    present (D.finish i p) x σ := by
  have hmem := (List.Perm.mem_iff (h.after hi p)).mpr hm
  rw [Change.after, List.map_append] at hmem
  rcases List.mem_append.mp hmem with hsite | hrest
  · obtain ⟨f, hf, he⟩ := List.mem_map.mp hsite
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
    exact (hx (congrArg Front.x he).symm).elim
  · apply (List.Perm.mem_iff (D.before i p)).mpr
    rw [Change.before, List.map_append]
    exact List.mem_append.mpr (.inr hrest)

theorem Layout.no_motion (h : D.Layout n) (hi : i < n) (hz : D.dt i = 0)
    (hm : present (D.finish i p) x σ) : present (D.stage i p) x σ := by
  apply (List.Perm.mem_iff (h.launch i hi p).same).mpr
  simpa only [present, finish, hz, start] using hm

/-- For an event m, trace a pair backwards through the part of its
simultaneous group ending at i. Both fronts use the very same flight. -/
theorem Layout.source (h : D.Layout n) {m : ℕ} (hm : m < n) (hi : i ≤ m)
    (ht : D.time (i+1) = D.time (m+1)) {w : ℝ × ℝ}
    (hf : present (D.finish i p) (Int.fract (D.site m)) w.1)
    (hg : present (D.finish i q) (Int.fract (D.site m)) w.2) :
    ∃ u ≤ i, D.time (u+1) = D.time (m+1) ∧ 0 < D.dt u ∧
      present (D.finish u p) (Int.fract (D.site m)) w.1 ∧
      present (D.finish u q) (Int.fract (D.site m)) w.2 := by
  induction i with
  | zero =>
    refine ⟨0, le_rfl, ht, ?_, hf, hg⟩
    rw [dt, h.zero, sub_zero]
    exact h.later (hi.trans_lt hm)
  | succ i ih =>
    have hn := hi.trans_lt hm
    rcases (sub_nonneg.mpr (h.forward _ hn)).eq_or_lt with hz | hp
    · have ht' := (sub_eq_zero.mp hz.symm).symm.trans ht
      have hx : Int.fract (D.site m) ≠ Int.fract (D.site i) := by
        intro he
        have eq := h.distinct i (Nat.lt_of_succ_lt hn) m hm (Prod.ext ht' he.symm)
        exact (Nat.ne_of_lt hi) eq
      obtain ⟨u, hu, hrest⟩ := ih (Nat.le_of_succ_le hi) ht'
        (h.previous (Nat.lt_of_succ_lt hn) hx (h.no_motion hn hz.symm hf))
        (h.previous (Nat.lt_of_succ_lt hn) hx (h.no_motion hn hz.symm hg))
      exact ⟨u, hu.trans (Nat.le_succ _), hrest⟩
    · exact ⟨_, le_rfl, ht, hp, hf, hg⟩

/-- Keep the spacetime point until after the multiplicity argument. -/
abbrev Tagged := (ℝ × ℝ) × (ℝ × ℝ)

def tagged (D : Diagram) (p q : Family) (i : ℕ) : List Tagged :=
  (D.paths i p).flatMap fun f => (D.paths i q).flatMap fun g =>
    (arrival (D.dt i) f g).map fun w =>
      ((D.time (i+1), Int.fract (f.x (D.dt i))), w)

theorem forget_tags (D : Diagram) (p q : Family) (j : ℕ) :
    ((List.range j).flatMap (D.tagged p q)).map Prod.snd =
      (D.steps p q j).flatMap arrivals := by
  simp [steps, flight, edit, tagged, List.flatMap_assoc, List.map_flatMap,
    arrivals, Function.comp_def]

theorem present_track (hm : present (D.finish i p) x σ) :
    ∃ f ∈ D.paths i p, Int.fract (f.x (D.dt i)) = x ∧ f.σ = σ := by
  simp only [present, finish, List.map_map, Function.comp_def, Front.rep, snapshot,
    List.mem_map, Front.mk.injEq] at hm
  exact hm

theorem Layout.tagged_mem (h : D.Layout n) (hj : j ≤ n) (hi : i < j)
    {w : ℝ × ℝ} (hf : w.1 ∈ D.input i p) (hg : w.2 ∈ D.input i q) :
    (D.point i, w) ∈ (List.range j).flatMap (D.tagged p q) := by
  obtain ⟨u, hu, ht, hd, hf', hg'⟩ := h.source (w := w) (hi.trans_le hj) le_rfl rfl
    (present_input hf) (present_input hg)
  obtain ⟨f, hf, hx, hs⟩ := present_track hf'
  obtain ⟨g, hg, hy, hr⟩ := present_track hg'
  have meet : D.dt u ∈ meetingTimes (D.dt u) (gap f g) :=
    ⟨⟨hd, le_rfl⟩, Int.fract_eq_fract.mp (hy.trans hx.symm)⟩
  refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr (hu.trans_lt hi), ?_⟩
  refine List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨g, hg, ?_⟩⟩
  simp [arrival, meet, point, ht, hx, hs, hr]

private theorem incident_list (w : ℕ → ℝ × ℝ) (l : List ℕ) :
    (l.flatMap fun i => incident (w i)) =
      (l.filter fun i => decide ((w i).1 * (w i).2 ≠ 0)).map w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases he : (w i).1 * (w i).2 = 0 <;> simp [incident, he]

/-- Distinct physical events require distinct arrivals even when all
strengths are identical. Forgetting the tags preserves subpermutation. -/
theorem hits (h : D.Layout n) (hj : j ≤ n) {w : ℕ → ℝ × ℝ}
    (inputs : ∀ i < j, (w i).1 * (w i).2 ≠ 0 →
      (w i).1 ∈ D.input i p ∧ (w i).2 ∈ D.input i q) :
    ((List.range j).flatMap fun i => incident (w i)).Subperm
      ((D.steps p q j).flatMap arrivals) := by
  let active := (List.range j).filter fun i => decide ((w i).1 * (w i).2 ≠ 0)
  let tag := fun i => (D.point i, w i)
  have lt {i : ℕ} (hi : i ∈ active) : i < j :=
    List.mem_range.mp (List.mem_filter.mp hi).1
  have nd : (active.map tag).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro i hi m hm eq
    exact h.distinct i ((lt hi).trans_le hj) m ((lt hm).trans_le hj) (congrArg Prod.fst eq)
  have sub : (active.map tag).Subperm ((List.range j).flatMap (D.tagged p q)) := by
    apply nd.subperm
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hf, hg⟩ := inputs i (lt hi) (of_decide_eq_true (List.mem_filter.mp hi).2)
    exact h.tagged_mem hj (lt hi) hf hg
  obtain ⟨l, perm, sl⟩ := List.subperm_iff.mp sub
  rw [incident_list, ← forget_tags]
  refine List.subperm_iff.mpr ⟨l.map Prod.snd, perm.map _, ?_⟩
  simpa only [List.map_map, Function.comp_def, tag, active] using sl.map Prod.snd

/-! Signed incident pairs and packet masses for the three projections. -/

private theorem mem_front {z : ℝ} (hz : z ≠ 0) : z ∈ front z := by
  simp [front, hz]

theorem Labels.x_mem (e : D.Labels i) (hx : (D.event i).x ≠ 0) :
    (D.event i).x ∈ D.input i (D.primary i) := by
  rw [e.xy]
  exact Multiset.mem_add.mpr (.inl (mem_front hx))

theorem Labels.z_mem (e : D.Labels i) (hz : (D.event i).z ≠ 0) :
    (D.event i).z ∈ D.input i (D.secondary i) := by
  rw [e.z]
  exact mem_front hz

theorem Labels.k_mem (e : D.Labels i) (hk : (D.event i).k ≠ 0) :
    (D.event i).k ∈ D.input i contact := by
  rw [e.k]
  exact mem_front hk

theorem Labels.fast_contact (e : D.Labels i)
    (hn : (D.history.fastContact i).1 * (D.history.fastContact i).2 ≠ 0) :
    (D.history.fastContact i).1 ∈ D.input i fast ∧
    (D.history.fastContact i).2 ∈ D.input i contact := by
  cases he : D.primaryFast i <;> simp [History.fastContact, history, he] at hn ⊢
  exact ⟨by simpa [primary, he] using e.x_mem hn.1, e.k_mem hn.2⟩

theorem Labels.contact_slow (e : D.Labels i)
    (hn : (D.history.contactSlow i).1 * (D.history.contactSlow i).2 ≠ 0) :
    (D.history.contactSlow i).1 ∈ D.input i contact ∧
    (D.history.contactSlow i).2 ∈ D.input i slow := by
  cases he : D.primaryFast i <;> simp [History.contactSlow, history, he] at hn ⊢
  exact ⟨e.k_mem hn.1, by simpa [primary, he] using e.x_mem hn.2⟩

theorem Labels.opposite (e : D.Labels i)
    (hn : (D.history.opposite i).1 * (D.history.opposite i).2 ≠ 0) :
    (D.history.opposite i).1 ∈ D.input i fast ∧
    (D.history.opposite i).2 ∈ D.input i slow := by
  cases he : D.primaryFast i <;> simp [History.opposite, history, he] at hn ⊢
  · exact ⟨by simpa [secondary, he] using e.z_mem hn.1,
      by simpa [primary, he] using e.x_mem hn.2⟩
  · exact ⟨by simpa [primary, he] using e.x_mem hn.1,
      by simpa [secondary, he] using e.z_mem hn.2⟩

theorem projection (h : D.Layout n) (hj : j ≤ n) (hv : 0 < v) (hC : v ≤ C)
    {w : ℕ → ℝ × ℝ} {f g : ℕ → Packet}
    (caps : ∀ i ≤ j, (D.state p q i).Bounded F G)
    (speed : ∀ i < j, Speeds v C (D.dt i) (D.paths i p) (D.paths i q))
    (inputs : ∀ i < j, (w i).1 * (w i).2 ≠ 0 →
      (w i).1 ∈ D.input i p ∧ (w i).2 ∈ D.input i q)
    (packets : ∀ i < j, packetMass (D.change i p) = f i ∧
      packetMass (D.change i q) = g i) :
    Projection j C F G w f g := by
  refine .mk hv hC (schedule h hj caps speed) ?_ (hits h hj inputs) ?_
  · rw [h.duration_eq]
    exact (h.time_le hj le_rfl).trans h.horizon
  · rw [replacements]
    apply List.map_congr_left
    intro i hi
    obtain ⟨hf, hg⟩ := packets i (List.mem_range.mp hi)
    exact Prod.ext hf hg

/-- Pairwise secant bounds, allowing corners due to nonphysical fronts. -/
structure Motion (D : Diagram) (v C : ℝ) (i : ℕ) : Prop where
  right : Speeds v C (D.dt i) (D.paths i fast) (D.paths i contact)
  left : Speeds v C (D.dt i) (D.paths i contact) (D.paths i slow)
  both : Speeds v C (D.dt i) (D.paths i fast) (D.paths i slow)

theorem Motion.zero (hz : D.dt i = 0) : D.Motion v C i := by
  have pair (f g : Track) : Relative v C (D.dt i) (gap f g) := by
    rw [hz]
    constructor
    · rw [Set.Icc_self]
      apply continuousOn_singleton
    · intro s t hs hst ht
      exact ((hs.trans_lt hst).not_ge ht).elim
  exact ⟨fun f _ g _ => pair f g, fun f _ g _ => pair f g, fun f _ g _ => pair f g⟩

theorem Motion.weaken {u : ℝ} (h : D.Motion v C i) (hu : u ≤ v) : D.Motion u C i := by
  have lower {s t : List Track} (b : Speeds v C (D.dt i) s t) :
      Speeds u C (D.dt i) s t := by
    intro f hf g hg
    have rel := b f hf g hg
    refine ⟨rel.continuous, ?_⟩
    intro a z ha haz hz
    obtain ⟨hl, hr⟩ := rel.speed a z ha haz hz
    exact ⟨(mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr haz.le)).trans hl, hr⟩
  exact ⟨lower h.right, lower h.left, lower h.both⟩

/-- A positive lower speed may be chosen separately on each nonempty
flight. The finite prefix supplies the common constant for the schedules. -/
theorem Motion.uniform (h : D.Layout n) (hj : j ≤ n) (hc : 0 < C)
    (each : ∀ i < j, 0 < D.dt i → ∃ u, 0 < u ∧ D.Motion u C i) :
    ∃ v, 0 < v ∧ v ≤ C ∧ ∀ i < j, D.Motion v C i := by
  induction j with
  | zero => exact ⟨C, hc, le_rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ j ih =>
    obtain ⟨v, hv, hb, prev⟩ := ih (Nat.le_of_succ_le hj)
      fun i hi => each i (Nat.lt_succ_of_lt hi)
    have last : ∃ u, 0 < u ∧ D.Motion u C j := by
      rcases (sub_nonneg.mpr (h.forward j hj)).eq_or_lt with hz | ht
      · exact ⟨v, hv, .zero hz.symm⟩
      · exact each j (Nat.lt_succ_self _) ht
    obtain ⟨u, hu, last⟩ := last
    refine ⟨min v u, lt_min hv hu, (min_le_left _ _).trans hb, ?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
    · exact last.weaken (min_le_right _ _)
    · exact (prev i hi).weaken (min_le_left _ _)

/-- All three projections from the same finite physical execution.
No motion or local label past event j-1 is used. -/
theorem schedules (h : D.Layout r.last) (read : D.Reads r) (hj : j ≤ r.last)
    (caps : ∀ i ≤ j, r.Fits a k i) (lab : ∀ i < j, D.Labels i)
    (hc : 0 < C) (each : ∀ i < j, 0 < D.dt i → ∃ u, 0 < u ∧ D.Motion u C i) :
    Schedules D.history j a k C := by
  obtain ⟨v, hv, hC, move⟩ := Motion.uniform h hj hc each
  have hb (i : ℕ) (hi : i ≤ j) :
      mass (D.stage i fast) ≤ a ∧ mass (D.stage i contact) ≤ k ∧
      mass (D.stage i slow) ≤ a := by
    obtain ⟨ha, hk⟩ := caps i hi
    rw [read.sound i (hi.trans hj)] at ha
    rw [read.contactMass i (hi.trans hj)] at hk
    exact ⟨(le_add_of_nonneg_right (mass_nonneg _)).trans ha, hk,
      (le_add_of_nonneg_left (mass_nonneg _)).trans ha⟩
  constructor
  · exact projection (p := fast) (q := contact) h hj hv hC
      (fun i hi => ⟨(hb i hi).1, (hb i hi).2.1⟩) (fun i hi => (move i hi).right)
      (fun i hi => (lab i hi).fast_contact)
      (fun i hi => ⟨(lab i hi).masses.1, (lab i hi).masses.2.1⟩)
  · exact projection (p := contact) (q := slow) h hj hv hC
      (fun i hi => ⟨(hb i hi).2.1, (hb i hi).2.2⟩) (fun i hi => (move i hi).left)
      (fun i hi => (lab i hi).contact_slow)
      (fun i hi => ⟨(lab i hi).masses.2.1, (lab i hi).masses.2.2⟩)
  · exact projection (p := fast) (q := slow) h hj hv hC
      (fun i hi => ⟨(hb i hi).1, (hb i hi).2.2⟩) (fun i hi => (move i hi).both)
      (fun i hi => (lab i hi).opposite)
      (fun i hi => ⟨(lab i hi).masses.1, (lab i hi).masses.2.2⟩)

/-! An alternative to pairwise input. Use signed speed ranges on the
individual lifted trajectories, including stationary contacts. -/

structure Moves (lo hi T : ℝ) (f : Track) : Prop where
  continuous : ContinuousOn f.x (Set.Icc 0 T)
  speed : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
    lo * (t - s) ≤ f.x t - f.x s ∧ f.x t - f.x s ≤ hi * (t - s)

namespace Moves

variable {lo hi lo' hi' T : ℝ} {f g : Track}

theorem affine (x speed σ : ℝ) (hl : lo ≤ speed) (hr : speed ≤ hi) :
    Moves lo hi T ⟨fun t => x + speed * t, σ⟩ := by
  refine ⟨by dsimp; fun_prop, ?_⟩
  intro s t _ hst _
  have ht := (sub_pos.mpr hst).le
  dsimp
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hl ht,
    mul_le_mul_of_nonneg_right hr ht]

theorem stationary (fixed : ∀ t ∈ Set.Icc 0 T, f.x t = f.x 0) : Moves 0 0 T f := by
  refine ⟨continuousOn_const.congr fixed, ?_⟩
  intro s t hs hst ht
  rw [fixed s ⟨hs, hst.le.trans ht⟩, fixed t ⟨hs.trans hst.le, ht⟩]
  simp

theorem relative (hf : Moves lo hi T f) (hg : Moves lo' hi' T g)
    (hl : v ≤ lo - hi') (hr : hi - lo' ≤ C) : Relative v C T (gap f g) := by
  refine ⟨hg.continuous.sub hf.continuous, ?_⟩
  intro s t hs hst ht
  have h₁ := hf.speed s t hs hst ht
  have h₂ := hg.speed s t hs hst ht
  have hp := (sub_pos.mpr hst).le
  unfold gap
  constructor <;> linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hl hp,
    mul_le_mul_of_nonneg_right hr hp]

end Moves

/-- The sound speed ranges may be asymmetric. Their two upper bounds
add up to at most the common relative speed cap. -/
theorem Motion.of_velocities {u w : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hc : u + w ≤ C)
    (right : ∀ f ∈ D.paths i fast, Moves v u (D.dt i) f)
    (fixed : ∀ g ∈ D.paths i contact, ∀ t ∈ Set.Icc 0 (D.dt i), g.x t = g.x 0)
    (left : ∀ f ∈ D.paths i slow, Moves (-w) (-v) (D.dt i) f) :
    D.Motion v C i := by
  have stop := fun g hg => Moves.stationary (fixed g hg)
  exact ⟨fun f hf g hg => (right f hf).relative (stop g hg) (by linarith) (by linarith),
    fun f hf g hg => (stop f hf).relative (left g hg) (by linarith) (by linarith),
    fun f hf g hg => (right f hf).relative (left g hg) (by linarith) (by linarith)⟩

/-- Optional construction of the scalar run directly from the stages.
The observation index and the state-valued profile are independent inputs. -/
def toRun (D : Diagram) (n : ℕ) (observe : ℝ → Fin (n+1)) (profile : Flow) : Run where
  last := n
  A i := mass (D.stage i fast) + mass (D.stage i slow)
  K i := mass (D.stage i contact)
  stage := observe
  profile := profile

theorem reads_toRun (D : Diagram) (n : ℕ) (observe : ℝ → Fin (n+1)) (profile : Flow) :
    D.Reads (D.toRun n observe profile) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {δ L b l : ℝ}

/-- Data on a single run. The solver and motion conditions are only used
where the corresponding incoming stages are capped. -/
structure Execution (D : Diagram) (r : Run) (Ω : Set E) (δ L C b l : ℝ) : Prop where
  layout : D.Layout r.last
  reads : D.Reads r
  labels : ∀ i < r.last, D.Labels i
  solve : ∀ i < r.last, r.Fits (3*b) (3*l + 2*b^2) i → Resolution Ω δ L (D.event i)
  move : ∀ i < r.last, 0 < D.dt i →
    (∀ m ≤ i, r.Fits (3*b) (3*l + 2*b^2) m) → ∃ v, 0 < v ∧ D.Motion v C i

theorem Execution.geometry (e : D.Execution r Ω δ L C b l) (hc : 0 < C) :
    Geometry r D.history Ω δ L C b l := by
  refine ⟨physical e.layout e.labels e.reads, e.solve, ?_⟩
  intro j hj _ caps
  exact schedules e.layout e.reads hj caps (fun i hi => e.labels i (hi.trans_le hj)) hc
    fun i hi ht => e.move i (hi.trans_le hj) ht fun m hm => caps m (hm.trans hi.le)

end Diagram
end CrossingGeometry

open CrossingGeometry
open OneStep (Run)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {δ L C a k b l c : ℝ} {R : ℕ → Run} {err : ℕ → ℝ}

/-- Replace the geometry field of tracking by ordered spatial data,
local solver labels and single-interval kinematics. -/
theorem Tracking.of_diagrams (scale : OneStep.Scale b l c) (num : Constants L δ C c)
    (vanish : Tendsto err atTop (𝓝 0))
    (initial : ∀ᶠ n in atTop, ∃ W D ε, Sampled (R n) a k W D ε ∧ samplingError W D ε ≤ err n)
    (events : ∀ᶠ n in atTop, ∃ d : Diagram, d.Execution (R n) Ω δ L C b l) :
    Tracking R err a k b l c Ω δ L C := by
  refine ⟨scale, num, vanish, initial, ?_⟩
  filter_upwards [events] with n hn
  obtain ⟨d, hd⟩ := hn
  exact ⟨d.history, hd.geometry (zero_lt_one.trans_le num.one)⟩

end PrefixLink
end PeriodicEuler
end
end
