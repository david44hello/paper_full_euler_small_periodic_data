-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Interaction
public import PeriodicEuler.Unit
public import PeriodicEuler.Crossings
public import PeriodicEuler.Sampling
public import PeriodicEuler.Step

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace PrefixLink

set_option autoImplicit false

open UnitInteractions
open OneStep (Run)

/-! Finite runs in the proof of Lemma 5.2. Only physical events are numbered.
A motion can include nonphysical crossings, since these preserve the signed
physical strengths. Each prefix stops immediately after its last replacement,
even in a group of events at a common time. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
  {L δ C c b l a k : ℝ} {r : Run} {i j : ℕ} {e : Event}

/-- C controls the solver and relative speeds. The larger c is the
coefficient used for both gains in the bootstrap. -/
structure Constants (L δ C c : ℝ) : Prop where
  chart : Interaction.Scale L δ
  solver : 44 * L ^ 2 ≤ C
  gain : 64 * C ^ 2 ≤ c

namespace Constants

variable (h : Constants L δ C c)
include h

theorem one : 1 ≤ C := by
  linarith only [h.chart.one, h.chart.sq, h.solver]

theorem le : C ≤ c := by
  have hsq : C ≤ C ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left h.one (zero_le_one.trans h.one)
  linarith only [hsq, sq_nonneg C, h.gain]

/-- The scale from Step already pays for absorption at the enlarged caps. -/
theorem small (hs : OneStep.Scale b l c) :
    32 * C ^ 2 * (3*b + (3*l + 2*b^2)) ≤ 1 := by
  have hc := zero_le_one.trans hs.one
  have hbl := add_nonneg hs.pos.le hs.nonneg
  linarith only [mul_le_mul_of_nonneg_left hs.enlarged (sq_nonneg C),
    mul_le_mul_of_nonneg_right h.gain hbl, mul_nonneg hc hbl, hs.small]

end Constants

/-- Either solve the Riemann problem, or implement signed superposition
for one of the same three binary input patterns. -/
inductive Resolution (Ω : Set E) (δ L : ℝ) (e : Event) : Prop where
  | accurate (input : Interaction.Inputs Ω δ L e)
  | simplified (binary : (e.y = 0 ∧ e.z = 0) ∨ (e.y = 0 ∧ e.k = 0) ∨ (e.z = 0 ∧ e.k = 0))
      (u : e.u = e.x + e.y) (v : e.v = e.z) (out : e.l = e.k)

theorem Resolution.solver (h : Resolution Ω δ L e) (hs : Interaction.Scale L δ)
    (hC : 44 * L ^ 2 ≤ C) : Event.Solver C e := by
  have hc : 0 ≤ C := le_trans (by positivity) hC
  cases h with
  | accurate input => exact input.solver hs hC
  | simplified binary u v out =>
    rcases binary with ⟨hy, hz⟩ | ⟨hy, hk⟩ | ⟨hz, hk⟩
    · refine .contact hy hz ?_ ?_ <;> simp only [u, v, out, hy, hz, add_zero,
        sub_self, abs_zero] <;> positivity
    · refine .different hy hk ?_
      simp only [u, v, out, hy, hk, add_zero, sub_self, abs_zero]
      positivity
    · refine .same hz hk ?_
      simp only [u, v, out, hz, hk, add_zero, sub_self, abs_zero]
      positivity

/-- Stage lists in one period. The label says whether the solver's first
sound family (x,y,u) is the faster one on the covering line. -/
structure History where
  event : ℕ → Event
  fast : ℕ → Bool
  sounds : ℕ → Multiset ℝ
  contacts : ℕ → Multiset ℝ

variable {d : History}

/-- At a binary interaction the bystanders are unchanged. The sound step
allows a fan at birth. A contact is inserted, changed or removed. -/
structure Physical (r : Run) (d : History) : Prop where
  sound : ∀ i ≤ r.last, r.A i = mass (d.sounds i)
  contact : ∀ i ≤ r.last, r.K i = mass (d.contacts i)
  soundStep : ∀ i < r.last, (d.event i).Step (d.sounds i) (d.sounds (i+1))
  contactStep : ∀ i < r.last, ∃ rest : Multiset ℝ,
    d.contacts i = front (d.event i).k + rest ∧
    d.contacts (i+1) = front (d.event i).l + rest

namespace Physical

variable (p : Physical r d)
include p

theorem incoming (hi : i < r.last) :
    |(d.event i).x| + |(d.event i).y| + |(d.event i).z| ≤ r.A i ∧
    |(d.event i).k| ≤ r.K i := by
  obtain ⟨rest, hin, _⟩ := p.contactStep i hi
  rw [p.sound i hi.le, p.contact i hi.le, hin, mass_add, mass_front]
  exact ⟨((p.soundStep i hi).account le_rfl).1, le_add_of_nonneg_right (mass_nonneg rest)⟩

/-- Net changes only cost the deviations from signed superposition.
This argument needs no smallness or solver hypothesis. -/
theorem changes (i : ℕ) (hi : i < r.last) :
    r.A (i+1) - r.A i ≤ (d.event i).N ∧ r.K (i+1) - r.K i ≤ (d.event i).M := by
  obtain ⟨rest, hin, hout⟩ := p.contactStep i hi
  rw [p.sound _ hi, p.sound _ hi.le, p.contact _ hi, p.contact _ hi.le, hin, hout,
    mass_add, mass_add, mass_front, mass_front, add_sub_add_right_eq_sub,
    ((p.soundStep i hi).account le_rfl).2.1]
  have hl : 0 ≤ (d.event i).L := add_nonneg (le_max_right _ _) (le_max_right _ _)
  exact ⟨(sub_le_self _ hl).trans (d.event i).increase_le, abs_sub_abs_le_abs_sub _ _⟩

/-- Translate all three solver cases into the local hypothesis of Step. -/
theorem interaction (hi : i < r.last) (sol : Event.Solver c (d.event i)) :
    Run.Interaction c (r.A i) (r.K i) (r.A (i+1) - r.A i) (r.K (i+1) - r.K i) := by
  obtain ⟨inA, inK⟩ := p.incoming hi
  obtain ⟨ha, hk⟩ := p.changes i hi
  unfold Event.N at ha
  unfold Event.M at hk
  cases sol with
  | contact hy hz s t =>
    simp only [hy, hz, abs_zero, add_zero, sub_zero] at inA ha
    rw [abs_mul, ← mul_assoc] at s
    exact .contact _ _ (abs_nonneg _) (abs_nonneg _) inA inK (ha.trans s) (hk.trans t)
  | different hy hz s =>
    simp only [hy, hz, abs_zero, add_zero, sub_zero] at inA ha hk
    rw [abs_mul, ← mul_assoc] at s
    refine .sounds _ _ _ (abs_nonneg _) (abs_nonneg _) inA
      (.inr (by rw [sq_abs, sq_abs])) ?_ ?_
    · exact ha.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans s)
    · exact hk.trans ((le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans s)
  | same hz hh s =>
    simp only [hz, hh, abs_zero, add_zero, sub_zero] at inA ha hk
    rw [abs_mul, ← mul_assoc] at s
    refine .sounds _ _ _ (abs_nonneg _) (abs_nonneg _) inA (.inl rfl) ?_ ?_
    · exact ha.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans s)
    · exact hk.trans ((le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans s)

theorem single (hs : OneStep.Scale b l c) (num : Constants L δ C c)
    (solve : ∀ i < r.last, r.Fits (2*b) (2*l + b^2) i → Resolution Ω δ L (d.event i)) :
    r.Single c b l := by
  apply Run.Single.of_interactions hs
  intro i hi h
  exact p.interaction hi ((solve i hi h).solver num.chart (num.solver.trans num.le))

theorem unitPrefix (hj : j ≤ r.last) (caps : ∀ i ≤ j, r.Fits a k i)
    (solve : ∀ i < j, Event.Solver C (d.event i)) :
    Prefix a C d.event d.sounds j := by
  refine ⟨?_, fun i hi => p.soundStep i (hi.trans_le hj), solve⟩
  intro i hi
  rw [← p.sound i (hi.trans hj)]
  exact (caps i hi).1

end Physical

/-! Reading a crossing schedule. The pairs recorded at the end of a motion
retain their multiplicities. Each nonzero product needs a distinct pair,
including when several replacements follow the very same motion. -/

section Schedules

open PeriodicEuler.Crossings
open scoped Classical

def product (w : ℝ × ℝ) := |w.1 * w.2|

/-- A meeting at the right endpoint on the circle. A zero-duration
interval contributes nothing, by the half-open convention for meetings. -/
def arrival (T : ℝ) (f g : Track) : List (ℝ × ℝ) :=
  if T ∈ meetingTimes T (gap f g) then [(f.σ, g.σ)] else []

def arrivals : Step → List (ℝ × ℝ)
  | .motion T s t => s.flatMap fun f => t.flatMap (arrival T f)
  | .interaction .. => []

private theorem sum_flatMap {α β : Type*} (w : β → ℝ) (f : α → List β) (s : List α) :
    ((s.flatMap f).map w).sum = (s.map fun a => ((f a).map w).sum).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem sum_range_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

variable {v T F G : ℝ} {p q : Config} {es : List Step}

theorem arrival_le (hv : 0 < v) (hT : 0 ≤ T) {f g : Track}
    (h : Relative v C T (gap f g)) :
    ((arrival T f g).map product).sum ≤ pairCross T f g := by
  unfold arrival pairCross
  split
  next ht =>
    have hn : 1 ≤ (meetingTimes T (gap f g)).ncard :=
      (Set.ncard_pos (h.meetings_finite hv hT)).mpr ⟨T, ht⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      product, abs_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
  next => simp only [List.map_nil, List.sum_nil]; positivity

theorem arrivals_le (hv : 0 < v) (h : Schedule v C F G p es q) :
    ((es.flatMap arrivals).map product).sum ≤ total es := by
  rw [sum_flatMap]
  unfold total
  apply List.sum_le_sum
  have kin : ∀ s ∈ es, s.Kinematic v C := by
    induction h with
    | nil => simp
    | cons _ _ he _ ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact he
      · exact ih s hs
  intro s hs
  cases s with
  | interaction => simp [arrivals, Step.products]
  | motion T l r =>
    obtain ⟨ht, speeds⟩ := kin _ hs
    simp only [arrivals, sum_flatMap, Step.products, crossingsDuring, pairs]
    exact List.sum_le_sum fun f hf => List.sum_le_sum fun g hg =>
      arrival_le hv ht (speeds f hf g hg)

/-- The projected pair is absent for other types of interactions.
Zero strengths may be omitted from the front lists. -/
def incident (w : ℝ × ℝ) : List (ℝ × ℝ) := if w.1 * w.2 = 0 then [] else [w]

theorem products_le {w : ℕ → ℝ × ℝ} (hv : 0 < v) (h : Schedule v C F G p es q)
    (hits : ((List.range j).flatMap fun i => incident (w i)).Subperm (es.flatMap arrivals)) :
    ∑ i ∈ Finset.range j, product (w i) ≤ total es := by
  obtain ⟨t, perm, sub⟩ := List.subperm_iff.mp hits
  have hsub := (sub.map product).sum_le_sum (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  rw [(perm.map product).sum_eq, sum_flatMap] at hsub
  have inc (x : ℝ × ℝ) : ((incident x).map product).sum = product x := by
    by_cases hx : x.1 * x.2 = 0 <;> simp [incident, product, hx]
  simp only [inc, sum_range_list] at hsub
  exact hsub.trans (arrivals_le hv h)

/-- Incoming and outgoing absolute masses of one packet. -/
abbrev Packet := ℝ × ℝ

def packetMass (d : Change) : Packet := (strength d.incoming, strength d.outgoing)

def replacement : Step → Option (Packet × Packet)
  | .motion .. => none
  | .interaction _ f g => some (packetMass f, packetMass g)

def loss (s : Packet) := decrease s.1 s.2

theorem schedule_losses (es : List Step) :
    lossesF es = ((es.filterMap replacement).map fun z => loss z.1).sum ∧
    lossesG es = ((es.filterMap replacement).map fun z => loss z.2).sum := by
  induction es with
  | nil => simp [lossesF, lossesG]
  | cons e es ih =>
    unfold lossesF lossesG at ih ⊢
    cases e <;> simp [List.filterMap_cons, Step.lossF, Step.lossG, replacement, ih.1, ih.2, loss,
      packetMass, Change.loss]

/-- A schedule for two families, ordered by decreasing speed. Match
the incoming signed pairs (up to permutation and possible other arrivals)
and the two local mass replacements in execution order. -/
inductive Projection (j : ℕ) (C F G : ℝ) (w : ℕ → ℝ × ℝ) (f g : ℕ → Packet) : Prop where
  | mk {v : ℝ} {p q : Config} {es : List Step}
      (positive : 0 < v) (speed : v ≤ C) (schedule : Schedule v C F G p es q)
      (time : duration es ≤ 1)
      (hits : ((List.range j).flatMap fun i => incident (w i)).Subperm (es.flatMap arrivals))
      (packets : es.filterMap replacement = (List.range j).map fun i => (f i, g i))

/-- Use the schedule estimate with eventwise loss majorants.
No estimate on a sum of products or losses is a schedule premise. -/
theorem Projection.bound {w : ℕ → ℝ × ℝ} {f g : ℕ → Packet} {lf lg : ℕ → ℝ}
    (h : Projection j C F G w f g) (hf : ∀ i, loss (f i) ≤ lf i)
    (hg : ∀ i, loss (g i) ≤ lg i) :
    ∑ i ∈ Finset.range j, product (w i) ≤ (1+C)*F*G +
      2*G*(∑ i ∈ Finset.range j, lf i) + 2*F*(∑ i ∈ Finset.range j, lg i) := by
  cases h with
  | @mk v p q es hv hC sched ht hits packets =>
    obtain ⟨hs, hk⟩ := schedule_losses es
    rw [packets, List.map_map, Function.comp_def, sum_range_list] at hs hk
    refine (products_le hv sched hits).trans (sched.crossings_le hv hC ht ?_ ?_)
    · rw [hs]
      exact Finset.sum_le_sum fun i _ => hf i
    · rw [hk]
      exact Finset.sum_le_sum fun i _ => hg i

end Schedules

namespace History

variable (d : History)

def fastContact (i : ℕ) : ℝ × ℝ :=
  (if d.fast i then (d.event i).x else 0, (d.event i).k)

def contactSlow (i : ℕ) : ℝ × ℝ :=
  ((d.event i).k, if d.fast i then 0 else (d.event i).x)

def opposite (i : ℕ) : ℝ × ℝ :=
  if d.fast i then ((d.event i).x, (d.event i).z) else ((d.event i).z, (d.event i).x)

def primary (i : ℕ) : Packet := (|(d.event i).x| + |(d.event i).y|, |(d.event i).u|)
def secondary (i : ℕ) : Packet := (|(d.event i).z|, |(d.event i).v|)
def fastPacket (i : ℕ) : Packet := if d.fast i then d.primary i else d.secondary i
def slowPacket (i : ℕ) : Packet := if d.fast i then d.secondary i else d.primary i
def contactPacket (i : ℕ) : Packet := (|(d.event i).k|, |(d.event i).l|)

theorem split (i : ℕ) :
    (d.event i).X₁ = product (d.fastContact i) + product (d.contactSlow i) := by
  cases h : d.fast i <;> simp [Event.X₁, product, fastContact, contactSlow, h, mul_comm]

theorem opposite_product (i : ℕ) : (d.event i).X₂ = product (d.opposite i) := by
  cases h : d.fast i <;> simp [Event.X₂, product, opposite, h, mul_comm]

theorem losses (i : ℕ) :
    loss (d.fastPacket i) ≤ (d.event i).L ∧ loss (d.slowPacket i) ≤ (d.event i).L := by
  have hp : loss (d.primary i) ≤ (d.event i).L := le_add_of_nonneg_right (le_max_right _ _)
  have hs : loss (d.secondary i) ≤ (d.event i).L := le_add_of_nonneg_left (le_max_right _ _)
  cases h : d.fast i <;> simp [fastPacket, slowPacket, h, hp, hs]

end History

/-- The three ordered pairs used in Lemma 2.4. The middle family is
stationary, so its position in the ordered pair changes. -/
structure Schedules (d : History) (j : ℕ) (a k C : ℝ) : Prop where
  fast : Projection j C a k d.fastContact d.fastPacket d.contactPacket
  slow : Projection j C k a d.contactSlow d.contactPacket d.slowPacket
  sounds : Projection j C a a d.opposite d.fastPacket d.slowPacket

theorem Schedules.crossings (h : Schedules d j a k C) :
    UnitInteractions.Crossings a k C (totals d.event j) := by
  have hf (i : ℕ) := (d.losses i).1
  have hs (i : ℕ) := (d.losses i).2
  have hk (i : ℕ) : loss (d.contactPacket i) ≤ (d.event i).D := le_rfl
  refine UnitInteractions.Crossings.of_families
    (xw := ∑ i ∈ Finset.range j, product (d.fastContact i))
    (xz := ∑ i ∈ Finset.range j, product (d.contactSlow i)) ?_ (h.fast.bound hf hk) ?_ ?_
  · simp only [totals, d.split, Finset.sum_add_distrib]
  · unfold totals
    linarith only [h.slow.bound hk hs]
  · simp only [totals, d.opposite_product]
    exact h.sounds.bound hf hs

namespace Physical

variable (p : Physical r d)
include p

/-- Lemma 2.4 on a fixed capped prefix, using only the solver inputs
through the last event in that prefix. -/
theorem estimates (num : Constants L δ C c) (hk : 0 ≤ k)
    (small : 32 * C ^ 2 * (a + k) ≤ 1)
    (hj : j ≤ r.last) (caps : ∀ i ≤ j, r.Fits a k i)
    (solve : ∀ i < j, Resolution Ω δ L (d.event i)) (motion : Schedules d j a k C) :
    Estimates a k C (totals d.event j) :=
  unit_interactions (p.unitPrefix hj caps fun i hi => (solve i hi).solver num.chart num.solver)
    hk num.one small motion.crossings

/-- The estimates are needed only on capped prefixes. Later interactions
are irrelevant, including later events at the same physical time. -/
theorem unit (num : Constants L δ C c) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (small : 32 * C ^ 2 * (a + k) ≤ 1)
    (solve : ∀ i < r.last, r.Fits a k i → Resolution Ω δ L (d.event i))
    (motion : ∀ j ≤ r.last, 0 < j → (∀ i ≤ j, r.Fits a k i) → Schedules d j a k C) :
    r.UnitBound c a k := by
  refine Run.UnitBound.of_sums (N := fun i => (d.event i).N)
    (M := fun i => (d.event i).M) p.changes ?_
  intro j hj hj' caps
  have est := p.estimates num hk small hj caps
    (fun i hi => solve i (hi.trans_le hj) (caps i hi.le)) (motion j hj hj' caps)
  have hC : 32 * C ^ 2 ≤ c := by linarith only [num.gain, sq_nonneg C]
  exact ⟨est.soundChange.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) ha),
    est.contactChange.trans (mul_le_mul_of_nonneg_right num.gain (pow_nonneg ha 3))⟩

end Physical

/-- Geometric data for a run at the enlarged caps. The solver input is
local to the incoming stage and does not presuppose an outgoing bound. -/
structure Geometry (r : Run) (d : History) (Ω : Set E) (δ L C b l : ℝ) : Prop where
  physical : Physical r d
  solve : ∀ i < r.last, r.Fits (3*b) (3*l + 2*b^2) i → Resolution Ω δ L (d.event i)
  motion : ∀ j ≤ r.last, 0 < j → (∀ i ≤ j, r.Fits (3*b) (3*l + 2*b^2) i) →
    Schedules d j (3*b) (3*l + 2*b^2) C

namespace Geometry

variable (h : Geometry r d Ω δ L C b l) (hs : OneStep.Scale b l c) (num : Constants L δ C c)
include h hs num

theorem single : r.Single c b l :=
  h.physical.single hs num fun i hi hin => h.solve i hi (Run.widen hs.pos.le hs.nonneg hin)

theorem unit : r.UnitBound c (3*b) (3*l + 2*b^2) := by
  have hb := hs.pos.le
  have hl := hs.nonneg
  exact h.physical.unit num (by positivity) (by positivity) (num.small hs) h.solve h.motion

/-- The finite induction, without spatial or limit assumptions. -/
theorem stages {ε : ℝ} (ha : a ≤ b) (hk : k ≤ l) (he : ε ≤ b^2 / 2)
    (sample : r.Sample a k ε) : ∀ j ≤ r.last, r.Bounds b l c a k ε j :=
  Run.bootstrap hs ha hk he sample (h.single hs num) (h.unit hs num)

end Geometry

/-! Sampling at stage zero. Use one common mesh and control measure for
the three signed wave measures. Each family can use
`Sampling.Mesh.Sample.of_traces` to supply its cell data. -/

structure Measures where
  w : SignedMeasure Circle
  z : SignedMeasure Circle
  contact : SignedMeasure Circle

def Measures.sound (μ : Measures) :=
  μ.w.totalVariation.real univ + μ.z.totalVariation.real univ

def Measures.contacts (μ : Measures) := μ.contact.totalVariation.real univ

/-- The two sound families each incur one whole-period sampling error.
This envelope also covers the single contact family. -/
def samplingError (W : WaveMass) (D ε : ℝ) := 2 * (D * ε * W.size)

variable {W : WaveMass} {D ε η : ℝ} {mesh : Sampling.Mesh Circle} {μ ν : Measures}

inductive Sampled (r : Run) (a k : ℝ) (W : WaveMass) (D ε : ℝ) : Prop where
  | mk {mesh : Sampling.Mesh Circle} {μ ν : Measures}
      (w : mesh.Sample μ.w ν.w W D ε)
      (z : mesh.Sample μ.z ν.z W D ε)
      (contact : mesh.Sample μ.contact ν.contact W D ε)
      (sound : r.A 0 = μ.sound) (contacts : r.K 0 = μ.contacts)
      (exactSound : ν.sound = a) (exactContacts : ν.contacts = k)

/-- The physical mass of a family at stage zero is the variation of
the atomic measure, including when a jump starts an entire fan. -/
theorem mass_packets {σ τ : SignedMeasure Circle}
    (sample : mesh.Sample σ τ W D ε) {fans : Circle → Multiset ℝ}
    (split : ∀ m ∈ mesh.nodes, Output 0 (σ {m}) (fans m)) :
    mass (∑ m ∈ mesh.nodes, fans m) = σ.totalVariation.real univ := by
  classical
  let addMass : Multiset ℝ →+ ℝ := ⟨⟨mass, by simp [mass]⟩, mass_add⟩
  have hz : σ.totalVariation.real (univ \ ↑mesh.nodes) = 0 := by
    rw [← compl_eq_univ_sdiff, measureReal_def, sample.supported, ENNReal.toReal_zero]
  have ht := measureReal_sdiff (μ := σ.totalVariation)
    (subset_univ (↑mesh.nodes : Set Circle)) mesh.nodes.measurableSet
  have dis : (mesh.nodes : Set Circle).PairwiseDisjoint (fun m => ({m} : Set Circle)) :=
    fun _ _ _ _ hne => disjoint_singleton.mpr hne
  have eq : (↑mesh.nodes : Set Circle) = ⋃ m ∈ mesh.nodes, ({m} : Set Circle) :=
    (biUnion_of_singleton (mesh.nodes : Set Circle)).symm
  change addMass _ = _
  rw [map_sum, sub_eq_zero.mp (ht.symm.trans hz), eq,
    measureReal_biUnion_finset dis (fun m _ => .singleton m)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [measureReal_def, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_apply_singleton, toReal_eNorm, Real.norm_eq_abs]
  exact (split m hm).total

/-- Decompose the initial rosters at the actual mesh nodes. -/
theorem Sampled.of_packets (phys : Physical r d)
    (hw : mesh.Sample μ.w ν.w W D ε) (hz : mesh.Sample μ.z ν.z W D ε)
    (hk : mesh.Sample μ.contact ν.contact W D ε)
    {w z : Circle → Multiset ℝ}
    (sw : ∀ m ∈ mesh.nodes, Output 0 (μ.w {m}) (w m))
    (sz : ∀ m ∈ mesh.nodes, Output 0 (μ.z {m}) (z m))
    (sound : d.sounds 0 = (∑ m ∈ mesh.nodes, w m) + ∑ m ∈ mesh.nodes, z m)
    (contacts : d.contacts 0 = ∑ m ∈ mesh.nodes, front (μ.contact {m})) :
    Sampled r ν.sound ν.contacts W D ε := by
  refine .mk hw hz hk ?_ ?_ rfl rfl
  · rw [phys.sound _ (Nat.zero_le _), sound, mass_add, mass_packets hw sw, mass_packets hz sz]
    rfl
  · rw [phys.contact _ (Nat.zero_le _), contacts]
    exact mass_packets hk (fans := fun m => front (μ.contact {m})) fun m _ =>
      ⟨mass_front _, fun _ => rfl⟩

theorem Sampled.sample (h : Sampled r a k W D ε) (he : samplingError W D ε ≤ η) :
    r.Sample a k η := by
  cases h with
  | @mk mesh μ ν hw hz hk sound contacts exactSound exactContacts =>
    unfold Run.Sample Run.Fits
    rw [sound, contacts, ← exactSound, ← exactContacts]
    unfold Measures.sound Measures.contacts
    unfold samplingError WaveMass.size at he
    have hn := (abs_nonneg _).trans hk.period.signed
    exact ⟨by linarith only [hw.period.variation, hz.period.variation, he],
      by linarith only [hk.period.variation, he, hn]⟩

theorem samplingError_tendsto (W : WaveMass) (D : ℝ) {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => samplingError W D (ε n)) atTop (𝓝 0) := by
  simpa [samplingError] using (((he.const_mul D).mul_const W.size).const_mul 2)

/-! The three finite-run fields of OneStep.Approximation. The error
envelope may also include other errors, such as nonphysical strengths. -/

structure Tracking (R : ℕ → Run) (err : ℕ → ℝ) (a k b l c : ℝ)
    (Ω : Set E) (δ L C : ℝ) : Prop where
  scale : OneStep.Scale b l c
  constants : Constants L δ C c
  vanish : Tendsto err atTop (𝓝 0)
  initial : ∀ᶠ n in atTop, ∃ W D ε, Sampled (R n) a k W D ε ∧ samplingError W D ε ≤ err n
  events : ∀ᶠ n in atTop, ∃ d, Geometry (R n) d Ω δ L C b l

variable {R : ℕ → Run} {err : ℕ → ℝ}

namespace Tracking

/-- With fixed sampling constants and control measure, mesh convergence
alone gives a vanishing envelope for the finite-run estimates. -/
theorem of_meshes {ε : ℕ → ℝ} (hs : OneStep.Scale b l c) (num : Constants L δ C c)
    (he : Tendsto ε atTop (𝓝 0))
    (initial : ∀ᶠ n in atTop, Sampled (R n) a k W D (ε n))
    (events : ∀ᶠ n in atTop, ∃ d, Geometry (R n) d Ω δ L C b l) :
    Tracking R (fun n => samplingError W D (ε n)) a k b l c Ω δ L C :=
  ⟨hs, num, samplingError_tendsto W D he,
    initial.mono fun n h => ⟨W, D, ε n, h, le_rfl⟩, events⟩

variable (h : Tracking R err a k b l c Ω δ L C)
include h

theorem sample : ∀ᶠ n in atTop, (R n).Sample a k (err n) := by
  filter_upwards [h.initial] with n hn
  obtain ⟨_, _, _, data, he⟩ := hn
  exact data.sample he

theorem single : ∀ᶠ n in atTop, (R n).Single c b l :=
  h.events.mono fun _ hn => hn.elim fun _ geo => geo.single h.scale h.constants

theorem unit : ∀ᶠ n in atTop, (R n).UnitBound c (3*b) (3*l + 2*b^2) :=
  h.events.mono fun _ hn => hn.elim fun _ geo => geo.unit h.scale h.constants

/-- In particular the narrow caps are available before proving any
of the spatial or limit inputs. -/
theorem stages (ha : a ≤ b) (hk : k ≤ l) :
    ∀ᶠ n in atTop, ∀ j ≤ (R n).last, (R n).Bounds b l c a k (err n) j := by
  have hb := h.scale.pos
  filter_upwards [h.sample, h.events,
    h.vanish.eventually_lt_const (by positivity : 0 < b^2 / 2)] with n init ev he
  obtain ⟨_, geo⟩ := ev
  exact geo.stages h.scale h.constants ha hk he.le init

theorem bounded (ha : a ≤ b) (hk : k ≤ l) : OneStep.Bounded R b l :=
  (h.stages ha hk).mono fun _ hn j hj => (hn j hj).narrow

end Tracking

end PrefixLink

namespace OneStep

/-- It remains to supply only the spatial comparison and the good-time
limit argument for the chosen runs. -/
theorem Approximation.of_geometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {δ L C s b l c : ℝ} {U : Flow} {A K : ℝ → ℝ}
    {R : ℕ → Run} {err : ℕ → ℝ}
    (h : PrefixLink.Tracking R err (A s) (K s) b l c Ω δ L C)
    (spatial : Bounded R b l → ∀ t ∈ Icc s (s+1), Spatial R err (U t) (A t) c t)
    (limits : Bounded R b l → (∀ t ∈ Icc s (s+1), A t ≤ coarse c * b) →
      ∀ᵐ t : ℝ, t ∈ Icc s (s+1) → GoodLimit R err (U t) (A t) (K t) b c t) :
    Approximation U A K s b l c R err :=
  ⟨h.vanish, h.sample, h.single, h.unit, spatial, limits⟩

end OneStep
end PeriodicEuler
end
end
