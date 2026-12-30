-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MixedFront
public import PeriodicEuler.PassageCap
public import PeriodicEuler.TurnCount

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace MixedLoad

open Crossings PrefixLink.CrossingGeometry Family
open Finiteness TransverseGeneration TurnCount
open scoped Classical
set_option autoImplicit false

/-! Lemma 2.5. Count the physical strength met by one nonphysical label.
The line can be extended backwards through its birth. Give it unit weight
in the crossing schedule, retaining its actual lifts on every flight.
The last, possibly incomplete, flight uses the marked physical roster. -/

variable {d : Diagram} {b : Book} {t : Marks} {stamp : ℕ → Stamp}
  {A K v C R V u B Δ θ ε : ℝ} {i j f : ℕ}

def together {α : Type*} (l : Family → List α) : List α :=
  l fast ++ l slow ++ l contact

private theorem mem_together {α : Type*} {l : Family → List α} {z : α} {p : Family}
    (h : z ∈ l p) : z ∈ together l := by
  cases p <;> simp [together, h]

private theorem together_same {l r : Family → List Front} (h : ∀ p, Same (l p) (r p)) :
    Same (together l) (together r) := by
  simp only [Same, together, List.map_append]
  exact ((h fast).append (h slow)).append (h contact)

private theorem together_mass (l : Family → List Front) :
    mass (together l) = mass (l fast) + mass (l slow) + mass (l contact) := by
  simp [together, mass, add_assoc]

/-- On completed flights the physical schedule is the diagram itself.
There need not be a launch in the diagram after its last edit. -/
def flight (d : Diagram) (b : Book) (t : Marks) (i : ℕ) : List Track :=
  if i = b.n then (t.row i).map Prod.snd else together (d.paths i)

private theorem marked (lab : t.Labels d b) (hi : i ≤ b.n) {g : ℕ} {z : Track}
    (hz : (g,z) ∈ t.row i) : z ∈ flight d b t i := by
  unfold flight
  split
  · exact List.mem_map.mpr ⟨_,hz,rfl⟩
  next ne =>
    apply mem_together (p := t.family g)
    rw [← lab.paths i (lt_of_le_of_ne hi ne)]
    exact List.mem_map.mpr ⟨(g,z), List.mem_filter.mpr
      ⟨hz,decide_eq_true ⟨rfl,Nat.zero_le _⟩⟩,rfl⟩

/-- Same line as in the mixed-event count. The auxiliary weight one
counts physical strengths without a factor of the nonphysical jump. -/
def line (d : Diagram) (V : ℝ) (f i : ℕ) : Track := ⟨(ray d V f i).x, 1⟩

def pos (d : Diagram) (V : ℝ) (f i : ℕ) : ℝ := (line d V f i).x 0

private theorem join (d : Diagram) (V : ℝ) (f i : ℕ) :
    (line d V f i).x (d.dt i) = pos d V f (i+1) := by
  simp [pos, line, ray, Diagram.dt]

theorem speeds (lab : t.Labels d b) (mix : Mixed d b t stamp R V u B) (hi : i ≤ b.n)
    (f : ℕ) :
    Speeds u B (span d b.n R i) [line d V f i] (flight d b t i) := by
  intro a ha z hz
  obtain rfl := List.mem_singleton.mp ha
  have mem : ∃ g, (g,z) ∈ t.row i := by
    have get {l : List (ℕ × Track)} (sub : l ⊆ t.row i) (h : z ∈ l.map Prod.snd) :
        ∃ g, (g,z) ∈ t.row i := by
      obtain ⟨⟨g,w⟩,hg,rfl⟩ := List.mem_map.mp h
      exact ⟨g,sub hg⟩
    unfold flight at hz
    split at hz
    · exact get (List.Subset.refl _) hz
    next ne =>
      have path (p : Family) (h : z ∈ d.paths i p) : ∃ g, (g,z) ∈ t.row i := by
        rw [← lab.paths i (lt_of_le_of_ne hi ne)] at h
        exact get (fun _ h' => (List.mem_filter.mp h').1) h
      simp only [together, List.mem_append] at hz
      exact hz.elim (fun h => h.elim (path fast) (path slow)) (path contact)
  obtain ⟨g,hg⟩ := mem
  exact ray_relative (d := d) (i := i) (f := f) (mix.speed i hi (g,z) hg)

/-- Crossings in one motion in the extended schedule, open at departure. -/
def cost (d : Diagram) (b : Book) (t : Marks) (R V : ℝ) (f i : ℕ) : ℝ :=
  crossingsDuring (span d b.n R i) [line d V f i] (flight d b t i)

private def potential (d : Diagram) (V : ℝ) (f i : ℕ) : ℝ :=
  H [unitAt (pos d V f i)] (together (d.stage i))

private theorem edit (x : ℝ) (a : Change) (y : ℝ) :
    H [unitAt x] (a.before y) ≤ H [unitAt x] (a.after y) + a.loss := by
  obtain ⟨hn,hb⟩ := H_bounds [unitAt x] [unitAt y]
  simp only [mass_unitAt,one_mul] at hb
  have h := spectator_loss (strength a.incoming) (strength a.outgoing) hn hb
  simp only [Change.before, Change.after, H_append_right, H_packet_right, Change.loss]
  linarith only [h]

private theorem replacement (ctrl : StripProduct.Control d b.n A K v C)
    (hi : i < b.n) (V : ℝ) (f : ℕ) :
    H [unitAt (pos d V f (i+1))] (together (d.finish i)) ≤
      potential d V f (i+1) + ((d.event i).L + (d.event i).D) := by
  let x := pos d V f (i+1)
  have one (p : Family) :
      H [unitAt x] (d.finish i p) ≤ H [unitAt x] (d.stage (i+1) p) + (d.change i p).loss := by
    have same : Same [unitAt x] [unitAt x] := List.Perm.rfl
    rw [H_same same (d.before i p), ← H_same same (ctrl.layout.after hi p)]
    exact edit _ _ _
  have sound := (PassageCap.accounts (ctrl.labels i hi)).1
  have contactLoss : (d.change i contact).loss = (d.event i).D :=
    congrArg PrefixLink.loss (ctrl.labels i hi).masses.2.1
  unfold potential
  simp only [together, H_append_right]
  linarith only [one fast, one slow, one contact, sound, contactLoss]

private theorem stage (ctrl : StripProduct.Control d b.n A K v C) (hi : i ≤ b.n) :
    mass (together (d.stage i)) ≤ A + K := by
  rw [together_mass]
  exact add_le_add (ctrl.caps i hi).1 (ctrl.caps i hi).2

private theorem step (ctrl : StripProduct.Control d b.n A K v C) (lab : t.Labels d b)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hB : 0 ≤ B)
    (hi : i < b.n) (f : ℕ) :
    cost d b t R V f i ≤ potential d V f (i+1) - potential d V f i +
      (A + K) * B * (d.time (i+1) - d.time i) + ((d.event i).L + (d.event i).D) := by
  have ht : 0 ≤ d.dt i := sub_nonneg.mpr (ctrl.layout.forward i hi)
  have move := speeds lab mix hi.le f
  rw [span, ite_eq_right hi.ne, flight, ite_eq_right hi.ne] at move
  have rate := motion_rate hu ht move
  have ends (s : ℝ) : [line d V f i].map (snapshot s) = [unitAt ((line d V f i).x s)] := rfl
  have start : (together (d.paths i)).map (snapshot 0) = together (d.start i) := by
    simp [together, Diagram.start]
  have stop : (together (d.paths i)).map (snapshot (d.dt i)) = together (d.finish i) := by
    simp [together, Diagram.finish]
  have launch := together_same fun p => (ctrl.layout.launch i hi p).same
  have same : Same [unitAt (pos d V f i)] [unitAt (pos d V f i)] := List.Perm.rfl
  rw [ends, ends, join, start, stop, mass_unitAt, one_mul, ← mass_same launch] at rate
  rw [cost, span, ite_eq_right hi.ne, flight, ite_eq_right hi.ne]
  have startEq : potential d V f i =
      H [unitAt ((line d V f i).x 0)] (together (d.start i)) := H_same same launch
  rw [startEq]
  change _ ≤ _ - _ + (A + K) * B * d.dt i + _
  linarith only [rate, replacement ctrl hi V f,
    mul_le_mul_of_nonneg_right (stage ctrl hi.le) (mul_nonneg hB ht)]


private theorem losses (ctrl : StripProduct.Control d b.n A K v C) :
    (UnitInteractions.totals d.event b.n).L + (UnitInteractions.totals d.event b.n).D ≤
      4 * (A + K) := by
  have hA := (add_nonneg (mass_nonneg _) (mass_nonneg _)).trans
    (ctrl.caps 0 (Nat.zero_le _)).1
  have hK := (mass_nonneg _).trans (ctrl.caps 0 (Nat.zero_le _)).2
  have small : 32 * C ^ 2 * A ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK) (by positivity)).trans ctrl.small
  have hC : 1 ≤ C ^ 2 := one_le_pow₀ ctrl.one
  have ha : A ≤ 1 := by linarith only [small, hA, mul_le_mul_of_nonneg_right hC hA]
  have sq : A ^ 2 ≤ A := by simpa [sq] using mul_le_mul_of_nonneg_left ha hA
  have hd : 32 * C ^ 2 * A ^ 3 ≤ A := by
    rw [show 32 * C ^ 2 * A ^ 3 = 32 * C ^ 2 * A * A ^ 2 by ring]
    exact (mul_le_of_le_one_left (sq_nonneg A) small).trans sq
  have est := ctrl.unit
  linarith only [est.soundLoss, est.contactLoss, hd, hK]

/-- Full flights up to the last physical event. The relative speed bound
B for the ray may differ from the physical solver and speed bound C. -/
theorem completed (ctrl : StripProduct.Control d b.n A K v C) (lab : t.Labels d b)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hB : 0 ≤ B) (f : ℕ) :
    ∑ i ∈ Finset.range b.n, cost d b t R V f i ≤ (5 + B) * (A + K) := by
  have sum := Finset.sum_le_sum (s := Finset.range b.n) fun _ hi =>
    step ctrl lab mix hu hB (Finset.mem_range.mp hi) f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub,
    ← Finset.mul_sum, Finset.sum_range_sub, ctrl.layout.zero, sub_zero,
    Finset.sum_add_distrib] at sum
  have start : 0 ≤ potential d V f 0 := (H_bounds _ _).1
  have last : potential d V f b.n ≤ A + K := by
    refine (H_bounds _ _).2.trans ?_
    rw [mass_unitAt, one_mul]
    exact stage ctrl le_rfl
  have nonneg : 0 ≤ A + K := (mass_nonneg _).trans (stage ctrl le_rfl)
  have loss := losses ctrl
  simp only [UnitInteractions.totals] at loss
  linarith only [sum, start, last, loss,
    mul_le_mul_of_nonneg_left ctrl.layout.horizon (mul_nonneg nonneg hB)]

/-- One final motion, up to the actual prefix time R. Its starting mass
is read from the last live roster, including any stationary contacts. -/
theorem terminal (lab : t.Labels d b) (mix : Mixed d b t stamp R V u B)
    (lay : d.Layout b.n) (hu : 0 < u) (hB : 0 ≤ B) (hR : d.time b.n ≤ R)
    (cap : UnitInteractions.mass (Roster.values (b.live b.n)) ≤ Δ) (f : ℕ) :
    cost d b t R V f b.n ≤ (1 + B) * Δ := by
  have ht : 0 ≤ span d b.n R b.n := by simp [span, hR]
  have endTime : span d b.n R b.n ≤ 1 := by
    have hn := lay.time_le (Nat.zero_le b.n) le_rfl
    rw [lay.zero] at hn
    rw [span, ite_eq_left rfl]
    exact (sub_le_self _ hn).trans mix.horizon
  have size (s : ℝ) : mass ((flight d b t b.n).map (snapshot s)) ≤ Δ := by
    rw [lab.live b.n le_rfl] at cap
    simpa [flight, Marks.bookRow, Roster.values, UnitInteractions.mass, mass,
      Function.comp_def, snapshot, Front.weight] using cap
  have rayMass (s : ℝ) : mass ([line d V f b.n].map (snapshot s)) = 1 :=
    mass_unitAt _
  have rate := motion_rate hu ht (speeds lab mix le_rfl f)
  have front := (H_bounds ([line d V f b.n].map (snapshot 0))
    ((flight d b t b.n).map (snapshot 0))).1
  have back := (H_bounds ([line d V f b.n].map (snapshot (span d b.n R b.n)))
    ((flight d b t b.n).map (snapshot (span d b.n R b.n)))).2
  rw [rayMass, one_mul] at rate back
  have hΔ := (UnitInteractions.mass_nonneg _).trans cap
  have travel := mul_le_mul (size 0) (mul_le_of_le_one_right hB endTime)
    (mul_nonneg hB ht) hΔ
  unfold cost
  linarith only [rate,front,back.trans (size _),travel]

/-- The two independent mass caps A, K can each be taken equal to Δ. -/
def coeff (B : ℝ) : ℝ := 11 + 3 * B

theorem crossed (ctrl : StripProduct.Control d b.n A K v C) (lab : t.Labels d b)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hB : 0 ≤ B) (hR : d.time b.n ≤ R)
    (scale : A + K ≤ 2 * Δ) (cap : UnitInteractions.mass (Roster.values (b.live b.n)) ≤ Δ)
    (f : ℕ) :
    ∑ i ∈ Finset.range (b.n + 1), cost d b t R V f i ≤ coeff B * Δ := by
  rw [Finset.sum_range_succ]
  unfold coeff
  linarith only [completed ctrl lab mix hu hB f,
    terminal lab mix ctrl.layout hu hB hR cap f,
    mul_le_mul_of_nonneg_left scale (by positivity : 0 ≤ 5 + B)]

/-! Keep a separate entry for every passage, even for a second or
subsequent lap of the same pair during one flight. -/

abbrev Hit := (ℝ × ℝ) × ℝ

def weight (z : Hit) : ℝ := |z.2|

private def meetings (d : Diagram) (b : Book) (R V : ℝ) (f i : ℕ) (z : Track) :=
  meetingTimes (span d b.n R i) (gap (line d V f i) z)

private def record (d : Diagram) (b : Book) (R V : ℝ) (f i : ℕ) (z : Track) : List Hit :=
  if h : (meetings d b R V f i z).Finite then
    h.toFinset.toList.map fun s => (mixedPoint d V f ⟨i,s⟩, z.σ)
  else []

private def entries (d : Diagram) (b : Book) (t : Marks) (R V : ℝ) (f : ℕ) : List Hit :=
  (List.range (b.n+1)).flatMap fun i => (flight d b t i).flatMap (record d b R V f i)

private theorem record_sum {z : Track} (fin : (meetings d b R V f i z).Finite) :
    ((record d b R V f i z).map weight).sum =
      pairCross (span d b.n R i) (line d V f i) z := by
  rw [record, dite_eq_left fin, pairCross, ← meetings, Set.ncard_eq_toFinset_card _ fin]
  simp [weight, line, Function.comp_def, List.map_const', List.sum_replicate,
    nsmul_eq_mul, mul_comm]

private theorem sum_flat {α : Type*} (l : List α) (w : α → List Hit) :
    ((l.flatMap w).map weight).sum = (l.map fun a => ((w a).map weight).sum).sum := by
  induction l with
  | nil => simp
  | cons z l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem sum_range (w : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ i ∈ Finset.range n, w i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem span_nonneg (lay : d.Layout b.n) (hR : d.time b.n ≤ R) (hi : i ≤ b.n) :
    0 ≤ span d b.n R i := by
  rcases hi.eq_or_lt with rfl | hi
  · simp [span, hR]
  · rw [span, ite_eq_right hi.ne]
    exact sub_nonneg.mpr (lay.forward i hi)

private theorem finite (lay : d.Layout b.n) (lab : t.Labels d b)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hR : d.time b.n ≤ R)
    (hi : i ≤ b.n) (f : ℕ) {z : Track} (hz : z ∈ flight d b t i) :
    (meetings d b R V f i z).Finite :=
  (speeds lab mix hi f _ (List.mem_singleton_self _) z hz).meetings_finite hu
    (span_nonneg lay hR hi)

private theorem entries_sum (lay : d.Layout b.n) (lab : t.Labels d b)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hR : d.time b.n ≤ R) (f : ℕ) :
    ((entries d b t R V f).map weight).sum =
      ∑ i ∈ Finset.range (b.n+1), cost d b t R V f i := by
  rw [entries, sum_flat, sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_flat]
  simp only [cost, crossingsDuring, pairs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  apply congrArg List.sum
  exact List.map_congr_left fun _ hz =>
    record_sum (finite lay lab mix hu hR (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) f hz)

private theorem entry (lay : d.Layout b.n) (lab : t.Labels d b)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hR : d.time b.n ≤ R)
    (hi : i ≤ b.n) {z : Track} (hz : z ∈ flight d b t i) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 (span d b.n R i))
    (meet : Int.fract (z.x s) = (mixedPoint d V f ⟨i,s⟩).2) :
    (mixedPoint d V f ⟨i,s⟩, z.σ) ∈ entries d b t R V f := by
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),
    List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩
  have fin := finite lay lab mix hu hR hi f hz
  rw [record, dite_eq_left fin]
  exact List.mem_map.mpr ⟨s, Finset.mem_toList.mpr
    (fin.mem_toFinset.mpr ⟨hs, Int.fract_eq_fract.mp meet⟩), rfl⟩

/-- A visit recorded at offset zero is charged to the preceding positive
flight. Trace the signed front through any edits already done at that
time, which are all at other points on the circle. -/
private theorem previous {n : ℕ} {p : Family} {x σ : ℝ}
    (lay : d.Layout n) (posi : 0 < i) (hi : i ≤ n)
    (away : ∀ j < i, (d.time i,x) ≠ d.point j) (hz : Diagram.present (d.stage i p) x σ) :
    ∃ k < i, d.time (k+1) = d.time i ∧ 0 < d.dt k ∧
      Diagram.present (d.finish k p) x σ := by
  induction i with
  | zero => omega
  | succ i ih =>
    have lt : i < n := hi
    have before := lay.previous lt (p := p)
      (fun eq => away i (Nat.lt_succ_self i) (Prod.ext rfl eq)) hz
    rcases (sub_nonneg.mpr (lay.forward i lt)).eq_or_lt with e | hp
    · have same : d.time (i+1) = d.time i := sub_eq_zero.mp e.symm
      have pi : 0 < i := by
        by_contra! h
        have z := Nat.eq_zero_of_le_zero h
        subst i
        exact (lay.later lt).ne (same.trans lay.zero).symm
      obtain ⟨k,hk,ht,rest⟩ := ih pi lt.le
        (fun j hj => by rw [← same]; exact away j (Nat.lt_succ_of_lt hj))
        (lay.no_motion lt e.symm before)
      exact ⟨k,Nat.lt_succ_of_lt hk,ht.trans same.symm,rest⟩
    · exact ⟨i,Nat.lt_succ_self i,rfl,hp,before⟩

private theorem same_point {p q : Stamp}
    (h : d.time p.row + p.offset = d.time q.row + q.offset) :
    mixedPoint d V f p = mixedPoint d V f q := by
  simp only [mixedPoint, ray, h]

private theorem departure (lay : d.Layout b.n) (lab : t.Labels d b)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hR : d.time b.n ≤ R)
    (posi : 0 < i) (hi : i ≤ b.n) {g : ℕ} {z : Track} (hz : (g,z) ∈ t.row i)
    (meet : Int.fract (z.x 0) = (mixedPoint d V f ⟨i,0⟩).2)
    (away : ∀ j < i, mixedPoint d V f ⟨i,0⟩ ≠ d.point j) :
    (mixedPoint d V f ⟨i,0⟩, z.σ) ∈ entries d b t R V f := by
  let D := t.cut d b (fun _ => 0)
  let X := mixedPoint d V f ⟨i,0⟩
  have stageMem : Diagram.present (D.stage i (t.family g)) X.2 z.σ := by
    refine List.mem_map.mpr ⟨Marks.frame 0 (g,z), List.mem_map.mpr ⟨(g,z),
      List.mem_filter.mpr ⟨hz,decide_eq_true ⟨rfl,Nat.zero_le _⟩⟩,rfl⟩,?_⟩
    exact congrArg (fun x => Front.mk x z.σ) meet
  have clear (j : ℕ) (hj : j < i) : (D.time i,X.2) ≠ D.point j := by
    have eq : (D.time i,X.2) = X := Prod.ext (add_zero _).symm rfl
    rw [eq]
    exact away j hj
  obtain ⟨k,hk,ht,hp,mem⟩ := previous (lab.layout lay _) posi hi clear stageMem
  obtain ⟨w,hw,hx,hσ⟩ := Diagram.present_track mem
  have kn := hk.trans_le hi
  have mem' : w ∈ flight d b t k := by
    rw [flight,ite_eq_right kn.ne]
    exact mem_together (lab.path_mem kn hw)
  have eq : mixedPoint d V f ⟨k,d.dt k⟩ = X := by
    apply same_point
    change d.time k + (d.time (k+1) - d.time k) = d.time i + 0
    rw [add_sub_cancel,add_zero]
    exact ht
  change (X,z.σ) ∈ _
  rw [← eq, ← hσ]
  refine entry lay lab mix hu hR kn.le mem' ?_ ?_
  · rw [span, ite_eq_right kn.ne]
    exact ⟨hp,le_rfl⟩
  · rw [eq]
    exact hx

/-- It is enough to exclude physical edits at the same point among
the edits *preceding* a zero-offset observation. -/
def Clear (d : Diagram) (V : ℝ) (f : ℕ) (p : Stamp) : Prop :=
  p.offset = 0 → ∀ j < p.row, mixedPoint d V f p ≠ d.point j

private theorem mixed_entry (r : Rows d b t)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hR : d.time b.n ≤ R)
    (hi : i < b.m) (birth : (b.mixed i).1 = f)
    (clear : Clear d V f (stamp i)) :
    (mixedPoint d V f (stamp i), (track t (b.mixed i).2 (stamp i).row).σ) ∈
      entries d b t R V f := by
  have row := mix.row i hi
  obtain ⟨z,hz,meet⟩ := mix.hit i hi
  rw [birth] at meet
  rw [r.eq row hz]
  have fits := mix.fits i hi
  rcases fits.1.eq_or_lt with e | hp
  · have eq : stamp i = ⟨(stamp i).row, 0⟩ := by rw [e]
    have away := clear e.symm
    rw [eq] at meet away ⊢
    exact departure r.layout r.labels mix hu hR
      (Nat.zero_lt_of_lt (mix.born i hi)) row hz meet away
  · exact entry r.layout r.labels mix hu hR row (marked r.labels row hz) ⟨hp,fits.2⟩ meet

variable {G : Gas} {base : State} {m : GasSolver G base} {q : PhysicalEvents.Box m}
  {a : SimpleFront.Box q} {c : MixedFront.Box a} {w : MixedFront.Track c}

/-- One mixed-event index for each step of this nonphysical track.
The index need not list any of the events belonging to other tracks.
The family and signed strength come from the physical partner. -/
structure Visits (d : Diagram) (b : Book) (t : Marks) (stamp : ℕ → Stamp)
    (V : ℝ) (f : ℕ) (w : MixedFront.Track c) where
  index : ℕ → ℕ
  valid : ∀ j < w.last, index j < b.m
  birth : ∀ j < w.last, (b.mixed (index j)).1 = f
  wave : ∀ j < w.last, w.wave j =
    (t.family (b.mixed (index j)).2, (track t (b.mixed (index j)).2 (stamp (index j)).row).σ)
  once : ∀ j < w.last, ∀ k < w.last, index j = index k → j = k
  clear : ∀ j < w.last, Clear d V f (stamp (index j))

/-- Charge the successive physical waves to different entries in the
full schedule, preserving multiplicity even for equal signed strengths. -/
theorem Visits.le_crossed (vis : Visits d b t stamp V f w) (r : Rows d b t)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hR : d.time b.n ≤ R) :
    w.load ≤ ∑ i ∈ Finset.range (b.n+1), cost d b t R V f i := by
  let tag : ℕ → Hit := fun j => (mixedPoint d V f (stamp (vis.index j)), (w.wave j).2)
  have nd : ((List.range w.last).map tag).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro j hj k hk eq
    have hj' := List.mem_range.mp hj
    have hk' := List.mem_range.mp hk
    apply vis.once j hj' k hk'
    apply mix.distinct _ (vis.valid j hj') _ (vis.valid k hk')
    rw [vis.birth j hj', vis.birth k hk']
    exact congrArg Prod.fst eq
  have sub : ((List.range w.last).map tag).Subperm (entries d b t R V f) := by
    apply nd.subperm
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    have hj' := List.mem_range.mp hj
    unfold tag
    rw [vis.wave j hj']
    exact mixed_entry r mix hu hR (vis.valid j hj') (vis.birth j hj') (vis.clear j hj')
  obtain ⟨l,perm,sl⟩ := List.subperm_iff.mp sub
  have le := (sl.map weight).sum_le_sum (by
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  rw [(perm.map weight).sum_eq, List.map_map, sum_range,
    entries_sum r.layout r.labels mix hu hR f] at le
  exact le

/-- Lemma 2.4(iii) on the actual nonphysical path. Both sound families
and the contacts contribute, with all their integer translates. -/
theorem Visits.load (vis : Visits d b t stamp V f w) (r : Rows d b t)
    (ctrl : StripProduct.Control d b.n A K v C) (mix : Mixed d b t stamp R V u B)
    (hu : 0 < u) (hB : 0 ≤ B) (hR : d.time b.n ≤ R) (scale : A + K ≤ 2 * Δ)
    (cap : UnitInteractions.mass (Roster.values (b.live b.n)) ≤ Δ) :
    w.load ≤ coeff B * Δ :=
  (vis.le_crossed r mix hu hR).trans (crossed ctrl r.labels mix hu hB hR scale cap f)

/-- The book path starts at a physical replacement. On the accurate
branch its first jump is zero. Otherwise its left state is the endpoint
specified by the simplified solver. -/
structure Birth (d : Diagram) (b : Book) (t : Marks) (stamp : ℕ → Stamp)
    (V θ : ℝ) (c : MixedFront.Box a) (i : ℕ) where
  trace : MixedFront.Track c
  visits : Visits d b t stamp V i trace
  path : b.error i = trace.path
  U : State
  P : State
  W : State
  hU : U ∈ Metric.closedBall base a.radius
  hP : P ∈ Metric.closedBall base a.radius
  hW : W ∈ Metric.closedBall base a.radius
  incoming : SimpleFront.Incoming m U P W (d.primaryFast i)
    (d.event i).x (d.event i).y (d.event i).z (d.event i).k
  left : trace.left 0 = if θ ≤ (b.event i).product then W else
    a.endpoint U (SimpleFront.slowStrength (d.primaryFast i)
      (d.event i).x (d.event i).y (d.event i).z) (d.event i).k
      (SimpleFront.fastStrength (d.primaryFast i) (d.event i).x (d.event i).y (d.event i).z)
  right : trace.right 0 = W

variable {D : ℝ} {tags : ℕ → LocalGeneration.Tags}

/-- Reordering the physical labels by generation does not change the
product used to decide whether a nonphysical jump is born. -/
theorem product {tag : LocalGeneration.Tags} (pair : b.event i = tag.pair b.gen (d.event i)) :
    (b.event i).product =
      |(d.event i).x * ((d.event i).y + (d.event i).z + (d.event i).k)| := by
  rw [pair, LocalGeneration.Tags.pair]
  split <;> simp [Pair.product, LocalGeneration.partner, abs_mul, mul_comm]

/-- Growth for the individual error path. The constant D in the
finiteness lemma absorbs the birth and transport constants. -/
theorem Birth.error (h : Birth d b t stamp V θ c i) (r : Rows d b t)
    (ctrl : StripProduct.Control d b.n A K v C) (mix : Mixed d b t stamp R V u B)
    (hu : 0 < u) (hB : 0 ≤ B) (hR : d.time b.n ≤ R) (scale : A + K ≤ 2 * Δ)
    (cap : UnitInteractions.mass (Roster.values (b.live b.n)) ≤ Δ)
    {tag : LocalGeneration.Tags} (pair : b.event i = tag.pair b.gen (d.event i))
    (birth : a.K ≤ D) (cross : c.K * coeff B ≤ D) :
    (b.error i).Growth (if θ ≤ (b.event i).product then 0 else D * (b.event i).product)
      (D * Δ) := by
  have left := h.left
  rw [product pair] at left
  rw [h.path, product pair]
  exact h.trace.error h.hU h.hP h.hW h.incoming left h.right
    ((UnitInteractions.mass_nonneg _).trans cap)
    (h.visits.load r ctrl mix hu hB hR scale cap) birth cross

/-- The errors field of Book.Paths, derived from the same marked execution
as the counting argument. No pathwise sum is supplied as input. -/
theorem errors (ctrl : StripProduct.Control d b.n A K v C)
    (assign : Tagged d b tags ε θ) (edits : Edits b D Δ) (lab : t.Labels d b)
    (init : ((b.live 0).map Prod.fst).Nodup)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hB : 0 ≤ B)
    (hR : d.time b.n ≤ R) (scale : A + K ≤ 2 * Δ)
    (localBirth : ∀ i < b.n, Nonempty (Birth d b t stamp V θ c i))
    (birth : a.K ≤ D) (cross : c.K * coeff B ≤ D) :
    ∀ i < b.n, (b.error i).Growth
      (if θ ≤ (b.event i).product then 0 else D * (b.event i).product) (D * Δ) := by
  intro i hi
  obtain ⟨h⟩ := localBirth i hi
  exact h.error (assign.rows edits ctrl.layout lab init) ctrl mix hu hB hR scale
    (edits.total b.n le_rfl) (assign.pair i hi) birth cross

/-- Supply only the separate rarefaction estimate to complete both path
fields of the finiteness argument. -/
theorem paths (ctrl : StripProduct.Control d b.n A K v C)
    (assign : Tagged d b tags ε θ) (edits : Edits b D Δ) (lab : t.Labels d b)
    (init : ((b.live 0).map Prod.fst).Nodup)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hB : 0 ≤ B)
    (hR : d.time b.n ≤ R) (scale : A + K ≤ 2 * Δ)
    (localBirth : ∀ i < b.n, Nonempty (Birth d b t stamp V θ c i))
    (birth : a.K ≤ D) (cross : c.K * coeff B ≤ D)
    (fans : ∀ f ∈ b.rare, (b.fan f).Growth ε (D * Δ)) :
    b.Paths D Δ θ ε :=
  ⟨errors ctrl assign edits lab init mix hu hB hR scale localBirth birth cross, fans⟩

/-- Entry point with the one-step execution and its initial sample. The
sound and contact caps and all physical losses come from this execution.
Only the last marked row uses the live mass field of the book. -/
theorem of_execution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {run : OneStep.Run} {δ L α κ γ α₀ κ₀ η : ℝ}
    (exec : d.Execution run Ω δ L C α κ) (length : run.last = b.n)
    (scale : OneStep.Scale α κ γ) (num : PrefixLink.Constants L δ C γ)
    (ha : α₀ ≤ α) (hk : κ₀ ≤ κ) (he : η ≤ α^2 / 2) (sample : run.Sample α₀ κ₀ η)
    (assign : Tagged d b tags ε θ) (edits : Edits b D Δ) (lab : t.Labels d b)
    (init : ((b.live 0).map Prod.fst).Nodup)
    (mix : Mixed d b t stamp R V u B) (hu : 0 < u) (hB : 0 ≤ B)
    (hR : d.time b.n ≤ R) (size : 2 * α + (2 * κ + α^2) ≤ 2 * Δ)
    (birth : a.K ≤ D) (cross : c.K * coeff B ≤ D)
    (hi : i < b.n) (h : Birth d b t stamp V θ c i) :
    h.trace.load ≤ coeff B * Δ ∧
      (b.error i).Growth (if θ ≤ (b.event i).product then 0 else D * (b.event i).product)
        (D * Δ) := by
  obtain ⟨v, ctrl⟩ := StripProduct.Control.of_execution exec scale num ha hk he sample
  rw [length] at ctrl
  have rows := assign.rows edits ctrl.layout lab init
  have cap := edits.total b.n le_rfl
  exact ⟨h.visits.load rows ctrl mix hu hB hR size cap,
    h.error rows ctrl mix hu hB hR size cap (assign.pair i hi) birth cross⟩

end MixedLoad
end PeriodicEuler
end
end
