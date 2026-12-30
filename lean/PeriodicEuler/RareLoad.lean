-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MeetingRule
public import PeriodicEuler.StripProduct

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace RareLoad

open PrefixLink PrefixLink.CrossingGeometry Family Crossings
open UnitInteractions (Event front)
open StripProduct (Control)
open Finiteness (Book)
open scoped Classical
set_option autoImplicit false

/-! Lemma 2.5, rarefaction fronts. Follow the positive incoming wave,
irrespective of which generation survives the edit. Times in the diagram
are indexed by physical events. A flight may bend at mixed crossings. -/

variable {d : Diagram} {p q : Family} {n i j : ℕ} {A K v C B Δ ε : ℝ}
  {e : Event} {x y u : ℝ}

/-- The smallness and incoming mass estimates used at a single site. -/
structure Bounds (e : Event) (A K C : ℝ) : Prop where
  solve : e.Solver C
  size : LocalGeneration.size e ≤ A + K
  sound : |e.x| + |e.y| + |e.z| ≤ A
  nonneg : 0 ≤ C
  one : A ≤ 1
  small : C * (A + K) ≤ 1 / 2

theorem caps (a : Control d n A K v C) :
    0 ≤ A ∧ 0 ≤ K ∧ A ≤ 1 ∧ C * (A + K) ≤ 1 / 2 := by
  have ha := (add_nonneg (mass_nonneg _) (mass_nonneg _)).trans (a.caps 0 (Nat.zero_le _)).1
  have hk := (mass_nonneg _).trans (a.caps 0 (Nat.zero_le _)).2
  have cmp : C ≤ C ^ 2 := by nlinarith only [a.one]
  have s := mul_le_mul_of_nonneg_right cmp (add_nonneg ha hk)
  have t := mul_le_mul_of_nonneg_right a.one (add_nonneg ha hk)
  exact ⟨ha, hk, by linarith only [a.small, s, t, hk],
    by linarith only [a.small, s, t, ha, hk]⟩

theorem bounds (a : Control d n A K v C) (hi : i < n) :
    Bounds (d.event i) A K C := by
  have phys := Diagram.physical a.layout a.labels (d.reads_toRun n (fun _ => 0) 0)
  obtain ⟨h, k⟩ := phys.incoming (i := i) hi
  have size := a.caps i hi.le
  exact ⟨a.solver i hi, add_le_add (h.trans size.1) (k.trans size.2),
    h.trans size.1, zero_le_one.trans a.one, (caps a).2.2.1, (caps a).2.2.2⟩

namespace Bounds

variable (h : Bounds e A K C)
include h

private theorem weighted (b : ℝ) (hb : |b| ≤ A) :
    A ^ 2 * |b| ≤ |b| := by
  have ha := (abs_nonneg _).trans hb
  simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h.one 2) (abs_nonneg b)

/-- The transverse solver estimate, keeping the quadratic saving on
the other sound family. -/
theorem primary (hy : e.y = 0) :
    |e.u - e.x| ≤ C * (|e.k| + A ^ 2 * |e.z|) * |e.x| := by
  have hs := (Event.bounds h.nonneg h.sound h.solve).1
  simp only [Event.N, Event.X₁, Event.X₂, Event.X₃, hy, abs_mul,
    abs_zero, add_zero, mul_zero] at hs
  linarith only [hs, abs_nonneg (e.v - e.z)]

theorem secondary (hz : e.z ≠ 0) :
    |e.v - e.z| ≤ C * (|e.k| + A ^ 2 * |e.x|) * |e.z| := by
  have hs := (Event.bounds h.nonneg h.sound h.solve).1
  obtain ⟨hy, hk⟩ : e.y = 0 ∧ e.k = 0 := by
    cases h.solve with
    | different hy hk => exact ⟨hy, hk⟩
    | contact _ eq | same eq => exact (hz eq).elim
  simp only [Event.N, Event.X₁, Event.X₂, Event.X₃, hy, hk, abs_mul,
    abs_zero, add_zero, zero_add, mul_zero, zero_mul] at hs ⊢
  linarith only [hs, abs_nonneg (e.u - e.x)]

/-- The signed error of a same-family interaction costs at most half
of *either* incoming magnitude, even in a near cancellation. -/
theorem merge (hy : e.y ≠ 0) :
    e.u ≤ e.x + e.y + |e.x| / 2 ∧ e.u ≤ e.x + e.y + |e.y| / 2 := by
  have hs := (Event.bounds h.nonneg h.sound h.solve).1
  obtain ⟨hz, hk⟩ : e.z = 0 ∧ e.k = 0 := by
    cases h.solve with
    | same hz hk => exact ⟨hz, hk⟩
    | contact eq | different eq => exact (hy eq).elim
  simp only [Event.N, Event.X₁, Event.X₂, Event.X₃, hz, hk, abs_mul,
    abs_zero, zero_add, mul_zero, zero_mul] at hs
  have factor (b : ℝ) (hb : |b| ≤ A + K) : C * A * |b| ≤ 1 / 2 := by
    have le : C * A ≤ C := mul_le_of_le_one_right h.nonneg h.one
    exact (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hb h.nonneg).trans h.small)
  have size := h.size
  unfold LocalGeneration.size at size
  have fx := factor e.x (by linarith only [size, abs_nonneg e.y, abs_nonneg e.z, abs_nonneg e.k])
  have fy := factor e.y (by linarith only [size, abs_nonneg e.x, abs_nonneg e.z, abs_nonneg e.k])
  have le := (le_abs_self _).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hs)
  constructor
  · linarith only [le, mul_le_mul_of_nonneg_right fy (abs_nonneg e.x)]
  · linarith only [le, mul_le_mul_of_nonneg_right fx (abs_nonneg e.y)]

/-- Both input orders. Zero positive part means the rarefaction ends. -/
theorem shrink (opposite : 0 < e.x ∧ e.y < 0 ∨ 0 < e.y ∧ e.x < 0) :
    max e.u 0 < max e.x e.y := by
  rcases opposite with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have le := (h.merge hy.ne).2
    rw [abs_of_neg hy] at le
    exact lt_of_lt_of_le (max_lt (by linarith only [le, hy]) hx) (le_max_left _ _)
  · have le := (h.merge hy.ne').1
    rw [abs_of_neg hx] at le
    exact lt_of_lt_of_le (max_lt (by linarith only [le, hx]) hy) (le_max_right _ _)

/-- A positive continuation cannot originate from shocks alone. -/
theorem parent_primary (hu : 0 < e.u) : 0 < e.x ∨ 0 < e.y := by
  by_contra! neg
  obtain ⟨hx, hy⟩ := neg
  by_cases zero : e.y = 0
  · have sz := h.size
    unfold LocalGeneration.size at sz
    have w := h.weighted e.z (by linarith only [h.sound, abs_nonneg e.x, abs_nonneg e.y])
    have coeff := (mul_le_mul_of_nonneg_left (by
      linarith only [w, sz, abs_nonneg e.x, abs_nonneg e.y] :
      |e.k| + A ^ 2 * |e.z| ≤ A + K) h.nonneg).trans h.small
    have le := (le_abs_self _).trans ((h.primary zero).trans
      (mul_le_mul_of_nonneg_right coeff (abs_nonneg _)))
    rw [abs_of_nonpos hx] at le
    linarith only [le, hx, hu]
  · have le := (h.merge zero).1
    rw [abs_of_nonpos hx] at le
    linarith only [le, hx, hy, hu]

theorem parent_secondary (hz : e.z ≠ 0) (hv : 0 < e.v) : 0 < e.z := by
  by_contra! neg
  have sz := h.size
  unfold LocalGeneration.size at sz
  have w := h.weighted e.x (by linarith only [h.sound, abs_nonneg e.z, abs_nonneg e.y])
  have coeff := (mul_le_mul_of_nonneg_left (by
    linarith only [w, sz, abs_nonneg e.z, abs_nonneg e.y] :
    |e.k| + A ^ 2 * |e.x| ≤ A + K) h.nonneg).trans h.small
  have le := (le_abs_self _).trans ((h.secondary hz).trans
    (mul_le_mul_of_nonneg_right coeff (abs_nonneg _)))
  rw [abs_of_nonpos neg] at le
  linarith only [le, neg, hv]

end Bounds

def other : Family → Family
  | fast => slow
  | slow => fast
  | contact => contact

theorem alternatives (hp : p ≠ contact) (d : Diagram) (i : ℕ) :
    (p = d.primary i ∧ other p = d.secondary i) ∨
    (p = d.secondary i ∧ other p = d.primary i) := by
  cases p <;> cases hb : d.primaryFast i <;>
    simp [Diagram.primary, Diagram.secondary, other, hb] at hp ⊢

def across (d : Diagram) (p : Family) (i : ℕ) : ℝ :=
  if p = d.primary i then (d.event i).z else (d.event i).x

def cost (d : Diagram) (p : Family) (i : ℕ) (A C : ℝ) :=
  C * (|(d.event i).k| + A ^ 2 * |across d p i|)

/-- Signed superposition, including every simplified solver, costs zero. -/
def factor (d : Diagram) (p : Family) (i : ℕ) (A C : ℝ) :=
  if (d.event i).u = (d.event i).x + (d.event i).y ∧ (d.event i).v = (d.event i).z
  then 0 else cost d p i A C

theorem simplified (hu : (d.event i).u = (d.event i).x + (d.event i).y)
    (hv : (d.event i).v = (d.event i).z) :
    factor d p i A C = 0 := ite_eq_left ⟨hu, hv⟩

theorem factor_bounds (d : Diagram) (p : Family) (i : ℕ) (A : ℝ) (hc : 0 ≤ C) :
    0 ≤ factor d p i A C ∧ factor d p i A C ≤ cost d p i A C := by
  have nn : 0 ≤ cost d p i A C := by unfold cost; positivity
  unfold factor
  split
  · exact ⟨le_rfl, nn⟩
  · exact ⟨nn, le_rfl⟩

private theorem mem_front : x ∈ front y ↔ y ≠ 0 ∧ x = y := by
  by_cases hy : y = 0 <;> simp [front, hy]

private theorem sum_front (x : ℝ) : (front x).sum = x := by
  by_cases hx : x = 0 <;> simp [front, hx]

private theorem different (d : Diagram) (i : ℕ) : d.secondary i ≠ d.primary i := by
  cases hb : d.primaryFast i <;> simp [Diagram.primary, Diagram.secondary, hb]

private theorem propagate (hx : 0 < x) (hc : 0 ≤ C)
    (change : |u - x| ≤ C * x) : max u 0 ≤ (1 + C) * x := by
  exact max_le (by linarith only [(le_abs_self _).trans change]) (by positivity)

/-- Read the continuation solely from the signed local outgoing packet.
The rarefaction is the positive part, also when the survivor is a shock. -/
def remaining (d : Diagram) (i : ℕ) (p : Family) :=
  max (d.output i p).sum 0

theorem edit (h : Bounds (d.event i) A K C) (lab : d.Labels i)
    (hp : p ≠ contact) (sep : (d.event i).x ≤ 0 ∨ (d.event i).y ≤ 0)
    (hin : x ∈ d.input i p) (hx : 0 < x) :
    remaining d i p ≤ (1 + factor d p i A C) * x := by
  have nn := (factor_bounds d p i A h.nonneg).1
  unfold remaining
  rcases alternatives hp d i with ⟨eq, _⟩ | ⟨eq, _⟩ <;> subst p
  · rw [lab.xy, Multiset.mem_add, mem_front, mem_front] at hin
    have mass : |(d.event i).x| + |(d.event i).y| ≠ 0 := by
      rcases hin with ⟨hn, _⟩ | ⟨hn, _⟩ <;> positivity
    rw [lab.u.continuing mass, sum_front]
    by_cases hy : (d.event i).y = 0
    · obtain ⟨_, rfl⟩ := hin.resolve_right fun y => y.1 hy
      apply propagate hx nn
      unfold factor
      split
      · next super => simp [super.1, hy]
      · simpa only [cost, across, ↓reduceIte, abs_of_pos hx] using h.primary hy
    · have le : max (d.event i).u 0 ≤ x := by
        rcases hin with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have neg := lt_of_le_of_ne (sep.resolve_left hx.not_ge) hy
          simpa only [max_eq_left (neg.le.trans hx.le)] using (h.shrink (.inl ⟨hx, neg⟩)).le
        · have nonpos := sep.resolve_right hx.not_ge
          by_cases hz : (d.event i).x = 0
          · have hh := (h.merge hy).1
            rw [hz, abs_zero] at hh
            exact max_le (by linarith only [hh]) hx.le
          · have neg := lt_of_le_of_ne nonpos hz
            simpa only [max_eq_right (neg.le.trans hx.le)] using (h.shrink (.inr ⟨hx, neg⟩)).le
      exact le.trans (le_mul_of_one_le_left hx.le (le_add_of_nonneg_right nn))
  · rw [lab.z, mem_front] at hin
    obtain ⟨hn, rfl⟩ := hin
    rw [lab.v.continuing (abs_ne_zero.mpr hn), sum_front]
    apply propagate hx nn
    unfold factor
    split
    · next super => simp [super.2]
    · simpa only [cost, across, ite_eq_right (different d i), abs_of_pos hx] using h.secondary hn

/-- The two cutting conventions and exclusion of a collision of
neighbouring rarefactions. No condition on generation numbers. -/
structure Rules (d : Diagram) (n : ℕ) (ε : ℝ) : Prop where
  initial : ∀ p, p ≠ contact → ∀ f ∈ d.stage 0 p, 0 < f.σ →
    ∃ z, f.σ ∈ InitialFans.split ε z
  fresh : ∀ i < n, ∀ p, p ≠ contact → d.input i p = 0 →
    ∀ x ∈ d.output i p, 0 < x → ∃ z, x ∈ InitialFans.split ε z
  apart : ∀ i < n, (d.event i).x ≤ 0 ∨ (d.event i).y ≤ 0

structure Line where
  first : ℕ
  row : ℕ → Front
  leg : ℕ → Track

/-- The stage at birth is either initial or immediately after a site
with no incoming wave of the family. -/
def Birth (d : Diagram) (p : Family) (s : ℕ) (a : Front) : Prop :=
  0 < a.σ ∧ a ∈ d.stage s p ∧ ∀ i, s = i+1 →
    Int.fract a.x = Int.fract (d.site i) ∧ d.input i p = 0

/-- The signed edit at the actual arrival site, or an unchanged spectator. -/
structure Hop (d : Diagram) (p : Family) (i : ℕ) (a b : Front) (f : Track) : Prop where
  pos : 0 < a.σ
  flies : f ∈ d.paths i p
  launch : Int.fract (f.x 0) = Int.fract a.x
  land : Int.fract (f.x (d.dt i)) = Int.fract b.x
  sign : f.σ = a.σ
  next : b.σ = if Int.fract b.x = Int.fract (d.site i) then remaining d i p else a.σ

/-- Stop at any prefix or at extinction. In the latter case the last
point is still recorded, with rarefaction strength zero. -/
structure Trace (d : Diagram) (p : Family) (j : ℕ) (l : Line) : Prop where
  sound : p ≠ contact
  order : l.first ≤ j
  birth : Birth d p l.first (l.row l.first)
  step : ∀ i, l.first ≤ i → i < j → Hop d p i (l.row i) (l.row (i+1)) (l.leg i)

variable {l : Line} {a b : Front} {f : Track}

theorem Hop.input (h : Hop d p i a b f) (hit : Int.fract b.x = Int.fract (d.site i)) :
    a.σ ∈ d.input i p := by
  apply Multiset.mem_coe.mpr
  exact List.mem_map.mpr ⟨snapshot (d.dt i) f, List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨f, h.flies, rfl⟩, decide_eq_true (h.land.trans hit)⟩, h.sign⟩

theorem output_mem (ha : a ∈ d.stage (i+1) p)
    (hit : Int.fract a.x = Int.fract (d.site i)) : a.σ ∈ d.output i p :=
  Multiset.mem_coe.mpr (List.mem_map.mpr
    ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hit⟩, rfl⟩)

theorem Trace.start (tr : Trace d p j l) (r : Rules d n ε) (hj : j ≤ n) (he : 0 < ε) :
    (l.row l.first).σ ≤ ε := by
  obtain ⟨pos, mem, born⟩ := tr.birth
  have cut : ∃ z, (l.row l.first).σ ∈ InitialFans.split ε z := by
    cases eq : l.first with
    | zero => exact r.initial p tr.sound _ (eq ▸ mem : l.row 0 ∈ d.stage 0 p) (eq ▸ pos)
    | succ i =>
      obtain ⟨hit, new⟩ := born i eq
      have hi := tr.order.trans hj
      rw [eq] at hi hit mem pos
      exact r.fresh i hi p tr.sound new _ (output_mem mem hit) pos
  obtain ⟨z, hz⟩ := cut
  rcases InitialFans.mem_split he hz with ⟨hn, eq⟩ | ⟨_, _, _, le⟩
  · exact (eq.trans_lt hn).le.trans he.le
  · exact le

namespace Line

def meets (l : Line) (d : Diagram) (i : ℕ) : Prop :=
  l.first ≤ i ∧ Int.fract (l.row (i+1)).x = Int.fract (d.site i)

def charge (l : Line) (d : Diagram) (p : Family) (A C : ℝ) (i : ℕ) :=
  if l.meets d i then factor d p i A C else 0

def path (l : Line) (d : Diagram) (p : Family) (j : ℕ) (A C : ℝ) : Finiteness.Path where
  last := j - l.first
  size k := (l.row (l.first + k)).σ
  factor k := l.charge d p A C (l.first + k)

/-- Replace just the followed family by a unit test curve. It enters
at the birth site. Keep its endpoint even at a killing interaction, so
its own mass never decreases on the prefix through j. -/
def probe (l : Line) (d : Diagram) (p : Family) : Diagram :=
  { d with
    stage := fun i q => if q = p then
      (if l.first ≤ i then [⟨(l.row i).x, 1⟩] else []) else d.stage i q
    paths := fun i q => if q = p then
      (if l.first ≤ i then [⟨(l.leg i).x, 1⟩] else []) else d.paths i q }

theorem probe_mass (l : Line) (d : Diagram) (p : Family) (i : ℕ) :
    mass ((l.probe d p).stage i p) = if l.first ≤ i then 1 else 0 := by
  by_cases hi : l.first ≤ i <;> simp [probe, hi, mass, Front.weight]

theorem probe_input (l : Line) (hp : q ≠ p) (d : Diagram) (i : ℕ) :
    (l.probe d p).input i q = d.input i q := by
  simp only [Diagram.input, Diagram.change, Diagram.finish, Diagram.dt, probe,
    ite_eq_right hp]

theorem probe_change (l : Line) (hp : q ≠ p) (d : Diagram) (i : ℕ) :
    (l.probe d p).change i q = d.change i q := by
  simp only [Diagram.change, Diagram.finish, Diagram.dt, probe, ite_eq_right hp]

end Line

namespace Trace

theorem local_step (tr : Trace d p j l) (a : Control d n A K v C)
    (r : Rules d n ε) (hj : j ≤ n) (lo : l.first ≤ i) (hi : i < j) :
    (l.row (i+1)).σ ≤ (1 + l.charge d p A C i) * (l.row i).σ := by
  have hop := tr.step i lo hi
  rw [hop.next, Line.charge, Line.meets, and_iff_right lo]
  split
  · next hit =>
    have hn := hi.trans_le hj
    exact edit (bounds a hn) (a.labels i hn) tr.sound (r.apart i hn) (hop.input hit) hop.pos
  · simp

theorem layout (tr : Trace d p j l) (lay : d.Layout n) (hj : j ≤ n) :
    (l.probe d p).Layout j := by
  refine ⟨lay.zero, fun i hi => lay.forward i (hi.trans_le hj), fun h => lay.later (h.trans_le hj),
    (lay.time_le hj le_rfl).trans lay.horizon,
    fun i hi k hk => lay.distinct i (hi.trans_le hj) k (hk.trans_le hj), ?_, ?_⟩
  · intro i hi q
    by_cases eq : q = p
    · subst q
      refine ⟨0, ?_⟩
      by_cases lo : l.first ≤ i
      · simp [Diagram.start, Line.probe, lo, snapshot, Front.rep, (tr.step i lo hi).launch]
      · simp [Diagram.start, Line.probe, lo]
    · simpa only [Diagram.start, Line.probe, ite_eq_right eq] using
        lay.launch i (hi.trans_le hj) q
  · intro i hi q
    by_cases eq : q = p
    · subst q
      refine ⟨0, ?_⟩
      by_cases lo : l.first ≤ i
      · have land := (tr.step i lo hi).land
        have lo' : l.first ≤ i+1 := Nat.le.step lo
        unfold Diagram.dt at land
        by_cases hit : Int.fract (l.row (i+1)).x = Int.fract (d.site i) <;>
          simp [Diagram.finish, Diagram.dt, Line.probe, lo, lo', away, atSite,
            snapshot, Front.rep, land, hit]
      · by_cases born : l.first = i+1
        · have hit := (tr.birth.2.2 i born).1
          rw [born] at hit
          simp [Diagram.finish, Line.probe, away, atSite, born, hit]
        · have lt : ¬l.first ≤ i+1 := by omega
          simp [Diagram.finish, Line.probe, lo, lt, away]
    · simpa only [Diagram.finish, Diagram.dt, Line.probe, ite_eq_right eq] using
        lay.unchanged i (hi.trans_le hj) q

theorem probe_path {r : Family} (tr : Trace d p j l) (hi : i < j)
    (hf : f ∈ (l.probe d p).paths i r) :
    ∃ g ∈ d.paths i r, g.x = f.x := by
  by_cases eq : r = p
  · subst r
    by_cases lo : l.first ≤ i
    · simp only [Line.probe, ↓reduceIte, lo, List.mem_singleton] at hf
      exact ⟨_, (tr.step i lo hi).flies, by rw [hf]⟩
    · simp [Line.probe, lo] at hf
  · exact ⟨f, by simpa only [Line.probe, ite_eq_right eq] using hf, rfl⟩

theorem motion (tr : Trace d p j l) (hi : i < j) (move : d.Motion v C i) :
    (l.probe d p).Motion v C i := by
  have keep (r s : Family) (sp : Speeds v C (d.dt i) (d.paths i r) (d.paths i s)) :
      Speeds v C (d.dt i) ((l.probe d p).paths i r) ((l.probe d p).paths i s) := by
    intro f hf g hg
    obtain ⟨f', hf', ef⟩ := tr.probe_path hi hf
    obtain ⟨g', hg', eg⟩ := tr.probe_path hi hg
    have eq : gap f' g' = gap f g := by funext r; simp only [gap, ef, eg]
    rw [← eq]
    exact sp f' hf' g' hg'
  exact ⟨keep _ _ move.right, keep _ _ move.left, keep _ _ move.both⟩

theorem probe_hit (tr : Trace d p j l) (hi : i < j) (hit : l.meets d i) :
    1 ∈ (l.probe d p).input i p := by
  have eq := (tr.step i hit.1 hi).land.trans hit.2
  unfold Diagram.dt at eq
  simp [Diagram.input, Diagram.change, localSigns, Diagram.finish, Line.probe, hit.1,
    atSite, Diagram.dt, snapshot, eq]

theorem loss_zero (tr : Trace d p j l) (lay : d.Layout n) (hj : j ≤ n) :
    StripProduct.losses (l.probe d p) p j = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [(tr.layout lay hj).loss_eq (Finset.mem_range.mp hi), Line.probe_mass,
    Line.probe_mass, decrease, max_eq_right]
  apply sub_nonpos.mpr
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

end Trace

/-! Apply the crossing lemma in the speed order of the two families.
The projection constructs the schedule and locates each actual arrival,
including those at later sites of a simultaneous group. -/

private theorem ordered {F G : ℝ} {w : ℕ → ℝ × ℝ}
    (lay : d.Layout j) (hv : 0 < v) (hc : v ≤ C)
    (cap : ∀ i ≤ j, (d.state p q i).Bounded F G)
    (speed : ∀ i < j, Speeds v C (d.dt i) (d.paths i p) (d.paths i q))
    (hits : ∀ i < j, (w i).1 * (w i).2 ≠ 0 →
      (w i).1 ∈ d.input i p ∧ (w i).2 ∈ d.input i q) :
    ∑ i ∈ Finset.range j, product (w i) ≤ (1+C)*F*G +
      2*G*StripProduct.losses d p j + 2*F*StripProduct.losses d q j := by
  have h := Diagram.projection lay le_rfl hv hc cap speed hits
    (f := fun i => packetMass (d.change i p)) (g := fun i => packetMass (d.change i q))
    (fun _ _ => ⟨rfl, rfl⟩)
  exact h.bound (lf := fun i => (d.change i p).loss) (lg := fun i => (d.change i q).loss)
    (fun _ => le_rfl) (fun _ => le_rfl)

private theorem speed_order (motion : ∀ i < j, d.Motion v C i) (hne : q ≠ p) :
    (∀ i < j, Speeds v C (d.dt i) (d.paths i p) (d.paths i q)) ∨
    (∀ i < j, Speeds v C (d.dt i) (d.paths i q) (d.paths i p)) := by
  cases p <;> cases q <;> first
    | exact (hne rfl).elim
    | exact .inl fun i hi => (motion i hi).right
    | exact .inl fun i hi => (motion i hi).left
    | exact .inl fun i hi => (motion i hi).both
    | exact .inr fun i hi => (motion i hi).right
    | exact .inr fun i hi => (motion i hi).left
    | exact .inr fun i hi => (motion i hi).both

/-- Only incident strengths are debited. The variable w retains signs
and may vanish at any number of the sites. -/
def crossed (l : Line) (d : Diagram) (j : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ Finset.range j, if l.meets d i then |w i| else 0

namespace Trace

theorem crossings (tr : Trace d p j l) (a : Control d n A K v C) (hj : j ≤ n)
    (hne : q ≠ p) {G : ℝ} (cap : ∀ i ≤ j, mass (d.stage i q) ≤ G)
    (w : ℕ → ℝ) (inc : ∀ i < j, l.meets d i → w i ≠ 0 → w i ∈ d.input i q) :
    crossed l d j w ≤ (1+C)*G + 2*StripProduct.losses d q j := by
  let u := l.probe d p
  let z := fun i => if l.meets d i then w i else 0
  have lay := tr.layout a.layout hj
  have one (i : ℕ) (_ : i ≤ j) : mass (u.stage i p) ≤ 1 := by
    rw [Line.probe_mass]
    split <;> simp
  have bound (i : ℕ) (hi : i ≤ j) : mass (u.stage i q) ≤ G := by
    simpa only [u, Line.probe, ite_eq_right hne] using cap i hi
  have hit (i : ℕ) (hi : i < j) (hz : z i ≠ 0) :
      1 ∈ u.input i p ∧ z i ∈ u.input i q := by
    unfold z at hz ⊢
    split at hz
    · next hm =>
      rw [ite_eq_left hm, Line.probe_input _ hne]
      exact ⟨tr.probe_hit hi hm, inc i hi hm hz⟩
    · exact (hz rfl).elim
  have zero := tr.loss_zero a.layout hj
  have le : StripProduct.losses u q j = StripProduct.losses d q j := by
    simp only [u, StripProduct.losses, Line.probe_change _ hne]
  have move (i : ℕ) (hi : i < j) := tr.motion hi (a.motion i (hi.trans_le hj))
  rcases speed_order move hne with speed | speed
  · have h := ordered (w := fun i => (1, z i)) lay a.positive a.speed
      (fun i hi => ⟨one i hi, bound i hi⟩) speed
      (fun i hi hn => hit i hi (by simpa using hn))
    rw [zero, le] at h
    simpa [product, crossed, z, apply_ite abs] using h
  · have h := ordered (w := fun i => (z i, 1)) lay a.positive a.speed
      (fun i hi => ⟨bound i hi, one i hi⟩) speed
      (fun i hi hn => (hit i hi (by simpa using hn)).symm)
    rw [zero, le] at h
    simpa [product, crossed, z, apply_ite abs] using h

private theorem loss_sound (a : Control d n A K v C) (hj : j ≤ n)
    (hp : p ≠ contact) :
    StripProduct.losses d p j ≤ (UnitInteractions.totals d.event n).L := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (f := fun i => (d.event i).L) fun i _ _ =>
      add_nonneg (le_max_right _ _) (le_max_right _ _))
  apply Finset.sum_le_sum
  intro i hi
  have m := (a.labels i ((Finset.mem_range.mp hi).trans_le hj)).masses
  cases p with
  | fast => exact (congrArg loss m.1).le.trans (d.history.losses i).1
  | slow => exact (congrArg loss m.2.2).le.trans (d.history.losses i).2
  | contact => exact (hp rfl).elim

private theorem loss_contact (a : Control d n A K v C) (hj : j ≤ n) :
    StripProduct.losses d contact j ≤ (UnitInteractions.totals d.event n).D := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (f := fun i => (d.event i).D) fun i _ _ => le_max_right _ _)
  exact Finset.sum_le_sum fun i hi =>
    (congrArg loss (a.labels i ((Finset.mem_range.mp hi).trans_le hj)).masses.2.1).le

/-- The second wave in a transverse crossing is the actual input of
the opposite family, even when the followed wave is the secondary one. -/
theorem opposite (tr : Trace d p j l) (a : Control d n A K v C) (hj : j ≤ n) :
    crossed l d j (across d p) ≤ 8*C*A := by
  have hp := tr.sound
  have ne : other p ≠ p := by cases p <;> simp [other] at hp ⊢
  have snd : other p ≠ contact := by cases p <;> simp [other] at hp ⊢
  have cap (i : ℕ) (hi : i ≤ j) : mass (d.stage i (other p)) ≤ A := by
    have b := (a.caps i (hi.trans hj)).1
    cases eq : other p with
    | fast => exact (le_add_of_nonneg_right (mass_nonneg _)).trans b
    | slow => exact (le_add_of_nonneg_left (mass_nonneg _)).trans b
    | contact => exact (snd eq).elim
  refine (tr.crossings a hj ne cap _ ?_).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (loss_sound a hj snd)
      (by norm_num))).trans a.unit.soundCurve)
  intro i hi _ hn
  have lab := a.labels i (hi.trans_le hj)
  rcases alternatives hp d i with ⟨h, eq⟩ | ⟨h, eq⟩
  · rw [eq]
    simp only [across, ite_eq_left h] at hn ⊢
    exact lab.z_mem hn
  · rw [eq]
    have hne := h.symm ▸ different d i
    simp only [across, ite_eq_right hne] at hn ⊢
    exact lab.x_mem hn

/-- Retain the sharper contact loss term before absorbing constants. -/
theorem contacts (tr : Trace d p j l) (a : Control d n A K v C) (hj : j ≤ n) :
    crossed l d j (fun i => (d.event i).k) ≤ (1+C)*K + 2*(32*C^2*A^3) := by
  have h := tr.crossings a hj tr.sound.symm (fun i hi => (a.caps i (hi.trans hj)).2)
    (fun i => (d.event i).k) (fun i hi _ => (a.labels i (hi.trans_le hj)).k_mem)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((loss_contact a hj).trans a.unit.contactLoss) (by norm_num)))

theorem sum_charge (tr : Trace d p j l) (a : Control d n A K v C) (hj : j ≤ n) :
    ∑ i ∈ Finset.range j, l.charge d p A C i ≤
      C * ((1+C)*K + 2*(32*C^2*A^3) + A^2*(8*C*A)) := by
  have hc := zero_le_one.trans a.one
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (tr.contacts a hj) (mul_le_mul_of_nonneg_left
      (tr.opposite a hj) (sq_nonneg A))) hc)
  rw [crossed, crossed, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hit : l.meets d i
  · simpa only [Line.charge, ite_eq_left hit, cost] using (factor_bounds d p i A hc).2
  · simp [Line.charge, hit]

theorem total (tr : Trace d p j l) (a : Control d n A K v C) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (l.path d p j A C).last, (l.path d p j A C).factor k ≤
      C * ((1+C)*K + 2*(32*C^2*A^3) + A^2*(8*C*A)) := by
  have sum := tr.sum_charge a hj
  have start : ∑ i ∈ Finset.range l.first, l.charge d p A C i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right fun hm => (Finset.mem_range.mp hi).not_ge hm.1
  have eq := Finset.sum_range_add (l.charge d p A C) l.first (j - l.first)
  rw [Nat.add_sub_of_le tr.order, start, zero_add] at eq
  exact eq.ge.trans sum

end Trace

/-- Use separate sound and contact caps. Each may be as large as Δ.
The smallness in Control absorbs the cubic correction to the curve cost. -/
theorem coefficient (a : Control d n A K v C) (ha : A ≤ Δ) (hk : K ≤ Δ)
    (hb : 4*C^2 ≤ B) :
    C * ((1+C)*K + 2*(32*C^2*A^3) + A^2*(8*C*A)) ≤ B*Δ := by
  obtain ⟨na, nk, _, _⟩ := caps a
  have hc := zero_le_one.trans a.one
  have square : C ≤ C^2 := by nlinarith only [a.one]
  have small : 32*C^2*A ≤ 1 := by
    linarith only [a.small, mul_nonneg (sq_nonneg C) nk]
  have tiny : 32*A ≤ 1 := by
    linarith only [small, mul_le_mul_of_nonneg_right (a.one.trans square) na]
  have err : 2*(32*C^2*A^3) + A^2*(8*C*A) ≤ 2*C*A := by
    linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg A),
      mul_le_mul_of_nonneg_right tiny na,
      mul_le_mul_of_nonneg_right tiny (show 0 ≤ C*A^2 by positivity),
      mul_le_mul_of_nonneg_right tiny (show 0 ≤ C*A by positivity),
      mul_le_mul_of_nonneg_right a.one na, mul_nonneg hc na]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (na.trans ha))
  have base : (1+C)*K ≤ 2*C*Δ := by
    linarith only [mul_le_mul_of_nonneg_right a.one nk, mul_le_mul_of_nonneg_left hk hc]
  linarith only [mul_le_mul_of_nonneg_left base hc, mul_le_mul_of_nonneg_left err hc,
    mul_le_mul_of_nonneg_left ha (sq_nonneg C)]

theorem Trace.growth (tr : Trace d p j l) (a : Control d n A K v C)
    (r : Rules d n ε) (hj : j ≤ n) (he : 0 < ε)
    (ha : A ≤ Δ) (hk : K ≤ Δ) (hb : 4*C^2 ≤ B) :
    (l.path d p j A C).Growth ε (B * Δ) := by
  refine ⟨tr.start r hj he, ?_, ?_, (tr.total a hj).trans (coefficient a ha hk hb)⟩
  · intro k _
    simp only [Line.path, Line.charge]
    split
    · exact (factor_bounds _ _ _ _ (zero_le_one.trans a.one)).1
    · exact le_rfl
  · intro k hi
    change k < j - l.first at hi
    have endpt : l.first + k < j := by omega
    exact tr.local_step a r hj (Nat.le_add_right _ k) endpt

/-- Read any collection of traced lifetimes into the fan field of the
book. No matching of generation labels along a rarefaction is needed. -/
theorem fans {b : Book} (a : Control d b.n A K v C)
    (r : Rules d b.n ε) (he : 0 < ε) (ha : A ≤ Δ) (hk : K ≤ Δ) (hb : 4*C^2 ≤ B)
    (read : ∀ f ∈ b.rare, ∃ p j l, j ≤ b.n ∧ Trace d p j l ∧ b.fan f = l.path d p j A C) :
    ∀ f ∈ b.rare, (b.fan f).Growth ε (B * Δ) := by
  intro f hf
  obtain ⟨p, j, l, hj, tr, eq⟩ := read f hf
  rw [eq]
  exact tr.growth a r hj he ha hk hb

/-! Recover trajectories from the diagram itself. Backwards through a
merge we take the positive parent, even if its generation was retired. -/

theorem parent (h : Bounds (d.event i) A K C) (lab : d.Labels i) (hp : p ≠ contact)
    (hin : d.input i p ≠ 0) (hout : x ∈ d.output i p) (hx : 0 < x) :
    x = remaining d i p ∧ ∃ y ∈ d.input i p, 0 < y := by
  unfold remaining
  rcases alternatives hp d i with ⟨eq, _⟩ | ⟨eq, _⟩ <;> subst p
  · have nz : |(d.event i).x| + |(d.event i).y| ≠ 0 := by
      intro hz
      have z := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp hz
      exact hin (by rw [lab.xy]; simp [front, abs_eq_zero.mp z.1, abs_eq_zero.mp z.2])
    rw [lab.u.continuing nz, mem_front] at hout
    rw [lab.u.continuing nz, sum_front]
    obtain ⟨_, rfl⟩ := hout
    refine ⟨(max_eq_left hx.le).symm, ?_⟩
    rcases h.parent_primary hx with pos | pos
    · exact ⟨_, lab.x_mem pos.ne', pos⟩
    · rw [lab.xy]
      exact ⟨_, Multiset.mem_add.mpr (.inr (mem_front.mpr ⟨pos.ne', rfl⟩)), pos⟩
  · have hn : (d.event i).z ≠ 0 := fun hz => hin (by rw [lab.z]; simp [front, hz])
    rw [lab.v.continuing (abs_ne_zero.mpr hn), mem_front] at hout
    rw [lab.v.continuing (abs_ne_zero.mpr hn), sum_front]
    obtain ⟨_, rfl⟩ := hout
    exact ⟨(max_eq_left hx.le).symm, _, lab.z_mem hn, h.parent_secondary hn hx⟩

/-- At a positive outgoing entry, either a birth occurred here or an
actual track with positive incoming sign supplies the previous row. -/
theorem previous (c : Control d n A K v C) (hi : i < n) (hp : p ≠ contact)
    (mem : b ∈ d.stage (i+1) p) (pos : 0 < b.σ) :
    Birth d p (i+1) b ∨ ∃ a ∈ d.stage i p, ∃ f, Hop d p i a b f := by
  have pull (x : ℝ) (hx : 0 < x)
      (here : Diagram.present (d.finish i p) (Int.fract b.x) x)
      (next : b.σ = if Int.fract b.x = Int.fract (d.site i) then remaining d i p else x) :
      ∃ a ∈ d.stage i p, ∃ f, Hop d p i a b f := by
    obtain ⟨f, hf, land, sign⟩ := Diagram.present_track here
    have atStart : (snapshot 0 f).rep ∈ (d.start i p).map Front.rep :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp
      ((List.Perm.mem_iff (c.layout.launch i hi p).same).mpr atStart)
    have strength : a.σ = x := (congrArg Front.σ eq).trans sign
    exact ⟨a, ha, f, strength.symm ▸ hx, hf, (congrArg Front.x eq).symm, land,
      sign.trans strength.symm, by rw [strength]; exact next⟩
  by_cases hit : Int.fract b.x = Int.fract (d.site i)
  · by_cases new : d.input i p = 0
    · exact .inl ⟨pos, mem, by rintro k eq; cases eq; exact ⟨hit, new⟩⟩
    obtain ⟨eq, x, hx, positive⟩ :=
      parent (bounds c hi) (c.labels i hi) hp new (output_mem mem hit) pos
    right
    apply pull x positive
    · rw [hit]
      exact Diagram.present_input hx
    · rw [ite_eq_left hit, eq]
  · right
    have present : Diagram.present (d.stage (i+1) p) (Int.fract b.x) b.σ :=
      List.mem_map.mpr ⟨b, mem, rfl⟩
    exact pull _ pos (c.layout.previous hi hit present) (ite_eq_right hit).symm

theorem Birth.trace (h : Birth d p j b) (hp : p ≠ contact) :
    ∃ l, Trace d p j l ∧ l.row j = b := by
  refine ⟨⟨j, fun _ => b, fun _ => ⟨fun _ => b.x, b.σ⟩⟩, ⟨hp, le_rfl, h, ?_⟩, rfl⟩
  exact fun _ lo hi => (hi.not_ge lo).elim

theorem Trace.extend (tr : Trace d p j l) (hop : Hop d p j (l.row j) b f) :
    ∃ m, Trace d p (j+1) m ∧ m.row (j+1) = b := by
  let m : Line := ⟨l.first, fun k => if k ≤ j then l.row k else b,
    fun k => if k < j then l.leg k else f⟩
  refine ⟨m, ⟨tr.sound, tr.order.trans (Nat.le_succ _), ?_, ?_⟩, by simp [m]⟩
  · simpa only [m, ite_eq_left tr.order] using tr.birth
  · intro i lo hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
    · simpa [m] using hop
    · have le : i+1 ≤ j := lt
      simpa only [m, ite_eq_left lt.le, ite_eq_left le, ite_eq_left lt] using tr.step i lo lt

theorem trace_of_stage (c : Control d n A K v C) (hj : j ≤ n) (hp : p ≠ contact)
    (mem : b ∈ d.stage j p) (pos : 0 < b.σ) :
    ∃ l, Trace d p j l ∧ l.row j = b := by
  induction j generalizing b with
  | zero =>
    have birth : Birth d p 0 b := ⟨pos, mem, fun _ h => by omega⟩
    exact birth.trace hp
  | succ j ih =>
    rcases previous c hj hp mem pos with born | ⟨a, ha, f, step⟩
    · exact born.trace hp
    obtain ⟨l, tr, eq⟩ := ih (Nat.le_of_succ_le hj) ha step.pos
    rw [← eq] at step
    exact tr.extend step

theorem stage_growth (c : Control d n A K v C) (r : Rules d n ε) (he : 0 < ε)
    (ha : A ≤ Δ) (hk : K ≤ Δ) (hb : 4*C^2 ≤ B)
    (hj : j ≤ n) (hp : p ≠ contact) (mem : b ∈ d.stage j p) (pos : 0 < b.σ) :
    ∃ l, Trace d p j l ∧ l.row j = b ∧ (l.path d p j A C).Growth ε (B*Δ) := by
  obtain ⟨l, tr, eq⟩ := trace_of_stage c hj hp mem pos
  exact ⟨l, tr, eq, tr.growth c r hj he ha hk hb⟩

/-- The bound is for every positive member of either actual stage list. -/
theorem stage_le_of_small (c : Control d n A K v C) (r : Rules d n ε) (he : 0 < ε)
    (ha : A ≤ Δ) (hk : K ≤ Δ) (hb : 4*C^2 ≤ B) (small : B*Δ ≤ 1/2)
    (hj : j ≤ n) (hp : p ≠ contact) (mem : b ∈ d.stage j p) (pos : 0 < b.σ) :
    b.σ ≤ 2*ε := by
  obtain ⟨l, tr, eq, grow⟩ := stage_growth c r he ha hk hb hj hp mem pos
  let path := l.path d p j A C
  have le : path.size path.last ≤ path.peak :=
    Finset.le_sup' path.size (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have endpt : path.size path.last = b.σ := by
    simp only [path, Line.path, Nat.add_sub_of_le tr.order, eq]
  exact endpt.ge.trans (le.trans (grow.peak_le he.le small))

/-- In fact the control's own smallness suffices without introducing
any larger book constant. -/
theorem stage_le (c : Control d n A K v C) (r : Rules d n ε) (he : 0 < ε)
    (hj : j ≤ n) (hp : p ≠ contact) (mem : b ∈ d.stage j p) (pos : 0 < b.σ) :
    b.σ ≤ 2*ε := by
  obtain ⟨ha, hk, _⟩ := caps c
  exact stage_le_of_small c r he (le_add_of_nonneg_right hk) (le_add_of_nonneg_left ha)
    le_rfl (by linarith only [c.small]) hj hp mem pos

/-- In particular an incoming rarefaction with a sufficiently strong
shock has no positive continuation, in either input order. -/
theorem Bounds.eliminated (h : Bounds e A K C)
    (shock : (0 < e.x ∧ 2*e.x ≤ -e.y) ∨ (0 < e.y ∧ 2*e.y ≤ -e.x)) :
    max e.u 0 = 0 := by
  apply max_eq_right
  rcases shock with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have hn : e.y < 0 := by linarith only [hx, hy]
    have le := (h.merge hn.ne).2
    rw [abs_of_neg hn] at le
    linarith only [le, hy]
  · have hn : e.x < 0 := by linarith only [hx, hy]
    have le := (h.merge hy.ne').1
    rw [abs_of_neg hn] at le
    linarith only [le, hx]

/-! Inputs for actual front tracking. Use the same signed birth
packet as the physical roster, including the case of an empty packet. -/

theorem Rules.of_sample {F : RiemannSolver} {u : Profile} (plan : Sampling.Plan F u)
    {k : ℕ} (c : Control d n A K v C) (he : 0 < ε)
    (start : d.stage 0 = plan.initialStage k ε)
    (binary : ∀ i < n, LocalGeneration.Binary (d.event i))
    (split : ∀ i < n, (d.event i).z = 0 →
      d.output i (d.secondary i) = ↑(InitialFans.split ε (d.event i).v))
    (apart : ∀ i < n, (d.event i).x ≤ 0 ∨ (d.event i).y ≤ 0) :
    Rules d n ε := by
  refine ⟨?_, ?_, apart⟩
  · intro p hp f mem _
    rw [start] at mem
    obtain ⟨i, _, _, piece, _⟩ := plan.initial_member k he p mem
    cases p with
    | contact => exact (hp rfl).elim
    | fast | slow => exact ⟨_, piece⟩
  · intro i hi p hp empty x mem _
    have lab := c.labels i hi
    rcases alternatives hp d i with ⟨eq, _⟩ | ⟨eq, _⟩ <;> subst p
    · have h := lab.x_mem ((binary i hi).live (c.solver i hi)).first
      rw [empty] at h
      exact (Multiset.notMem_zero _ h).elim
    · have hz : (d.event i).z = 0 := by
        by_contra hn
        have h := lab.z_mem hn
        rw [empty] at h
        exact Multiset.notMem_zero _ h
      rw [split i hi hz] at mem
      exact ⟨_, Multiset.mem_coe.mp mem⟩

/-- Exclusion of two positive arrivals only uses the signed incoming
pair, so it applies before choosing an accurate or simplified output. -/
theorem apart_of_input {w z : Family × ℝ} (ok : MeetingRule.Allowed w z)
    (read : MeetingRule.input w z p = front e.x + front e.y) :
    e.x ≤ 0 ∨ e.y ≤ 0 := by
  by_contra! h
  obtain ⟨hx, hy⟩ := h
  have two := congrArg Multiset.card read
  simp only [MeetingRule.input, front, ite_eq_right hx.ne', ite_eq_right hy.ne',
    Multiset.card_add, Multiset.card_singleton] at two
  by_cases hw : w.1 = p
  · by_cases hz : z.1 = p
    · have neg := (ok.resolve_left (by rw [hw, hz]; exact lt_irrefl _)).2.2
      rw [MeetingRule.input, ite_eq_left hw, ite_eq_left hz] at read
      have pos (x : ℝ) (mem : x ∈ ({w.2} + ({z.2} : Multiset ℝ))) : 0 < x := by
        rw [read, Multiset.mem_add, mem_front, mem_front] at mem
        rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      rcases neg with hn | hn
      · exact hn.not_gt (pos w.2 (by simp))
      · exact hn.not_gt (pos z.2 (by simp))
    · simp [hw, hz] at two
  · by_cases hz : z.1 = p <;> simp [hw, hz] at two

/-- Obtain the sign condition directly at a first meeting of an actual
flight from the speed ordering and the cyclic state path. -/
theorem apart_of_arrival {G : Gas} {s : List LaunchSpeeds.Front} {V : ℕ → ℝ}
    {J u δ z : ℝ} {base left : State} {Ω : Set State} {m k : ℕ}
    (launch : LaunchSpeeds.Launch G s J u δ V)
    (lay : LaunchSpeeds.Layout G s z) (path : LaunchSpeeds.Path G base Ω ε left s left)
    (first : ((LaunchSpeeds.scene G s).withSpeeds V).First (d.dt i))
    (pair : (m,k) ∈ ((LaunchSpeeds.scene G s).withSpeeds V).arrivals (d.dt i))
    (site : ((LaunchSpeeds.scene G s).withSpeeds V).site m (d.dt i) = Int.fract (d.site i))
    (tracks : d.paths i (d.primary i) = MeetingRule.paths G s V (d.primary i))
    (lab : d.Labels i) : (d.event i).x ≤ 0 ∨ (d.event i).y ≤ 0 := by
  apply apart_of_input (p := d.primary i) (launch.incoming lay path first pair).2.2
  rw [← MeetingRule.site_input launch first pair site, ← tracks]
  exact lab.xy

/-- Construct the book's fan table from a list of last live occurrences.
The endpoint can be the stage immediately before cancellation. The
indexing may distinguish copies of equal pieces. -/
theorem fans_of_endpoints (c : Control d n A K v C) (r : Rules d n ε) (he : 0 < ε)
    (ha : A ≤ Δ) (hk : K ≤ Δ) (hb : 4*C^2 ≤ B)
    (rare : Finset ℕ) (family : ℕ → Family) (stop : ℕ → ℕ) (wave : ℕ → Front)
    (live : ∀ f ∈ rare, stop f ≤ n ∧ family f ≠ contact ∧
      wave f ∈ d.stage (stop f) (family f) ∧ 0 < (wave f).σ) :
    ∃ fan : ℕ → Finiteness.Path,
      (∀ f ∈ rare, ∃ l, Trace d (family f) (stop f) l ∧ l.row (stop f) = wave f ∧
        fan f = l.path d (family f) (stop f) A C) ∧
      ∀ f ∈ rare, (fan f).Growth ε (B*Δ) := by
  have path (f : ℕ) : ∃ t : Finiteness.Path, f ∈ rare →
      (∃ l, Trace d (family f) (stop f) l ∧ l.row (stop f) = wave f ∧
        t = l.path d (family f) (stop f) A C) ∧ t.Growth ε (B*Δ) := by
    by_cases hf : f ∈ rare
    · obtain ⟨hj, hp, mem, pos⟩ := live f hf
      obtain ⟨l, tr, eq, grow⟩ := stage_growth c r he ha hk hb hj hp mem pos
      exact ⟨_, fun _ => ⟨⟨l, tr, eq, rfl⟩, grow⟩⟩
    · exact ⟨⟨0, 0, 0⟩, fun h => (hf h).elim⟩
  choose fan spec using path
  exact ⟨fan, fun f h => (spec f h).1, fun f h => (spec f h).2⟩

end RareLoad
end PeriodicEuler
end
end
