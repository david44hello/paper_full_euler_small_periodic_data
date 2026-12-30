-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Unit

@[expose] public section
noncomputable section
open Finset
namespace PeriodicEuler
namespace Finiteness

set_option autoImplicit false

/-! Lemma 2.5. One period, on an interval of length at most one.
A book records a finite prefix. The run at the end of the file allows
arbitrarily many events a priori. The constants and the bounds on fans
and crossings must work on every prefix and for every threshold. -/

variable {C Δ ε θ : ℝ} {j i : ℕ}

/-- The first label has the larger generation (break ties so it is the
one that ends in a same-family encounter). The incoming magnitudes are
a, b. The second family continues with u, the first with v if distinct.
The other families emit total mass w, including all pieces of new fans. -/
structure Pair where
  hi : ℕ
  lo : ℕ
  same : Bool
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

/-- Two family slots with incoming magnitudes (x,y) and z, their
continuations u and v, and new mass w. All are restricted to F_j. -/
structure Slice where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

namespace Slice

def gain (s : Slice) := max (s.u - (s.x + s.y)) 0 + max (s.v - s.z) 0 + s.w
def loss (s : Slice) := max (s.x + s.y - s.u) 0 + max (s.z - s.v) 0
def change (s : Slice) := s.u + s.v + s.w - (s.x + s.y + s.z)

/-- Lower bound on the change of the sum of squares. Only new families
can split, and their squares have been discarded. -/
def squareChange (s : Slice) := s.u ^ 2 + s.v ^ 2 - (s.x ^ 2 + s.y ^ 2 + s.z ^ 2)

theorem balance (s : Slice) : s.change = s.gain - s.loss := by
  have aux (a b : ℝ) : a - b = max (a - b) 0 - max (b - a) 0 := by
    rcases le_total a b with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  unfold change gain loss
  linarith only [aux s.u (s.x + s.y), aux s.v s.z]

theorem loss_nonneg (s : Slice) : 0 ≤ s.loss :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem square {s : Slice} (hxy : s.x + s.y ≤ Δ) (hz : s.z ≤ Δ)
    (hp : 0 ≤ s.x + s.y) (hq : 0 ≤ s.z) (hu : 0 ≤ s.u) (hv : 0 ≤ s.v) :
    2 * s.x * s.y ≤ s.squareChange + 2 * Δ * s.loss := by
  have drop {p q : ℝ} (h : p ≤ Δ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
      p ^ 2 - q ^ 2 ≤ 2 * Δ * max (p - q) 0 :=
    (sub_le_sub_left (pow_le_pow_left₀ (le_min hp hq) (min_le_right p q) 2) _).trans
      (UnitInteractions.square_drop h q)
  unfold squareChange loss
  linarith only [drop hxy hp hu, drop hz hq hv]

end Slice

namespace Pair

def product (e : Pair) := e.a * e.b

def full (e : Pair) : Slice :=
  if e.same then ⟨e.b, e.a, 0, e.u, 0, e.w⟩ else ⟨e.b, 0, e.a, e.u, e.v, e.w⟩

/-- If only the high label qualifies and the families coincide, all
its mass leaves. A new family has generation exactly g hi + 1. -/
def view (e : Pair) (g : ℕ → ℕ) (j : ℕ) : Slice :=
  if j ≤ g e.lo then e.full
  else if j ≤ g e.hi then
    if e.same then ⟨0, e.a, 0, 0, 0, e.w⟩ else ⟨0, 0, e.a, 0, e.v, e.w⟩
  else ⟨0, 0, 0, 0, 0, if j ≤ g e.hi + 1 then e.w else 0⟩

def charge (e : Pair) (g : ℕ → ℕ) (j : ℕ) :=
  if j ≤ g e.hi then e.product else 0

def merge (e : Pair) (g : ℕ → ℕ) (j : ℕ) :=
  if e.same then e.charge g j else 0

def cross (e : Pair) (g : ℕ → ℕ) (j : ℕ) :=
  if e.same then 0 else e.charge g j

/-- Local solver and ordering inputs. C dominates the constant for the
sum of positive changes, also in the case of a simplified interaction. -/
structure Local (e : Pair) (g : ℕ → ℕ) (C Δ : ℝ) : Prop where
  order : g e.lo ≤ g e.hi
  a : 0 ≤ e.a
  b : 0 ≤ e.b
  u : 0 ≤ e.u
  v : 0 ≤ e.v
  w : 0 ≤ e.w
  size : e.a + e.b ≤ Δ
  gain : e.full.gain ≤ C * e.product

variable {e : Pair} {g : ℕ → ℕ}

theorem Local.nonneg (h : e.Local g C Δ) : 0 ≤ e.product := mul_nonneg h.a h.b

theorem Local.next_gain (h : e.Local g C Δ) (j : ℕ) :
    (e.view g (j + 1)).gain ≤ C * e.charge g j := by
  have ho := h.order
  by_cases hj : j ≤ g e.hi
  · rw [charge, ite_eq_left hj]
    apply le_trans _ h.gain
    unfold view
    split
    · exact le_rfl
    · split
      · cases hs : e.same <;> simp [full, hs, Slice.gain, h.a]
      · rw [ite_eq_left (by omega : j + 1 ≤ g e.hi + 1)]
        simp only [Slice.gain, zero_add, sub_self, max_self]
        cases hs : e.same <;> simp [full, hs]
        exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · simp [charge, hj, view, show ¬ j + 1 ≤ g e.lo by omega,
      show ¬ j + 1 ≤ g e.hi by omega, Slice.gain]

/-- Use all squares, including rarefactions. This pays simultaneously
for cancellation and shock merging. For a mixed-generation merger the
whole high input is lost, which pays for its square and the product. -/
theorem Local.merge_le (h : e.Local g C Δ) (j : ℕ) :
    e.merge g j ≤ (e.view g j).squareChange + 2 * Δ * (e.view g j).loss := by
  have hd := (add_nonneg h.a h.b).trans h.size
  have ha := (le_add_of_nonneg_right h.b).trans h.size
  have hb := (le_add_of_nonneg_left h.a).trans h.size
  have base := Slice.square (s := e.view g j) (Δ := Δ)
  by_cases hl : j ≤ g e.lo
  · have hh := hl.trans h.order
    cases hs : e.same
    · simp only [merge, hs, Bool.false_eq_true, ↓reduceIte, view, hl, full] at base ⊢
      simpa using base (by simpa using hb) ha (by simpa using h.b) h.a h.u h.v
    · simp only [merge, hs, ↓reduceIte, charge, hh, view, hl, full] at base ⊢
      have H := base (by rw [add_comm]; exact h.size) hd (add_nonneg h.b h.a)
        le_rfl h.u le_rfl
      unfold product
      linarith only [H, mul_nonneg h.a h.b]
  · by_cases hh : j ≤ g e.hi
    · cases hs : e.same
      · simp only [merge, hs, Bool.false_eq_true, ↓reduceIte, view, hl, hh] at base ⊢
        simpa using base (by simpa using hd) ha (by simp) h.a le_rfl h.v
      · simp [view, hl, hh, hs, merge, charge, product, Slice.squareChange,
          Slice.loss, max_eq_left h.a]
        linarith only [mul_le_mul_of_nonneg_left h.size h.a, mul_nonneg hd h.a]
    · simp [view, hl, hh, merge, charge, Slice.squareChange, Slice.loss]

end Pair


/-- Follow a single front through its crossings. For rarefactions this
path follows the rarefaction even if its generation label changes. -/
structure Path where
  last : ℕ
  size : ℕ → ℝ
  factor : ℕ → ℝ

namespace Path

def peak (p : Path) : ℝ :=
  (range (p.last + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ p.size

/-- Crossing factors are 1 + factor i. Their increments have small sum
by the curve estimates of Lemma 2.4 and the individual growth laws. -/
structure Growth (p : Path) (b d : ℝ) : Prop where
  start : p.size 0 ≤ b
  nonneg : ∀ i < p.last, 0 ≤ p.factor i
  step : ∀ i < p.last, p.size (i + 1) ≤ (1 + p.factor i) * p.size i
  total : ∑ i ∈ range p.last, p.factor i ≤ d

theorem Growth.peak_le {p : Path} {b d : ℝ} (h : p.Growth b d)
    (hb : 0 ≤ b) (hd : d ≤ 1 / 2) : p.peak ≤ 2 * b := by
  have half (i : ℕ) (hi : i ≤ p.last) : ∑ t ∈ range i, p.factor t ≤ 1 / 2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun t ht _ => h.nonneg t (mem_range.mp ht))).trans (h.total.trans hd)
  have bound (i : ℕ) (hi : i ≤ p.last) :
      p.size i ≤ b + 2 * b * ∑ t ∈ range i, p.factor t := by
    induction i with
    | zero => simpa using h.start
    | succ i ih =>
      have ih' := ih (by omega)
      have hi' : p.size i ≤ 2 * b := by
        linarith only [ih', mul_le_mul_of_nonneg_left (half i (by omega)) hb]
      rw [sum_range_succ]
      linarith only [ih', h.step i hi, mul_le_mul_of_nonneg_left hi' (h.nonneg i hi)]
  refine sup'_le _ _ fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  linarith only [bound i hi', mul_le_mul_of_nonneg_left (half i hi') hb]

end Path

/-- Physical labels and their magnitudes. Multiplicities retain each
piece of a newly split fan. Zero continuing strength means extinction. -/
abbrev Roster := Multiset (ℕ × ℝ)

namespace Roster

def one (f : ℕ) (x : ℝ) : Roster := if x = 0 then 0 else {(f,x)}
def ids (s : Roster) := (s.map Prod.fst).toFinset
def values (s : Roster) := s.map Prod.snd
def tail (g : ℕ → ℕ) (j : ℕ) (s : Roster) :=
  values (s.filter fun z => j ≤ g z.1)

variable {s : Roster} {g : ℕ → ℕ}

theorem mem_ids {z : ℕ × ℝ} (hz : z ∈ s) : z.1 ∈ ids s :=
  Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)

@[simp] theorem ids_add (s t : Roster) : ids (s + t) = ids s ∪ ids t := by
  ext
  simp [ids]

theorem ids_one {f : ℕ} {x : ℝ} (hx : x ≠ 0) : ids (one f x) = {f} := by
  simp [one, hx, ids]

theorem ids_one_sub (f : ℕ) (x : ℝ) : ids (one f x) ⊆ {f} := by
  by_cases hx : x = 0 <;> simp [one, hx, ids]

theorem tail_add (g : ℕ → ℕ) (j : ℕ) (s t : Roster) :
    tail g j (s + t) = tail g j s + tail g j t := by
  simp [tail, values]

theorem tail_uniform {k : ℕ} (hk : ∀ f ∈ ids s, g f = k) (j : ℕ) :
    tail g j s = if j ≤ k then values s else 0 := by
  unfold tail
  by_cases hj : j ≤ k
  · rw [ite_eq_left hj, Multiset.filter_eq_self.mpr]
    exact fun z hz => (hk _ (mem_ids hz)).symm ▸ hj
  · rw [ite_eq_right hj]
    have hzero : s.filter (fun z => j ≤ g z.1) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro z hz
      obtain ⟨hz, hh⟩ := Multiset.mem_filter.mp hz
      exact hj (hh.trans_eq (hk _ (mem_ids hz)))
    simp [hzero, values]

theorem tail_singleton (g : ℕ → ℕ) (j : ℕ) (z : ℕ × ℝ) :
    tail g j {z} = if j ≤ g z.1 then ({z.2} : Multiset ℝ) else 0 := by
  have h : ∀ f ∈ ids {z}, g f = g z.1 := by simp [ids]
  rw [tail_uniform h]
  simp [values]

theorem tail_one (g : ℕ → ℕ) (j f : ℕ) (x : ℝ) :
    tail g j (one f x) = if j ≤ g f then UnitInteractions.front x else 0 := by
  by_cases hx : x = 0
  · simp [one, tail, values, UnitInteractions.front, hx]
  · simp [one, tail_singleton, UnitInteractions.front, hx]

theorem tail_le (g : ℕ → ℕ) (j : ℕ) (s : Roster) :
    UnitInteractions.mass (tail g j s) ≤ UnitInteractions.mass (values s) := by
  induction s using Multiset.induction_on with
  | empty => simp [tail, values]
  | cons z s ih =>
    rw [← Multiset.singleton_add]
    rw [tail_add, UnitInteractions.mass_add]
    have add : values ({z} + s : Roster) = values {z} + values s := by simp [values]
    rw [add, UnitInteractions.mass_add]
    apply add_le_add _ ih
    by_cases hz : j ≤ g z.1
    · simp [tail_singleton, hz, values]
    · simp [tail_singleton, hz, values, UnitInteractions.mass]

end Roster

/-- A finite prefix of the binary events, in two chronological lists.
PP events are indexed by range n. Each of the m remaining events is a
crossing of a PP birth index (nonphysical) and a physical label.
The path at a PP index with no nonphysical birth is identically zero.
Live rosters are indexed by the number of PP events already processed.
Mixed crossings leave all physical strengths unchanged. -/
structure Book where
  n : ℕ
  m : ℕ
  event : ℕ → Pair
  gen : ℕ → ℕ
  live : ℕ → Roster
  spawn : ℕ → Roster
  mixed : ℕ → ℕ × ℕ
  error : ℕ → Path
  rare : Finset ℕ
  fan : ℕ → Path

namespace Book

variable {b : Book}

def initial (b : Book) := Roster.ids (b.live 0)
def born (b : Book) (i : ℕ) := Roster.ids (b.spawn i)
def mass (b : Book) (j i : ℕ) := UnitInteractions.mass (Roster.tail b.gen j (b.live i))
def squares (b : Book) (j i : ℕ) := UnitInteractions.squares (Roster.tail b.gen j (b.live i))
def slice (b : Book) (j i : ℕ) := (b.event i).view b.gen j
def X (b : Book) (j : ℕ) := ∑ i ∈ range b.n, (b.event i).charge b.gen j
def P (b : Book) (j : ℕ) := ∑ i ∈ range b.n, (b.slice j i).gain
def L (b : Book) (j : ℕ) := ∑ i ∈ range b.n, (b.slice j i).loss
def products (b : Book) := ∑ i ∈ range b.n, (b.event i).product
def nonphysical (b : Book) := ∑ i ∈ range b.n, (b.error i).peak

/-- Adapter for the first use of Lemma 2.4. The split identifies the
same physical products in the two enumerations. -/
theorem products_of_unit {A K : ℝ} {t : UnitInteractions.Totals}
    (h : UnitInteractions.Estimates A K C t) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hc : 0 ≤ C) (hd : A + K ≤ Δ) (split : b.products = t.X₁ + t.X₂ + t.X₃) :
    b.products ≤ 32 * C * Δ ^ 2 :=
  split.trans_le (h.physical_products ha hk hc hd)

/-- A single unfiltered roster edit. The smaller generation keeps its
label. The other label can survive only in different-family crossings.
All other outgoing fronts are accounted for by spawn. -/
structure Update (b : Book) (i : ℕ) : Prop where
  generation : ∀ f ∈ b.born i, b.gen f = b.gen (b.event i).hi + 1
  newborn : UnitInteractions.mass (Roster.values (b.spawn i)) = (b.event i).w
  distinct : (b.event i).hi ≠ (b.event i).lo
  incoming : (b.event i).a ≠ 0 ∧ (b.event i).b ≠ 0
  edit : ∃ rest : Roster, (b.event i).hi ∉ Roster.ids rest ∧
    b.live i = Roster.one (b.event i).lo (b.event i).b +
      Roster.one (b.event i).hi (b.event i).a + rest ∧
    b.live (i+1) = Roster.one (b.event i).lo (b.event i).u +
      (if (b.event i).same then 0 else Roster.one (b.event i).hi (b.event i).v) +
      b.spawn i + rest

theorem Update.inputs (u : b.Update i) :
    (b.event i).hi ∈ Roster.ids (b.live i) ∧ (b.event i).lo ∈ Roster.ids (b.live i) := by
  obtain ⟨r, _, hin, _⟩ := u.edit
  simp [hin, Roster.ids_one u.incoming.1, Roster.ids_one u.incoming.2]

theorem Update.survivors (u : b.Update i) :
    Roster.ids (b.live (i+1)) ⊆ Roster.ids (b.live i) ∪ b.born i := by
  obtain ⟨r, _, hin, hout⟩ := u.edit
  rw [hout, hin]
  have hlo := Roster.ids_one_sub (b.event i).lo (b.event i).u
  have hhi := Roster.ids_one_sub (b.event i).hi (b.event i).v
  have hz : Roster.ids 0 = ∅ := by simp [Roster.ids]
  cases hs : (b.event i).same <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Roster.ids_add, Roster.ids_one u.incoming.1,
      Roster.ids_one u.incoming.2, hz, born] <;> grind

theorem Update.ended (u : b.Update i) (hs : (b.event i).same = true) :
    (b.event i).hi ∉ Roster.ids (b.live (i+1)) := by
  obtain ⟨r, hr, _, hout⟩ := u.edit
  have hlo : (b.event i).hi ∉ Roster.ids (Roster.one (b.event i).lo (b.event i).u) :=
    fun hm => u.distinct (mem_singleton.mp (Roster.ids_one_sub _ _ hm))
  have hnew : (b.event i).hi ∉ Roster.ids (b.spawn i) := by
    intro hm
    have he := u.generation _ hm
    omega
  simp [hout, hs, hlo, hr, hnew]

/-- Inputs on a prefix. The last line is Lemma 2.3 summed over at most
six ordered pairs of distinct families, with G ≤ Δ and L_G ≤ CΔ.
The argument below supplies the mass bound F and controls L_j. -/
structure Accounts (b : Book) (C Δ : ℝ) : Prop where
  pair : ∀ i < b.n, (b.event i).Local b.gen C Δ
  unit : b.products ≤ 32 * C * Δ ^ 2
  genOne : ∀ f ∈ b.initial, b.gen f = 1
  total : ∀ i ≤ b.n, UnitInteractions.mass (Roster.values (b.live i)) ≤ Δ
  update : ∀ i < b.n, b.Update i
  crossings : ∀ j ≥ 2, ∀ F : ℝ, (∀ i ≤ b.n, b.mass j i ≤ F) →
    ∑ i ∈ range b.n, (b.event i).cross b.gen j ≤
      6 * ((1 + C) * F * Δ + 2 * Δ * b.L j + 2 * F * (C * Δ))

namespace Accounts

theorem initial (h : b.Accounts C Δ) (j : ℕ) (hj : 2 ≤ j) :
    b.mass j 0 = 0 ∧ b.squares j 0 = 0 := by
  have e := Roster.tail_uniform (s := b.live 0) (g := b.gen) h.genOne j
  simp [mass, squares, e, show ¬j ≤ 1 by omega, UnitInteractions.mass, UnitInteractions.squares]

theorem size (h : b.Accounts C Δ) (i : ℕ) (hi : i ≤ b.n) (j : ℕ) :
    0 ≤ b.mass j i ∧ b.mass j i ≤ Δ ∧ b.squares j i ≤ (b.mass j i) ^ 2 :=
  ⟨UnitInteractions.mass_nonneg _, (Roster.tail_le _ _ _).trans (h.total i hi),
    (UnitInteractions.squares_bounds _).2⟩

/-- Derive both balances at every cutoff from the same physical event.
No estimate on the number of pieces or their individual squares is needed. -/
theorem account (h : b.Accounts C Δ) (i : ℕ) (hi : i < b.n) (j : ℕ) :
    b.mass j (i+1) - b.mass j i = (b.slice j i).change ∧
    (b.slice j i).squareChange ≤ b.squares j (i+1) - b.squares j i := by
  have hu := h.update i hi
  obtain ⟨r, _, hin, hout⟩ := hu.edit
  have hg := Roster.tail_uniform (s := b.spawn i) (g := b.gen) hu.generation j
  have he := h.pair i hi
  have ho := he.order
  have hn := (UnitInteractions.squares_bounds (Roster.values (b.spawn i))).1
  have zero : Roster.tail b.gen j 0 = 0 := by simp [Roster.tail, Roster.values]
  have zm : UnitInteractions.mass 0 = 0 := by simp [UnitInteractions.mass]
  have zs : UnitInteractions.squares 0 = 0 := by simp [UnitInteractions.squares]
  unfold mass squares slice
  rw [hin, hout]
  cases hs : (b.event i).same <;>
    simp only [Roster.tail_add, Roster.tail_one, hg, hs, Bool.false_eq_true, ↓reduceIte,
      zero, Pair.view, Pair.full] <;>
    split_ifs <;> first | omega | (
      simp only [Slice.change, Slice.squareChange, UnitInteractions.mass_add,
        UnitInteractions.squares_add, UnitInteractions.mass_front, UnitInteractions.squares_front,
        hu.newborn, abs_of_nonneg he.a, abs_of_nonneg he.b, abs_of_nonneg he.u,
        abs_of_nonneg he.v, zm, zs]
      constructor <;> linarith only [hn])

theorem supply (h : b.Accounts C Δ) (hj : 2 ≤ j) :
    (∀ i ≤ b.n, b.mass j i ≤ b.P j) ∧ b.L j ≤ b.P j := by
  have gain (i : ℕ) (hi : i < b.n) : 0 ≤ (b.slice j i).gain := by
    -- The last slot is a newborn magnitude.
    have hw := (h.pair i hi).w
    unfold slice Pair.view Pair.full Slice.gain
    split_ifs <;> exact add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (by first | exact hw | exact le_rfl)
  have bal (i : ℕ) (hi : i ≤ b.n) :
      b.mass j i = (∑ k ∈ range i, (b.slice j k).gain) - ∑ k ∈ range i, (b.slice j k).loss := by
    have hs := sum_congr (s₁ := range i) rfl (fun k hk =>
      (h.account k ((mem_range.mp hk).trans_le hi) j).1.trans (b.slice j k).balance)
    rw [sum_range_sub, (h.initial j hj).1, sub_zero, sum_sub_distrib] at hs
    exact hs
  constructor
  · intro i hi
    rw [bal i hi]
    exact (sub_le_self _ (sum_nonneg fun k _ => (b.slice j k).loss_nonneg)).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun k hk _ => gain k (mem_range.mp hk)))
  · exact sub_nonneg.mp ((h.size b.n le_rfl j).1.trans_eq (bal b.n le_rfl))

theorem increases (h : b.Accounts C Δ) (j : ℕ) : b.P (j + 1) ≤ C * b.X j := by
  unfold P X
  rw [mul_sum]
  exact sum_le_sum fun i hi => (h.pair i (mem_range.mp hi)).next_gain j

theorem charged (h : b.Accounts C Δ) (hd : 0 ≤ Δ) (hj : 2 ≤ j) :
    b.X j ≤ (21 + 18 * C) * Δ * b.P j := by
  obtain ⟨hm, hl⟩ := h.supply hj
  have hc := h.crossings j hj _ hm
  have step (i : ℕ) (hi : i ∈ range b.n) :
      (b.event i).charge b.gen j ≤ (b.event i).cross b.gen j +
        (b.squares j (i+1) - b.squares j i + 2 * Δ * (b.slice j i).loss) := by
    have hi' := mem_range.mp hi
    have split : (b.event i).charge b.gen j =
        (b.event i).cross b.gen j + (b.event i).merge b.gen j := by
      cases hs : (b.event i).same <;> simp [Pair.cross, Pair.merge, hs]
    rw [split]
    exact add_le_add le_rfl (((h.pair i hi').merge_le j).trans
      (add_le_add ((h.account i hi' j).2) le_rfl))
  have hs := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_range_sub, (h.initial j hj).2, sub_zero, ← mul_sum] at hs
  obtain ⟨hn, hsize, hsq⟩ := h.size b.n le_rfl j
  have hlast : b.squares j b.n ≤ Δ * b.P j := by
    rw [sq] at hsq
    exact hsq.trans (mul_le_mul hsize (hm _ le_rfl) hn hd)
  have hl' := mul_le_mul_of_nonneg_left hl hd
  unfold L at hc hl'
  unfold X
  linarith only [hs, hc, hlast, hl']

end Accounts
end Book


/-- A common smallness condition, independent of the mesh and solver. -/
structure Smallness (C Δ : ℝ) : Prop where
  one : 1 ≤ C
  nonneg : 0 ≤ Δ
  le_one : Δ ≤ 1
  small : 128 * C ^ 2 * Δ ≤ 1

namespace Smallness

theorem coeff (h : Smallness C Δ) : C * Δ ≤ C ^ 2 * Δ :=
  mul_le_mul_of_nonneg_right
    (by simpa [sq] using mul_le_mul_of_nonneg_left h.one (zero_le_one.trans h.one)) h.nonneg

theorem growth (h : Smallness C Δ) : C * Δ ≤ 1 / 2 := by
  linarith only [h.small, h.coeff]

theorem base (h : Smallness C Δ) : 32 * C * Δ ^ 2 ≤ 1 / 2 := by
  have hd : Δ ^ 2 ≤ Δ := by simpa [sq] using mul_le_mul_of_nonneg_left h.le_one h.nonneg
  linarith only [mul_le_mul_of_nonneg_left hd (zero_le_one.trans h.one), h.coeff, h.small]

theorem ratio (h : Smallness C Δ) : (21 + 18 * C) * Δ * C ≤ 1 / 2 := by
  linarith only [h.coeff, h.small]

end Smallness

namespace Book

variable {b : Book}

/-- The interaction tail, before making any choice of threshold. -/
theorem Accounts.geometric (h : b.Accounts C Δ) (s : Smallness C Δ) (j : ℕ) :
    b.X (j + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  have hc := zero_le_one.trans s.one
  have hd := s.nonneg
  induction j with
  | zero =>
    rw [pow_one]
    refine le_trans ?_ (h.unit.trans s.base)
    unfold X products
    refine sum_le_sum fun i hi => ?_
    unfold Pair.charge
    split
    · exact le_rfl
    · exact (h.pair i (mem_range.mp hi)).nonneg
  | succ j ih =>
    calc
      _ ≤ (21 + 18 * C) * Δ * b.P (j + 1 + 1) := h.charged hd (by omega)
      _ ≤ (21 + 18 * C) * Δ * (C * (1 / 2 : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left ((h.increases (j + 1)).trans
          (mul_le_mul_of_nonneg_left ih hc)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, pow_succ' _ (j + 1)]
        exact mul_le_mul_of_nonneg_right s.ratio (by positivity)

/-- Ever existing labels, including those subsequently cancelled. -/
def fronts (b : Book) := b.initial ∪ (range b.n).biUnion b.born
def low (b : Book) (j : ℕ) := b.fronts.filter fun f => b.gen f ≤ j
def lowEvents (b : Book) (j : ℕ) :=
  (range b.n).filter fun i => b.gen (b.event i).hi ≤ j
def exactEvents (b : Book) (θ : ℝ) :=
  (range b.n).filter fun i => θ ≤ (b.event i).product

end Book

/-- Bounds fixed for the mesh. The first two come from the initial
jump count and the fan splitting rule. The last counts translates. -/
structure Limits where
  start : ℕ
  fan : ℕ
  turns : ℕ

/-- A finite list of family slots. A shock or contact uses one label.
A rarefaction with magnitude b uses at most ceil (b / ε) labels. -/
structure FanCover (s : Finset ℕ) (ε J B : ℝ) where
  slots : Finset ℕ
  labels : ℕ → Finset ℕ
  amount : ℕ → ℝ
  cover : s ⊆ slots.biUnion labels
  nonneg : ∀ k ∈ slots, 0 ≤ amount k
  pieces : ∀ k ∈ slots, (labels k).card ≤ max 1 ⌈amount k / ε⌉₊
  count : (slots.card : ℝ) ≤ J
  total : ∑ k ∈ slots, amount k ≤ B

/-- The two facts about cutting a rarefaction, including the zero case. -/
theorem split_fan {x : ℝ} (hx : 0 ≤ x) (he : 0 < ε) :
    (↑(max 1 ⌈x / ε⌉₊) : ℝ) ≤ 1 + x / ε ∧ x / (⌈x / ε⌉₊ : ℝ) ≤ ε := by
  have hn := div_nonneg hx he.le
  constructor
  · rw [Nat.cast_max, Nat.cast_one]
    exact max_le (le_add_of_nonneg_right hn)
      ((Nat.ceil_lt_add_one hn).le.trans_eq (add_comm _ _))
  · have h := (div_le_iff₀ he).mp (Nat.le_ceil (x / ε))
    by_cases hz : (⌈x / ε⌉₊ : ℝ) = 0
    · simp [hz, he.le]
    · exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr
        (h.trans_eq (mul_comm _ _))

theorem FanCover.bound {s : Finset ℕ} {J B : ℝ} (a : FanCover s ε J B) (he : 0 < ε) :
    s.card ≤ ⌈J + B / ε⌉₊ := by
  have hc := (card_le_card a.cover).trans card_biUnion_le
  have hs : (s.card : ℝ) ≤ J + B / ε := calc
    _ ≤ ∑ k ∈ a.slots, ((a.labels k).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ k ∈ a.slots, (1 + a.amount k / ε) := by
      refine sum_le_sum fun k hk => le_trans ?_ (split_fan (a.nonneg k hk) he).1
      exact_mod_cast a.pieces k hk
    _ = a.slots.card + (∑ k ∈ a.slots, a.amount k) / ε := by
      rw [sum_add_distrib, ← sum_div]
      simp
    _ ≤ _ := add_le_add a.count (div_le_div_of_nonneg_right a.total he.le)
  exact_mod_cast hs.trans (Nat.le_ceil _)

namespace Limits

/-- Use at most J/ε initial family slots of total mass B and three
family slots per interaction of total newborn mass at most D. -/
def mesh (J B D : ℝ) (turns : ℕ) (ε : ℝ) : Limits :=
  ⟨⌈J / ε + B / ε⌉₊, ⌈3 + D / ε⌉₊, turns⟩

theorem mesh_counts {b : Book} {J B D : ℝ} (turns : ℕ) (he : 0 < ε)
    (data : FanCover b.initial ε (J / ε) B)
    (newborn : ∀ i < b.n, FanCover (b.born i) ε 3 D) :
    b.initial.card ≤ (mesh J B D turns ε).start ∧
    ∀ i < b.n, (b.born i).card ≤ (mesh J B D turns ε).fan :=
  ⟨data.bound he, fun i hi => (newborn i hi).bound he⟩

def pairs (l : Limits) (N : ℕ) := N + N * N * l.turns
def physical (l : Limits) (N : ℕ) := l.start + N * l.fan
def cutoff (l : Limits) : ℕ → ℕ
  | 0 => 0
  | j + 1 => l.physical (l.pairs (l.cutoff j))

def allEvents (l : Limits) (N : ℕ) := l.pairs N + l.pairs N * N * l.turns

theorem pairs_mono (l : Limits) : Monotone l.pairs := by
  intro n m h
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h))

theorem physical_mono (l : Limits) : Monotone l.physical := by
  intro n m h
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

end Limits

variable {l : Limits}

/-- Count a collection of crossings by the two labels modulo translation. -/
theorem count_pairs {s a d : Finset ℕ} {f : ℕ → ℕ × ℕ} {k : ℕ}
    (maps : ∀ i ∈ s, f i ∈ a ×ˢ d)
    (times : ∀ p, (s.filter fun i => f i = p).card ≤ k) :
    s.card ≤ a.card * d.card * k := by
  calc
    s.card = ∑ p ∈ a ×ˢ d, (s.filter fun i => f i = p).card := by
      simpa using (sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _ ∈ a ×ˢ d, k := sum_le_sum fun p _ => times p
    _ = _ := by simp

namespace Book

variable {b : Book}

def labels (b : Book) (i : ℕ) := ((b.event i).hi, (b.event i).lo)
def different (b : Book) (s : Finset ℕ) := s.filter fun i => (b.event i).same ≠ true
def same (b : Book) (s : Finset ℕ) := s.filter fun i => (b.event i).same = true

/-- Counting hypotheses on labels, with no assumed bound on n or m.
A new physical label cannot have been used at any earlier time. For
different families bound the number of meetings of each ordered pair.
Mixed crossings use the birth index as the nonphysical label. -/
structure Counting (b : Book) (l : Limits) (θ : ℝ) : Prop where
  start : b.initial.card ≤ l.start
  birth : ∀ i < b.n, ∀ f ∈ b.born i, θ ≤ (b.event i).product
  fan : ∀ i < b.n, (b.born i).card ≤ l.fan
  fresh : ∀ i < b.n, ∀ k < i, Disjoint (b.born i) (Roster.ids (b.live k))
  turns : ∀ p, ((b.different (range b.n)).filter fun i => b.labels i = p).card ≤ l.turns
  mixed : ∀ i < b.m, (b.mixed i).1 < b.n ∧ (b.mixed i).2 ∈ b.fronts
  mixedTurns : ∀ p, ((range b.m).filter fun i => b.mixed i = p).card ≤ l.turns

theorem Accounts.live_subset (a : b.Accounts C Δ) (i : ℕ) (hi : i ≤ b.n) :
    Roster.ids (b.live i) ⊆ b.fronts := by
  induction i with
  | zero => exact subset_union_left
  | succ i ih =>
    intro f hf
    rcases mem_union.mp ((a.update i hi).survivors hf) with hold | hnew
    · exact ih (by omega) hold
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, hnew⟩)

theorem Accounts.inputs (a : b.Accounts C Δ) (i : ℕ) (hi : i < b.n) :
    (b.event i).hi ∈ b.fronts ∧ (b.event i).lo ∈ b.fronts :=
  ⟨a.live_subset i hi.le (a.update i hi).inputs.1,
    a.live_subset i hi.le (a.update i hi).inputs.2⟩

namespace Counting

/-- A retired label never returns. Newborn labels must be fresh. -/
theorem retired (h : b.Counting l θ) (a : b.Accounts C Δ) (hi : i < b.n)
    (hs : (b.event i).same = true) (k : ℕ) (hik : i < k) (hk : k ≤ b.n) :
    (b.event i).hi ∉ Roster.ids (b.live k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · subst k
      exact (a.update i hi).ended hs
    intro hm
    have hlt : i < k := by omega
    rcases mem_union.mp ((a.update k hk).survivors hm) with hold | hnew
    · exact ih hlt (by omega) hold
    · exact disjoint_left.mp (h.fresh k hk i hlt) hnew (a.update i hi).inputs.1

theorem ends (h : b.Counting l θ) (a : b.Accounts C Δ) :
    Set.InjOn (fun i => (b.event i).hi) (b.same (range b.n) : Set ℕ) := by
  have ne {i k : ℕ} (hi : i ∈ b.same (range b.n)) (hk : k ∈ b.same (range b.n))
      (hlt : i < k) : (b.event i).hi ≠ (b.event k).hi := by
    obtain ⟨hi, hs⟩ := mem_filter.mp hi
    have hk' := mem_range.mp (mem_filter.mp hk).1
    intro eq
    exact h.retired a (mem_range.mp hi) hs k hlt hk'.le (eq.symm ▸ (a.update k hk').inputs.1)
  intro i hi k hk he
  exact le_antisymm (le_of_not_gt fun hlt => ne hk hi hlt he.symm)
    (le_of_not_gt fun hlt => ne hi hk hlt he)

theorem encounters (h : b.Counting l θ) (a : b.Accounts C Δ) {s F : Finset ℕ} (hs : s ⊆ range b.n)
    (hin : ∀ i ∈ s, (b.event i).hi ∈ F ∧ (b.event i).lo ∈ F) :
    s.card ≤ l.pairs F.card := by
  have hsame : b.same s ⊆ b.same (range b.n) := filter_subset_filter _ hs
  have he : (b.same s).card ≤ F.card :=
    card_le_card_of_injOn (fun i => (b.event i).hi)
      (fun i hi => (hin i (mem_filter.mp hi).1).1) ((h.ends a).mono hsame)
  have hd : (b.different s).card ≤ F.card * F.card * l.turns := by
    apply count_pairs (f := b.labels)
    · exact fun i hi => mem_product.mpr (hin i (mem_filter.mp hi).1)
    · exact fun p => (card_le_card (filter_subset_filter _ (filter_subset_filter _ hs))).trans
        (h.turns p)
  have eq : (b.same s).card + (b.different s).card = s.card :=
    card_filter_add_card_filter_not _
  exact eq.ge.trans (Nat.add_le_add he hd)

theorem low_events (h : b.Counting l θ) (a : b.Accounts C Δ) (j : ℕ) :
    (b.lowEvents j).card ≤ l.pairs (b.low j).card := by
  apply h.encounters a (filter_subset _ _)
  intro i hi
  obtain ⟨hi, hj⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  have hf := a.inputs i hi'
  exact ⟨mem_filter.mpr ⟨hf.1, hj⟩, mem_filter.mpr ⟨hf.2, (a.pair i hi').order.trans hj⟩⟩

theorem births (h : b.Counting l θ) {s F : Finset ℕ} (hs : s ⊆ range b.n)
    (hf : F ⊆ b.initial ∪ s.biUnion b.born) : F.card ≤ l.physical s.card := by
  have hu : (s.biUnion b.born).card ≤ s.card * l.fan := calc
    _ ≤ ∑ i ∈ s, (b.born i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ s, l.fan := sum_le_sum fun i hi => h.fan i (mem_range.mp (hs hi))
    _ = _ := by simp
  exact (card_le_card hf).trans ((card_union_le _ _).trans (Nat.add_le_add h.start hu))

/-- The recursion for N_j depends only on j and the mesh constants. -/
theorem low_fronts (h : b.Counting l θ) (a : b.Accounts C Δ) (j : ℕ) :
    (b.low j).card ≤ l.cutoff j := by
  induction j with
  | zero =>
    have empty : b.low 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨hf, hg⟩ := mem_filter.mp hf
      rcases mem_union.mp hf with h₀ | h₁
      · rw [a.genOne f h₀] at hg
        omega
      · obtain ⟨i, hi, hfi⟩ := mem_biUnion.mp h₁
        rw [(a.update i (mem_range.mp hi)).generation f hfi] at hg
        omega
    simp [empty]
  | succ j ih =>
    rw [Limits.cutoff]
    refine le_trans ?_ (l.physical_mono ((h.low_events a j).trans (l.pairs_mono ih)))
    apply h.births (filter_subset _ _)
    intro f hf
    obtain ⟨hf, hg⟩ := mem_filter.mp hf
    rcases mem_union.mp hf with h₀ | h₁
    · exact mem_union_left _ h₀
    · obtain ⟨i, hi, hfi⟩ := mem_biUnion.mp h₁
      rw [(a.update i (mem_range.mp hi)).generation f hfi] at hg
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi,
        Nat.le_of_succ_le_succ hg⟩, hfi⟩)

end Counting
end Book


/-- An upper bound for all physical labels that can occur for a fixed
positive threshold. No factor here is allowed to depend on prefix length. -/
def frontBound (l : Limits) (C Δ θ : ℝ) :=
  l.physical ⌈32 * C * Δ ^ 2 / θ⌉₊

namespace Book

variable {b : Book}

theorem Accounts.exact_count (h : b.Accounts C Δ) (ht : 0 < θ) :
    (b.exactEvents θ).card ≤ ⌈32 * C * Δ ^ 2 / θ⌉₊ := by
  have he : ((b.exactEvents θ).card : ℝ) * θ ≤ 32 * C * Δ ^ 2 := calc
    _ = ∑ _ ∈ b.exactEvents θ, θ := by simp
    _ ≤ ∑ i ∈ b.exactEvents θ, (b.event i).product :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ b.products := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => (h.pair i (mem_range.mp hi)).nonneg)
    _ ≤ _ := h.unit
  exact_mod_cast ((le_div_iff₀ ht).mpr he).trans (Nat.le_ceil _)

theorem Counting.all_fronts (h : b.Counting l θ) (a : b.Accounts C Δ) (ht : 0 < θ) :
    b.fronts.card ≤ frontBound l C Δ θ := by
  refine le_trans ?_ (l.physical_mono (a.exact_count ht))
  apply h.births (filter_subset _ _)
  intro f hf
  rcases mem_union.mp hf with h₀ | h₁
  · exact mem_union_left _ h₀
  · obtain ⟨i, hi, hfi⟩ := mem_biUnion.mp h₁
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi,
      h.birth i (mem_range.mp hi) f hfi⟩, hfi⟩)

/-- The two lists exhaust the events. At most one nonphysical label
can start at a physical event and no two nonphysical fronts meet. -/
theorem Counting.all_events (h : b.Counting l θ) (a : b.Accounts C Δ) (ht : 0 < θ) :
    b.n + b.m ≤ l.allEvents (frontBound l C Δ θ) := by
  have hf := h.all_fronts a ht
  have hp : b.n ≤ l.pairs (frontBound l C Δ θ) := by
    simpa only [card_range] using (h.encounters a (s := range b.n) (F := b.fronts)
      (Finset.Subset.refl _) (fun i hi => a.inputs i (mem_range.mp hi))).trans (l.pairs_mono hf)
  have hm : b.m ≤ b.n * b.fronts.card * l.turns := by
    have maps : ∀ i ∈ range b.m, b.mixed i ∈ range b.n ×ˢ b.fronts := by
      intro i hi
      have h' := h.mixed i (mem_range.mp hi)
      exact mem_product.mpr ⟨mem_range.mpr h'.1, h'.2⟩
    simpa only [card_range] using count_pairs maps h.mixedTurns
  exact Nat.add_le_add hp (hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hf)))

/-- Local growth along the two kinds of paths. The constant C absorbs
the curve estimates. A zero initial bound at an exact event records
the absence of a new nonphysical front there. -/
structure Paths (b : Book) (C Δ θ ε : ℝ) : Prop where
  errors : ∀ i < b.n, (b.error i).Growth
    (if θ ≤ (b.event i).product then 0 else C * (b.event i).product) (C * Δ)
  fans : ∀ f ∈ b.rare, (b.fan f).Growth ε (C * Δ)

theorem Paths.rarefactions (p : b.Paths C Δ θ ε) (s : Smallness C Δ) (he : 0 ≤ ε) :
    ∀ f ∈ b.rare, (b.fan f).peak ≤ 2 * ε :=
  fun f hf => (p.fans f hf).peak_le he s.growth

theorem Paths.error_le (p : b.Paths C Δ θ ε) (a : b.Accounts C Δ)
    (s : Smallness C Δ) (ht : 0 < θ) (j i : ℕ) (hi : i < b.n) :
    (b.error i).peak ≤ 2 * C * ((b.event i).charge b.gen (j+1) +
      if b.gen (b.event i).hi ≤ j then θ else 0) := by
  have hc := zero_le_one.trans s.one
  have hp := (a.pair i hi).nonneg
  refine ((p.errors i hi).peak_le (by split <;> positivity) s.growth).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hl : b.gen (b.event i).hi ≤ j
  · rw [ite_eq_left hl, Pair.charge, ite_eq_right (by omega : ¬ j+1 ≤ b.gen (b.event i).hi),
      zero_add]
    split
    · positivity
    · next h => exact mul_le_mul_of_nonneg_left (le_of_not_ge h) hc
  · rw [ite_eq_right hl, add_zero, Pair.charge, ite_eq_left (by omega : j + 1 ≤ b.gen (b.event i).hi)]
    split
    · positivity
    · exact le_rfl

/-- Split by the larger incoming generation. The high part uses X_{j+1}.
The other part counts events, independently of θ, before charging θ.
Each term of the left side is a separate maximum along a lifetime. -/
theorem nonphysical_bound (p : b.Paths C Δ θ ε) (a : b.Accounts C Δ)
    (h : b.Counting l θ) (s : Smallness C Δ) (ht : 0 < θ) (j : ℕ) :
    b.nonphysical ≤ 2 * C * (1 / 2 : ℝ) ^ (j + 1) +
      2 * C * (l.pairs (l.cutoff j) : ℝ) * θ := by
  have hc := zero_le_one.trans s.one
  have hn := (h.low_events a j).trans (l.pairs_mono (h.low_fronts a j))
  have hn' : ((b.lowEvents j).card : ℝ) ≤ l.pairs (l.cutoff j) := by exact_mod_cast hn
  calc
    _ ≤ ∑ i ∈ range b.n, 2 * C * ((b.event i).charge b.gen (j+1) +
        if b.gen (b.event i).hi ≤ j then θ else 0) :=
      sum_le_sum fun i hi => p.error_le a s ht j i (mem_range.mp hi)
    _ = 2 * C * (b.X (j+1) + (b.lowEvents j).card * θ) := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]
      simp [X, lowEvents]
    _ ≤ 2 * C * ((1 / 2 : ℝ) ^ (j + 1) + (l.pairs (l.cutoff j) : ℝ) * θ) :=
      mul_le_mul_of_nonneg_left (add_le_add (a.geometric s j)
        (mul_le_mul_of_nonneg_right hn' ht.le)) (by positivity)
    _ = _ := by ring

end Book

/-- Choose the generation cutoff first, then a positive threshold
uniform over all prefixes and all Δ in the smallness regime. -/
structure Choice (l : Limits) (C ε θ : ℝ) (j : ℕ) : Prop where
  positive : 0 < θ
  tail : 2 * C * (1 / 2 : ℝ) ^ (j + 1) ≤ ε / 4
  low : 2 * C * (l.pairs (l.cutoff j) : ℝ) * θ ≤ ε / 4
  step : C * θ ≤ ε

open Filter Topology in
theorem threshold (l : Limits) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ j : ℕ, ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → Choice l C ε θ j := by
  have decay : Tendsto (fun j : ℕ => 2 * C * (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
    simp only [pow_succ]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (1 / 2 : ℝ)).const_mul (2*C)
  obtain ⟨j, hj⟩ := (decay.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  let M := 2 * C * (l.pairs (l.cutoff j) : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hp : 0 < 1 + C + M := by positivity
  refine ⟨j, ε / 4 / (1 + C + M), by positivity, ?_⟩
  intro θ ht hθ
  have h := (le_div_iff₀ hp).mp hθ
  refine ⟨ht, hj.le, ?_, ?_⟩
  · change M * θ ≤ ε / 4
    linarith only [h, ht, mul_nonneg hc ht.le]
  · linarith only [h, mul_nonneg hm ht.le, ht, he]

theorem Book.nonphysical_budget {b : Book} (p : b.Paths C Δ θ ε) (a : b.Accounts C Δ)
    (h : b.Counting l θ) (s : Smallness C Δ) (q : Choice l C ε θ j) :
    b.nonphysical ≤ ε / 2 := by
  linarith only [nonphysical_bound p a h s q.positive j, q.tail, q.low]


/-- An execution is specified by the lengths of its available prefixes,
including the empty prefix. In particular reaching every n is allowed.
The count n here includes both kinds of events, resolved one at a time.
Radius is the largest distance to the reference state so far. -/
structure Run where
  reached : ℕ → Prop
  zero : reached 0
  earlier : ∀ {i n}, i ≤ n → reached n → reached i
  book : ℕ → Book
  length : ∀ n, reached n → (book n).n + (book n).m = n
  radius : ℕ → ℝ

namespace Run

variable {r : Run} {R : ℝ}

theorem empty (r : Run) : (r.book 0).nonphysical = 0 := by
  have hn : (r.book 0).n = 0 := (Nat.add_eq_zero_iff.mp (r.length 0 r.zero)).1
  simp [Book.nonphysical, hn]

/-- The finite event count alone rules out an infinite list, for *any*
positive threshold for which the prefix estimates hold. -/
theorem finite (r : Run) (ht : 0 < θ)
    (data : ∀ n, r.reached n → (r.book n).Accounts C Δ ∧ (r.book n).Counting l θ) :
    ∃ N, (∀ n, r.reached n ↔ n ≤ N) ∧ N ≤ l.allEvents (frontBound l C Δ θ) := by
  classical
  have bound (n : ℕ) (hn : r.reached n) : n ≤ l.allEvents (frontBound l C Δ θ) :=
    (r.length n hn).symm.trans_le ((data n hn).2.all_events (data n hn).1 ht)
  have stop : ∃ n, ¬ r.reached n :=
    ⟨l.allEvents (frontBound l C Δ θ) + 1, fun h => Nat.not_succ_le_self _ (bound _ h)⟩
  have no := Nat.find_spec stop
  cases e : Nat.find stop with
  | zero => rw [e] at no; exact (no r.zero).elim
  | succ n =>
    rw [e] at no
    have hn : r.reached n := by
      by_contra h
      have hh := Nat.find_min' stop h
      omega
    refine ⟨n, fun i => ⟨fun hi => ?_, fun hi => r.earlier hi hn⟩, bound n hn⟩
    by_contra h
    exact no (r.earlier (by omega) hi)

/-- The two provisional hypotheses of the paper. -/
def Safe (r : Run) (R ε : ℝ) (n : ℕ) :=
  r.radius n ≤ R ∧ (r.book n).nonphysical ≤ 4 * ε

/-- What must be supplied by the front algorithm on a controlled prefix.
The line estimate uses physical crossings, boundedly many translates
of each nonphysical front and passage to one-sided limits. The step
bounds only concern one further interaction from a controlled prefix. -/
structure Inputs (r : Run) (l : Limits) (C R Δ ε θ : ℝ) : Prop where
  initial : r.radius 0 ≤ R / 4
  accounts : ∀ n, r.reached n → r.Safe R ε n → (r.book n).Accounts C Δ
  counting : ∀ n, r.reached n → r.Safe R ε n → (r.book n).Counting l θ
  paths : ∀ n, r.reached n → r.Safe R ε n → (r.book n).Paths C Δ θ ε
  line : ∀ n, r.reached n → r.Safe R ε n →
    r.radius n ≤ r.radius 0 + C * Δ + C * (r.book n).nonphysical
  step : ∀ n, r.reached (n+1) → r.Safe R ε n →
    r.radius (n+1) ≤ r.radius n + C * (Δ + ε) ∧
    (r.book (n+1)).nonphysical ≤ 2 * (r.book n).nonphysical + C * θ

/-- Neither provisional hypothesis can be the first to fail. The proof
does not use the crossing or solver estimates on the next prefix. -/
theorem Inputs.safe (h : r.Inputs l C R Δ ε θ) (s : Smallness C Δ)
    (q : Choice l C ε θ j) (hr : 0 < R) (he : 0 < ε)
    (hd : C * Δ ≤ R / 8) (hm : C * ε ≤ R / 8) :
    ∀ n, r.reached n → r.Safe R ε n := by
  intro n hn
  induction n with
  | zero =>
    exact ⟨by linarith only [h.initial, hr], by rw [r.empty]; positivity⟩
  | succ n ih =>
    have hn' := r.earlier (Nat.le_succ n) hn
    have ok := ih hn'
    have budget := Book.nonphysical_budget (h.paths n hn' ok) (h.accounts n hn' ok)
      (h.counting n hn' ok) s q
    obtain ⟨hstate, herr⟩ := h.step n hn ok
    constructor
    · linarith only [hstate, h.line n hn' ok, h.initial, hr, hd, hm,
        mul_le_mul_of_nonneg_left budget (zero_le_one.trans s.one)]
    · linarith only [herr, q.step, budget, he]

/-- All conclusions are uniform up to and including the last prefix.
In particular the peak sum is over all births, including fronts that
no longer exist, and the extra factor 1/2 is retained. -/
structure Conclusion (r : Run) (l : Limits) (C R Δ ε θ : ℝ) : Prop where
  last : ∃ N, (∀ n, r.reached n ↔ n ≤ N) ∧ N ≤ l.allEvents (frontBound l C Δ θ)
  fronts : ∀ n, r.reached n → (r.book n).fronts.card ≤ frontBound l C Δ θ
  rarefactions : ∀ n, r.reached n → ∀ f ∈ (r.book n).rare, ((r.book n).fan f).peak ≤ 2 * ε
  errors : ∀ n, r.reached n → (r.book n).nonphysical ≤ ε / 2
  states : ∀ n, r.reached n → r.radius n ≤ R
  generations : ∀ n, r.reached n → ∀ j, (r.book n).X (j+1) ≤ (1 / 2 : ℝ) ^ (j+1)

theorem Inputs.conclusion (h : r.Inputs l C R Δ ε θ) (s : Smallness C Δ)
    (q : Choice l C ε θ j) (hr : 0 < R) (he : 0 < ε)
    (hd : C * Δ ≤ R / 8) (hm : C * ε ≤ R / 8) : r.Conclusion l C R Δ ε θ := by
  have ok := h.safe s q hr he hd hm
  have a (n : ℕ) (hn : r.reached n) := h.accounts n hn (ok n hn)
  have c (n : ℕ) (hn : r.reached n) := h.counting n hn (ok n hn)
  have p (n : ℕ) (hn : r.reached n) := h.paths n hn (ok n hn)
  exact ⟨r.finite q.positive (fun n hn => ⟨a n hn, c n hn⟩),
    fun n hn => (c n hn).all_fronts (a n hn) q.positive,
    fun n hn => (p n hn).rarefactions s he.le,
    fun n hn => Book.nonphysical_budget (p n hn) (a n hn) (c n hn) s q,
    fun n hn => (ok n hn).1,
    fun n hn => (a n hn).geometric s⟩

end Run

/-- Lemma 2.5 for executions satisfying the stated algorithmic inputs.
The mesh bounds l ε are fixed before the threshold is chosen. Neither
the smallness cutoffs nor the threshold depend on an execution. -/
theorem finiteness_and_threshold {R : ℝ} (hc : 1 ≤ C) (hr : 0 < R) (l : ℝ → Limits) :
    ∃ Δ₀ ε₀ : ℝ, 0 < Δ₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ Δ₀ → ∀ r : Run,
        r.Inputs (l ε) C R Δ ε θ → r.Conclusion (l ε) C R Δ ε θ := by
  have hc' := lt_of_lt_of_le zero_lt_one hc
  refine ⟨min 1 (min (1 / (128 * C ^ 2)) (R / 8 / C)), R / 8 / C,
    by positivity, by positivity, ?_⟩
  intro ε he he'
  obtain ⟨j, θ₀, hp, hq⟩ := threshold (l ε) hc'.le he
  refine ⟨θ₀, hp, ?_⟩
  intro θ ht ht' Δ hd hd' r h
  obtain ⟨hd₁, hd'⟩ := le_min_iff.mp hd'
  obtain ⟨hs, hd₂⟩ := le_min_iff.mp hd'
  have small : Smallness C Δ :=
    ⟨hc, hd, hd₁, by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hs⟩
  exact h.conclusion small (hq θ ht ht') hr he
    (by rw [mul_comm]; exact (le_div_iff₀ hc').mp hd₂)
    (by rw [mul_comm]; exact (le_div_iff₀ hc').mp he')

end Finiteness
end PeriodicEuler
end
end

