-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Finiteness
public import PeriodicEuler.CrossingGeometry

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace TransverseGeneration

open Finiteness Crossings PrefixLink PrefixLink.CrossingGeometry Family
open scoped Classical
set_option autoImplicit false

/-! Lemma 2.5, different families. Mark each signed track by the permanent
physical label in the book. Select one family above a generation cutoff
and leave its partner intact. The faster family always comes first in
the crossing schedule, even when the marked family is the slower one. -/

variable {b : Book} {d : Diagram} {C Δ F G v : ℝ} {i j : ℕ} {p q : Family}

/-- The local and size fields used before constructing the crossing field. -/
structure Edits (b : Book) (C Δ : ℝ) : Prop where
  pair : ∀ i < b.n, (b.event i).Local b.gen C Δ
  total : ∀ i ≤ b.n, UnitInteractions.mass (Roster.values (b.live i)) ≤ Δ
  update : ∀ i < b.n, b.Update i

/-- Mass in one family at a specified generation cutoff. -/
def submass (family : ℕ → Family) (g : ℕ → ℕ) (p : Family) (j : ℕ) (s : Roster) :=
  UnitInteractions.mass (Roster.tail g j (s.filter fun z => family z.1 = p))

section Roster

variable (family : ℕ → Family) (g : ℕ → ℕ) (p : Family) (j : ℕ)

theorem submass_nonneg (s : Roster) : 0 ≤ submass family g p j s :=
  UnitInteractions.mass_nonneg _

theorem submass_add (s t : Roster) :
    submass family g p j (s + t) = submass family g p j s + submass family g p j t := by
  simp only [submass, Multiset.filter_add, Roster.tail_add, UnitInteractions.mass_add]

theorem submass_le (s : Roster) :
    submass family g p j s ≤ UnitInteractions.mass (Roster.tail g j s) := by
  let P := fun z : ℕ × ℝ => family z.1 = p
  have he := Multiset.filter_add_not P s
  unfold submass
  exact (le_add_of_nonneg_right
    (UnitInteractions.mass_nonneg (Roster.tail g j (s.filter fun z => ¬ P z)))).trans_eq
    (by rw [← UnitInteractions.mass_add, ← Roster.tail_add, he])

theorem submass_single (f : ℕ) (x : ℝ) :
    submass family g p j {(f,x)} =
      if family f = p ∧ j ≤ g f then |x| else 0 := by
  by_cases hf : family f = p <;> by_cases hj : j ≤ g f <;>
    simp [submass, hf, hj, Multiset.filter_singleton, Roster.tail, Roster.values, UnitInteractions.mass]

theorem submass_one (f : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    submass family g p j (Roster.one f x) =
      if family f = p ∧ j ≤ g f then x else 0 := by
  by_cases h : x = 0
  · simp [Roster.one, h, submass, Roster.tail, Roster.values, UnitInteractions.mass]
  · rw [Roster.one, ite_eq_right h, submass_single, abs_of_nonneg hx]

end Roster

/-- A merger with only the high label selected loses its entire input.
For distinct families at most one of the two slots is selected. -/
private theorem selected_loss {e : Finiteness.Pair} {g : ℕ → ℕ}
    (family : ℕ → Family) (p : Family) (j : ℕ)
    (ord : g e.lo ≤ g e.hi) (same : e.same = true ↔ family e.hi = family e.lo) :
    decrease ((if family e.lo = p ∧ j ≤ g e.lo then e.b else 0) +
        (if family e.hi = p ∧ j ≤ g e.hi then e.a else 0))
      ((if family e.lo = p ∧ j ≤ g e.lo then e.u else 0) +
        (if e.same then 0 else if family e.hi = p ∧ j ≤ g e.hi then e.v else 0))
    ≤ (e.view g j).loss := by
  by_cases hl : j ≤ g e.lo
  · have hh := hl.trans ord
    by_cases hs : e.same = true
    · by_cases hp : family e.lo = p <;>
        simp [Pair.view, Pair.full, Slice.loss, decrease, hl, hh, hs, same.mp hs, hp]
    · by_cases hp : family e.lo = p
      · have hn : family e.hi ≠ p := fun h => hs (same.mpr (h.trans hp.symm))
        simp [Pair.view, Pair.full, Slice.loss, decrease, hl, hh, hs, hp, hn]
      · by_cases hq : family e.hi = p <;>
          simp [Pair.view, Pair.full, Slice.loss, decrease, hl, hh, hs, hp, hq,
            add_nonneg]
  · by_cases hh : j ≤ g e.hi
    · by_cases hp : family e.hi = p <;> cases hs : e.same <;>
        simp [Pair.view, Slice.loss, decrease, hl, hh, hp, hs]
    · simp [Pair.view, Slice.loss, decrease, hl, hh]

/-- The projected loss is paid by the book's two slots. Unrestricted
births can only lower the loss, irrespective of fan multiplicities. -/
theorem Edits.loss (a : Edits b C Δ) (hi : i < b.n) (family : ℕ → Family)
    (same : (b.event i).same = true ↔ family (b.event i).hi = family (b.event i).lo)
    (p : Family) (j : ℕ) :
    decrease (submass family b.gen p j (b.live i))
        (submass family b.gen p j (b.live (i+1))) ≤ (b.slice j i).loss := by
  obtain ⟨r, _, hin, hout⟩ := (a.update i hi).edit
  have he := a.pair i hi
  have zero : submass family b.gen p j 0 = 0 := by
    simp [submass, Roster.tail, Roster.values, UnitInteractions.mass]
  rw [hin, hout]
  simp only [submass_add, apply_ite (submass family b.gen p j), zero,
    submass_one _ _ _ _ _ he.a, submass_one _ _ _ _ _ he.b,
    submass_one _ _ _ _ _ he.u, submass_one _ _ _ _ _ he.v]
  refine le_trans ?_ (selected_loss family p j he.order same)
  unfold decrease
  rw [add_sub_add_right_eq_sub]
  exact max_le_max (sub_le_sub_left (le_add_of_nonneg_right
    (submass_nonneg _ _ _ _ _)) _) le_rfl

/-- At cutoff zero every label qualifies. Telescope the full mass
balance, using the local gain estimate only for the increases. -/
theorem Edits.full_loss (a : Edits b C Δ) :
    b.L 0 ≤ Δ + C * b.products := by
  let m := fun i => UnitInteractions.mass (Roster.values (b.live i))
  have add (s t : Roster) : Roster.values (s+t) = Roster.values s + Roster.values t := by
    simp [Roster.values]
  have one (f : ℕ) (x : ℝ) : Roster.values (Roster.one f x) = UnitInteractions.front x := by
    by_cases h : x = 0 <;> simp [Roster.one, UnitInteractions.front, Roster.values, h]
  have step (i : ℕ) (hi : i ∈ Finset.range b.n) :
      (b.slice 0 i).loss + (m (i+1) - m i) ≤ C * (b.event i).product := by
    have he := a.pair i (Finset.mem_range.mp hi)
    have hu := a.update i (Finset.mem_range.mp hi)
    obtain ⟨r, _, hin, hout⟩ := hu.edit
    have hm : m (i+1) - m i = (b.event i).full.change := by
      unfold m
      rw [hin, hout]
      cases hs : (b.event i).same <;>
        simp only [Pair.full, Slice.change, hs, Bool.false_eq_true, ↓reduceIte,
          add, one, UnitInteractions.mass_add, UnitInteractions.mass_front,
          hu.newborn, abs_of_nonneg he.a, abs_of_nonneg he.b, abs_of_nonneg he.u,
          abs_of_nonneg he.v, show UnitInteractions.mass (Roster.values 0) = 0 by
            simp [UnitInteractions.mass, Roster.values]] <;> ring
    rw [hm, Slice.balance, Book.slice, Pair.view, ite_eq_left (Nat.zero_le _)]
    linarith only [he.gain]
  have hs := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.mul_sum] at hs
  have start : m 0 ≤ Δ := a.total 0 (Nat.zero_le _)
  have last : 0 ≤ m b.n := UnitInteractions.mass_nonneg _
  unfold Book.L Book.products
  linarith only [hs, start, last]

/-- The sharp schedule estimate spends one copy of each loss. Thus the
factor two in the accounts accommodates the full partner loss even for C = 1. -/
theorem Edits.partner_loss (a : Edits b C Δ) (s : Smallness C Δ)
    (unit : b.products ≤ 32 * C * Δ ^ 2) : b.L 0 ≤ 2 * (C * Δ) := by
  linarith only [a.full_loss, mul_le_mul_of_nonneg_left unit (zero_le_one.trans s.one),
    mul_le_mul_of_nonneg_right s.small s.nonneg, mul_le_mul_of_nonneg_right s.one s.nonneg,
    s.nonneg]

/-- Each row starts just after the preceding replacement. Row n is
needed only for its initial snapshot. The two named tracks give the
signed incoming strengths, including at simultaneous events. -/
structure Marks where
  family : ℕ → Family
  row : ℕ → List (ℕ × Track)
  hi : ℕ → Track
  lo : ℕ → Track

namespace Marks

variable (t : Marks)

def keep (g : ℕ → ℕ) (p : Family) (j : ℕ) (z : ℕ × Track) : Bool :=
  decide (t.family z.1 = p ∧ j ≤ g z.1)

def frame (T : ℝ) (z : ℕ × Track) := snapshot T z.2

def bookRow (l : List (ℕ × Track)) : Roster :=
  ↑(l.map fun z => (z.1, |z.2.σ|))

def bystanders (x T : ℝ) (l : List (ℕ × Track)) :=
  l.filter fun z => !(atSite x (frame T z))

/-- Unchanged labels and signed snapshots modulo translations and a
change of circular cut. The tracks on the two flights may differ. -/
def Aligned (T : ℝ) (l r : List (ℕ × Track)) : Prop :=
  ∃ a b, l = a ++ b ∧ List.Forall₂ (fun z w =>
    z.1 = w.1 ∧ (frame T z).rep = (frame 0 w).rep) (b ++ a) r

def Arrives (d : Diagram) (i f : ℕ) (u : Track) (a : ℝ) : Prop :=
  (f,u) ∈ t.row i ∧ Int.fract (u.x (d.dt i)) = Int.fract (d.site i) ∧ |u.σ| = a

/-- The marks on the full diagram. Only ordinary labels, bystanders
and incidences are supplied. All cutoffs use this same record. -/
structure Labels (d : Diagram) (b : Book) : Prop where
  paths : ∀ i < b.n, ∀ p, ((t.row i).filter (t.keep b.gen p 0)).map Prod.snd = d.paths i p
  live : ∀ i ≤ b.n, b.live i = bookRow (t.row i)
  unchanged : ∀ i < b.n, Aligned (d.dt i)
    (bystanders (d.site i) (d.dt i) (t.row i)) (bystanders (d.site i) 0 (t.row (i+1)))
  same : ∀ i < b.n, (b.event i).same = true ↔
    t.family (b.event i).hi = t.family (b.event i).lo
  high : ∀ i < b.n, t.Arrives d i (b.event i).hi (t.hi i) (b.event i).a
  low : ∀ i < b.n, t.Arrives d i (b.event i).lo (t.lo i) (b.event i).b

/-- The solver data are left untouched. Only the spatial part of the
diagram is used for the restricted schedule. -/
def cut (d : Diagram) (b : Book) (k : Family → ℕ) : Diagram :=
  { d with
    stage := fun i p => ((t.row i).filter (t.keep b.gen p (k p))).map (frame 0)
    paths := fun i p => ((t.row i).filter (t.keep b.gen p (k p))).map Prod.snd }

variable {t} {T : ℝ} {l r : List (ℕ × Track)} {k : Family → ℕ}

private theorem filter_match (t : Marks) (g : ℕ → ℕ) (p : Family) (j : ℕ)
    (w : List.Forall₂ (fun z u => z.1 = u.1 ∧ (frame T z).rep = (frame 0 u).rep) l r) :
    ((l.filter (t.keep g p j)).map (frame T)).map Front.rep =
      ((r.filter (t.keep g p j)).map (frame 0)).map Front.rep := by
  induction w with
  | nil => rfl
  | @cons z u l r rel _ ih =>
    have eq : t.keep g p j z = t.keep g p j u := by simp only [keep, rel.1]
    rw [List.filter_cons, List.filter_cons, eq]
    split <;> simp only [List.map_cons, ih, rel.2]

theorem Aligned.cyclic (w : Aligned T l r) (t : Marks) (g : ℕ → ℕ) (p : Family) (j : ℕ) :
    Cyclic ((l.filter (t.keep g p j)).map (frame T))
      ((r.filter (t.keep g p j)).map (frame 0)) := by
  obtain ⟨a, b, rfl, hw⟩ := w
  unfold Cyclic
  rw [← filter_match t g p j hw]
  simp only [List.filter_append, List.map_append]
  exact ⟨_, List.rotate_append_length_eq _ _⟩

private theorem away_frame (x T : ℝ) (l : List (ℕ × Track)) (f : ℕ × Track → Bool) :
    away x ((l.filter f).map (frame T)) = ((bystanders x T l).filter f).map (frame T) := by
  simp only [away, bystanders, List.filter_map, List.filter_filter, Function.comp_def,
    Bool.and_comm]

theorem Labels.layout (h : t.Labels d b) (lay : d.Layout b.n) (k : Family → ℕ) :
    (t.cut d b k).Layout b.n := by
  refine ⟨lay.zero, lay.forward, lay.later, lay.horizon, lay.distinct, ?_, ?_⟩
  · intro i _ p
    refine ⟨0, ?_⟩
    simp only [List.rotate_zero, Diagram.start, cut, List.map_map, Function.comp_def, frame]
  · intro i hi p
    have eq : (t.cut d b k).finish i p =
        ((t.row i).filter (t.keep b.gen p (k p))).map (frame (d.dt i)) := by
      simp only [Diagram.finish, cut, List.map_map]
      rfl
    rw [eq]
    change Cyclic (away (d.site i) _) (away (d.site i)
      (((t.row (i+1)).filter (t.keep b.gen p (k p))).map (frame 0)))
    rw [away_frame, away_frame]
    exact (h.unchanged i hi).cyclic t _ _ _

theorem Labels.path_mem (h : t.Labels d b) (hi : i < b.n) {u : Track}
    (hu : u ∈ (t.cut d b k).paths i p) : u ∈ d.paths i p := by
  rw [← h.paths i hi]
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hz, hk⟩ := List.mem_filter.mp hz
  exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz,
    decide_eq_true ⟨(of_decide_eq_true hk).1, Nat.zero_le _⟩⟩, rfl⟩

theorem Labels.speeds (h : t.Labels d b) (hi : i < b.n) (k : Family → ℕ)
    (sp : Speeds v C (d.dt i) (d.paths i p) (d.paths i q)) :
    Speeds v C ((t.cut d b k).dt i) ((t.cut d b k).paths i p) ((t.cut d b k).paths i q) :=
  fun _ hf _ hg => sp _ (h.path_mem hi hf) _ (h.path_mem hi hg)

theorem Arrives.input {f : ℕ} {u : Track} {a : ℝ} (h : t.Arrives d i f u a)
    (hp : t.family f = p) (hj : k p ≤ b.gen f) :
    u.σ ∈ (t.cut d b k).input i p := by
  apply Multiset.mem_coe.mpr
  refine List.mem_map.mpr ⟨snapshot (d.dt i) u, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · exact List.mem_map.mpr ⟨u, List.mem_map.mpr ⟨(f,u), List.mem_filter.mpr
      ⟨h.1, decide_eq_true ⟨hp,hj⟩⟩, rfl⟩, rfl⟩
  · exact decide_eq_true h.2.1

theorem mass_row (t : Marks) (g : ℕ → ℕ) (p : Family) (j : ℕ) (l : List (ℕ × Track)) :
    mass ((l.filter (t.keep g p j)).map (frame 0)) =
      submass t.family g p j (bookRow l) := by
  induction l with
  | nil => simp [bookRow, mass, submass, Roster.tail, Roster.values, UnitInteractions.mass]
  | cons z l ih =>
    have eq : bookRow (z :: l) = {(z.1, |z.2.σ|)} + bookRow l := by
      simp [bookRow]
    rw [eq, submass_add, submass_single, ← ih, List.filter_cons]
    by_cases hz : t.family z.1 = p ∧ j ≤ g z.1 <;>
      simp [keep, hz, mass, frame, snapshot, Front.weight]

theorem Labels.mass_eq (h : t.Labels d b) (hi : i ≤ b.n) (k : Family → ℕ) (p : Family) :
    mass ((t.cut d b k).stage i p) = submass t.family b.gen p (k p) (b.live i) := by
  rw [h.live i hi]
  exact mass_row _ _ _ _ _

theorem Labels.mass_le (h : t.Labels d b) (hi : i ≤ b.n) (k : Family → ℕ) (p : Family) :
    mass ((t.cut d b k).stage i p) ≤ b.mass (k p) i :=
  (h.mass_eq hi k p).trans_le (submass_le _ _ _ _ _)

theorem Labels.loss_le (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (hi : i < b.n) (k : Family → ℕ) (p : Family) :
    ((t.cut d b k).change i p).loss ≤ (b.slice (k p) i).loss := by
  rw [(h.layout lay k).loss_eq hi, h.mass_eq hi.le, h.mass_eq hi]
  exact a.loss hi _ (h.same i hi) _ _

/-! Read both losses and the signed incidences from the very same
flight and replacement list. The prefix bound uses the sharper form
of the potential estimate before its loss coefficients are doubled. -/

private theorem sum_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem Labels.schedule_losses (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (k : Family → ℕ) (p q : Family) :
    lossesF ((t.cut d b k).steps p q b.n) ≤ b.L (k p) ∧
    lossesG ((t.cut d b k).steps p q b.n) ≤ b.L (k q) := by
  obtain ⟨hf, hg⟩ := PrefixLink.schedule_losses ((t.cut d b k).steps p q b.n)
  rw [Diagram.replacements, List.map_map, Function.comp_def, sum_list] at hf hg
  rw [hf, hg]
  exact ⟨Finset.sum_le_sum fun i hi => h.loss_le lay a (Finset.mem_range.mp hi) k p,
    Finset.sum_le_sum fun i hi => h.loss_le lay a (Finset.mem_range.mp hi) k q⟩

/-- An ordered two-family estimate, with independently chosen cutoffs.
Spacetime tags in `Diagram.hits` keep the multiplicities at a common time. -/
theorem Labels.products (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (hv : 0 < v) (hc : v ≤ C)
    (speed : ∀ i < b.n, Speeds v C (d.dt i) (d.paths i p) (d.paths i q))
    (capF : ∀ i ≤ b.n, b.mass (k p) i ≤ F) (capG : ∀ i ≤ b.n, b.mass (k q) i ≤ G)
    {w : ℕ → ℝ × ℝ}
    (inputs : ∀ i < b.n, (w i).1 * (w i).2 ≠ 0 →
      (w i).1 ∈ (t.cut d b k).input i p ∧ (w i).2 ∈ (t.cut d b k).input i q) :
    ∑ i ∈ Finset.range b.n, product (w i) ≤
      (1+C)*F*G + G*b.L (k p) + F*b.L (k q) := by
  have layout := h.layout lay k
  have sched := Diagram.schedule (p := p) (q := q) layout le_rfl
    (fun i hi => ⟨(h.mass_le hi k p).trans (capF i hi), (h.mass_le hi k q).trans (capG i hi)⟩)
    (fun i hi => h.speeds hi k (speed i hi))
  have hits := Diagram.hits layout le_rfl inputs
  refine (products_le hv sched hits).trans ((sched.estimate hv hc).trans ?_)
  have ht : duration ((t.cut d b k).steps p q b.n) ≤ 1 := by
    rw [layout.duration_eq]
    exact layout.horizon
  obtain ⟨hf, hg⟩ := h.schedule_losses lay a k p q
  have hF := (mass_nonneg _).trans sched.final_bound.1
  have hG := (mass_nonneg _).trans sched.final_bound.2
  have time := mul_le_of_le_one_right (hv.le.trans hc) ht
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_right time _) hF) hG)
    (mul_le_mul_of_nonneg_left hf hG)) (mul_le_mul_of_nonneg_left hg hF)

/-- Order the two families for the potential, independently of which
of the labels has higher generation. -/
theorem speed_order (motion : ∀ i < b.n, d.Motion v C i) (hne : p ≠ q) :
    (∀ i < b.n, Speeds v C (d.dt i) (d.paths i p) (d.paths i q)) ∨
    (∀ i < b.n, Speeds v C (d.dt i) (d.paths i q) (d.paths i p)) := by
  cases p <;> cases q <;> first
    | exact (hne rfl).elim
    | exact .inl fun i hi => (motion i hi).right
    | exact .inl fun i hi => (motion i hi).left
    | exact .inl fun i hi => (motion i hi).both
    | exact .inr fun i hi => (motion i hi).right
    | exact .inr fun i hi => (motion i hi).left
    | exact .inr fun i hi => (motion i hi).both

theorem Labels.products_either (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (hv : 0 < v) (hc : v ≤ C) (motion : ∀ i < b.n, d.Motion v C i) (hne : p ≠ q)
    (capF : ∀ i ≤ b.n, b.mass (k p) i ≤ F) (capG : ∀ i ≤ b.n, b.mass (k q) i ≤ G)
    {w : ℕ → ℝ × ℝ}
    (inputs : ∀ i < b.n, (w i).1 * (w i).2 ≠ 0 →
      (w i).1 ∈ (t.cut d b k).input i p ∧ (w i).2 ∈ (t.cut d b k).input i q) :
    ∑ i ∈ Finset.range b.n, product (w i) ≤
      (1+C)*F*G + G*b.L (k p) + F*b.L (k q) := by
  rcases speed_order motion hne with sp | sp
  · exact h.products lay a hv hc sp capF capG inputs
  · have hs := h.products (k := k) (w := fun i => (w i).swap) lay a hv hc sp capG capF
      (fun i hi hn => (inputs i hi (by simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm]
        using hn)).symm)
    have eq (z : ℝ × ℝ) : product z.swap = product z := by simp [product, mul_comm]
    simp only [eq] at hs
    linarith only [hs]

/-- Charge an event to just one ordered pair, using the book's tie
break when both fronts have the same generation. -/
def incidentPair (t : Marks) (b : Book) (j : ℕ) (p q : Family) (i : ℕ) : ℝ × ℝ :=
  if t.family (b.event i).hi = p ∧ t.family (b.event i).lo = q ∧ j ≤ b.gen (b.event i).hi
    then ((t.hi i).σ, (t.lo i).σ) else (0,0)

/-- Only family p is restricted. In particular the opposite partner
need not be of high generation. -/
def cutoff (p : Family) (j : ℕ) (r : Family) := if r = p then j else 0

theorem Labels.inputs (h : t.Labels d b) (hi : i < b.n) (hne : p ≠ q)
    (hn : (t.incidentPair b j p q i).1 * (t.incidentPair b j p q i).2 ≠ 0) :
    (t.incidentPair b j p q i).1 ∈ (t.cut d b (cutoff p j)).input i p ∧
    (t.incidentPair b j p q i).2 ∈ (t.cut d b (cutoff p j)).input i q := by
  unfold incidentPair at hn ⊢
  split at hn
  next he =>
    rw [ite_eq_left he]
    exact ⟨(h.high i hi).input he.1 (by simpa [cutoff] using he.2.2),
      (h.low i hi).input he.2.1 (by simp [cutoff, Ne.symm hne])⟩
  next => simp at hn

theorem Labels.pair_bound (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (hv : 0 < v) (hc : v ≤ C) (motion : ∀ i < b.n, d.Motion v C i)
    (cap : ∀ i ≤ b.n, b.mass j i ≤ F) (hne : p ≠ q) :
    ∑ i ∈ Finset.range b.n, product (t.incidentPair b j p q i) ≤
      (1+C)*F*Δ + Δ*b.L j + F*b.L 0 := by
  have high : ∀ i ≤ b.n, b.mass (cutoff p j p) i ≤ F := by simpa [cutoff] using cap
  have partner : ∀ i ≤ b.n, b.mass (cutoff p j q) i ≤ Δ :=
    fun i hi => (Roster.tail_le _ _ _).trans (a.total i hi)
  simpa only [cutoff, ite_true, ite_eq_right (Ne.symm hne)] using
    h.products_either (k := cutoff p j) (w := t.incidentPair b j p q)
      lay a hv hc motion hne high partner (fun i hi => h.inputs hi hne)

/-- The six terms partition the transverse charge exactly, even when
both labels qualify. A same-family interaction contributes zero. -/
theorem Labels.split (h : t.Labels d b) (hi : i < b.n) (j : ℕ) :
    (b.event i).cross b.gen j =
      product (t.incidentPair b j fast contact i) + product (t.incidentPair b j contact fast i) +
      product (t.incidentPair b j fast slow i) + product (t.incidentPair b j slow fast i) +
      product (t.incidentPair b j contact slow i) + product (t.incidentPair b j slow contact i) := by
  by_cases hj : j ≤ b.gen (b.event i).hi
  · cases hp : t.family (b.event i).hi <;> cases hq : t.family (b.event i).lo <;>
      simp [Pair.cross, Pair.charge, Pair.product, h.same i hi, incidentPair, product, hj,
        hp, hq, abs_mul, (h.high i hi).2.2, (h.low i hi).2.2]
  · simp [Pair.cross, Pair.charge, incidentPair, product, hj]

/-- A direct estimate before imposing any smallness or partner loss bound. -/
theorem Labels.six (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (hv : 0 < v) (hc : v ≤ C) (motion : ∀ i < b.n, d.Motion v C i)
    (cap : ∀ i ≤ b.n, b.mass j i ≤ F) :
    ∑ i ∈ Finset.range b.n, (b.event i).cross b.gen j ≤
      6 * ((1+C)*F*Δ + Δ*b.L j + F*b.L 0) := by
  rw [Finset.sum_congr (s₁ := Finset.range b.n) rfl
    (fun i hi => h.split (Finset.mem_range.mp hi) j)]
  simp only [Finset.sum_add_distrib]
  have bound (p q : Family) (hne : p ≠ q) := h.pair_bound lay a hv hc motion cap hne
  linarith only [bound fast contact (by simp), bound contact fast (by simp),
    bound fast slow (by simp), bound slow fast (by simp),
    bound contact slow (by simp), bound slow contact (by simp)]

/-- The crossing field with an independent budget for losses of the
whole roster. No lower speed is needed on empty time intervals. -/
theorem Labels.crossings_of_loss (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (hc : 0 < C) (loss : b.L 0 ≤ 2 * (C * Δ))
    (move : ∀ i < b.n, 0 < d.dt i → ∃ v, 0 < v ∧ d.Motion v C i) :
    ∀ j ≥ 2, ∀ F : ℝ, (∀ i ≤ b.n, b.mass j i ≤ F) →
      ∑ i ∈ Finset.range b.n, (b.event i).cross b.gen j ≤
        6 * ((1 + C) * F * Δ + 2 * Δ * b.L j + 2 * F * (C * Δ)) := by
  obtain ⟨v, hv, hC, motion⟩ := Diagram.Motion.uniform lay le_rfl hc move
  intro j _ F cap
  have hF : 0 ≤ F := (UnitInteractions.mass_nonneg _).trans (cap 0 (Nat.zero_le _))
  have hd := (UnitInteractions.mass_nonneg _).trans (a.total 0 (Nat.zero_le _))
  have hl : 0 ≤ b.L j := Finset.sum_nonneg fun i _ => (b.slice j i).loss_nonneg
  linarith only [h.six lay a hv hC motion cap, mul_le_mul_of_nonneg_left loss hF,
    mul_nonneg hd hl]

/-- The precise `Book.Accounts.crossings` field. The all-generation
partner loss follows from the physical product bound and smallness. -/
theorem Labels.crossings (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (s : Smallness C Δ) (unit : b.products ≤ 32 * C * Δ ^ 2)
    (move : ∀ i < b.n, 0 < d.dt i → ∃ v, 0 < v ∧ d.Motion v C i) :
    ∀ j ≥ 2, ∀ F : ℝ, (∀ i ≤ b.n, b.mass j i ≤ F) →
      ∑ i ∈ Finset.range b.n, (b.event i).cross b.gen j ≤
        6 * ((1 + C) * F * Δ + 2 * Δ * b.L j + 2 * F * (C * Δ)) :=
  h.crossings_of_loss lay a (zero_lt_one.trans_le s.one) (a.partner_loss s unit) move

/-- Assemble the book from the other account fields and a single
labelled diagram. In particular, no account is used to obtain a loss. -/
theorem Labels.accounts (h : t.Labels d b) (lay : d.Layout b.n) (a : Edits b C Δ)
    (s : Smallness C Δ) (unit : b.products ≤ 32 * C * Δ ^ 2)
    (genOne : ∀ f ∈ b.initial, b.gen f = 1)
    (move : ∀ i < b.n, 0 < d.dt i → ∃ v, 0 < v ∧ d.Motion v C i) :
    b.Accounts C Δ :=
  ⟨a.pair, unit, genOne, a.total, a.update, h.crossings lay a s unit move⟩

end Marks
end TransverseGeneration
end PeriodicEuler
end
end
