-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LiveTransit
public import PeriodicEuler.CutGrid
public import PeriodicEuler.SlabAffine
public import PeriodicEuler.AffineCell

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PeriodicEuler

open PrefixLink.CrossingGeometry

set_option autoImplicit false

variable {d : Diagram} {n : ℕ} {s b : ℝ} {E : Set ℝ}

namespace Width.LiveTransit.Clock

/-! Subdivide each flight separately. A vertex records the stage on
departure and the absolute time. Stage n+1 marks just the final cut. -/

private structure Piece (d : Diagram) (n : ℕ) (s : ℝ) (E : Set ℝ)
    (p q : ℕ × ℝ) : Prop where
  valid : p.1 ≤ n
  start : s + d.time p.1 ≤ p.2
  ordered : p.2 ≤ q.2
  finish : q.2 ≤ s + d.time p.1 + PassageCap.span d n p.1
  clear : ∀ t ∈ Ioo p.2 q.2, t ∉ E
  step : (q.1 = p.1 ∧ q.2 ∈ E) ∨
    (q.1 = p.1 + 1 ∧ (p.1 < n → q.2 = s + d.time (p.1+1)))

/-- Each flight contributes at least one cell, even between edits at
the same time. Only its last cell advances the stage. -/
private theorem flight (fin : E.Finite) {j : ℕ} (hj : j ≤ n) {z : ℝ}
    (lo : s + d.time j ≤ z)
    (hi : z ≤ s + d.time j + PassageCap.span d n j)
    (edit : j < n → z = s + d.time (j+1)) :
    Relation.ReflTransGen (Piece d n s E) (j, s + d.time j) (j+1, z) := by
  rcases lo.eq_or_lt with eq | lt
  · refine .single ⟨hj, le_rfl, lo, hi, ?_, .inr ⟨rfl, edit⟩⟩
    intro t ht
    exact ((ht.1.trans ht.2).ne eq).elim
  obtain ⟨g, strict, clear, hit⟩ := Grid.refine lt fin
  have pos : 0 < g.size := by
    by_contra! h
    exact lt.ne (g.first.symm.trans ((congrArg g.cut (Nat.eq_zero_of_le_zero h).symm).trans g.last))
  have path (i : ℕ) (h : i ≤ g.size) :
      Relation.ReflTransGen (Piece d n s E) (j, s + d.time j)
        (if i < g.size then j else j+1, g.cut i) := by
    induction i with
    | zero =>
      rw [ite_eq_left pos, g.first]
    | succ i ih =>
      have h' : i < g.size := h
      have prev := ih h'.le
      rw [ite_eq_left h'] at prev
      refine prev.tail ⟨hj, g.first.ge.trans (g.mono (Nat.zero_le i)), (strict i h').le,
        (g.mono h).trans (g.last.le.trans hi), clear i h', ?_⟩
      by_cases next : i+1 < g.size
      · rw [ite_eq_left next]
        exact .inl ⟨rfl, hit (i+1) next (Nat.succ_ne_zero i)⟩
      · rw [ite_eq_right next]
        exact .inr ⟨rfl, fun hj' =>
          (congrArg g.cut (le_antisymm h (not_lt.mp next))).trans (g.last.trans (edit hj'))⟩
  simpa only [lt_self_iff_false, ite_false, g.last] using path g.size le_rfl

/-- Index a finite chain, extending it constantly after the last vertex. -/
private theorem enumerate {α : Type*} {R : α → α → Prop} {p q : α}
    (h : Relation.ReflTransGen R p q) :
    ∃ k : ℕ, ∃ f : ℕ → α, f 0 = p ∧ (∀ i, k ≤ i → f i = q) ∧
      ∀ i < k, R (f i) (f (i+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => p, rfl, fun _ _ => rfl, fun _ hi => by omega⟩
  | @tail a b _ step ih =>
    obtain ⟨k, f, first, last, edges⟩ := ih
    refine ⟨k+1, fun i => if i ≤ k then f i else b, by simpa using first, ?_, ?_⟩
    · intro i hi
      exact ite_eq_right (not_le.mpr hi)
    · intro i hi
      simp only [ite_eq_left (Nat.le_of_lt_succ hi)]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | lt
      · subst i
        rw [ite_eq_right (Nat.not_succ_le_self k), last k le_rfl]
        exact step
      · rw [ite_eq_left (show i + 1 ≤ k from lt)]
        exact edges i lt

/-- The interior cuts come from prescribed breakpoints or actual edits.
The terminal flight stops at b, possibly before the end of the unit interval. -/
theorem refine_with_cuts (lay : d.Layout n) (short : b ≤ s + 1)
    (last : d.time n < b - s) (fin : E.Finite) :
    ∃ g : Grid s b, Nonempty (Clock d n g) ∧
      (∀ i < g.size, ∀ t ∈ g.cell i, t ∉ E) ∧
      (∀ i < g.size, i ≠ 0 → g.cut i ∈ E ∨ ∃ j < n, g.cut i = s + d.time (j+1)) := by
  have pre (j : ℕ) (hj : j ≤ n) :
      Relation.ReflTransGen (Piece d n s E) (0,s) (j, s + d.time j) := by
    induction j with
    | zero =>
      rw [lay.zero, add_zero]
    | succ j ih =>
      have lt : j < n := hj
      refine (ih lt.le).trans (flight fin lt.le (add_le_add_right (lay.forward j lt) s) ?_ (fun _ => rfl))
      rw [PassageCap.span, ite_eq_right lt.ne, Diagram.dt]
      linarith
  have post : Relation.ReflTransGen (Piece d n s E) (n, s + d.time n) (n+1, b) := by
    refine flight fin le_rfl (by linarith) ?_ (fun h => (lt_irrefl n h).elim)
    rw [PassageCap.span, ite_eq_left rfl]
    linarith
  obtain ⟨k, f, first, stop, edge⟩ := enumerate ((pre n le_rfl).trans post)
  let g : Grid s b :=
    { size := k
      cut := fun i => (f i).2
      mono := monotone_nat_of_le_succ fun i => by
        rcases lt_or_ge i k with hi | hi
        · exact (edge i hi).ordered
        · rw [stop i hi, stop (i+1) (by omega)]
      first := congrArg Prod.snd first
      last := congrArg Prod.snd (stop k le_rfl) }
  let c : Clock d n g :=
    { stage := fun i => (f i).1
      first := congrArg Prod.fst first
      valid := fun i hi => (edge i hi).valid
      start := fun i hi => (edge i hi).start
      finish := fun i hi => (edge i hi).finish
      step := fun i hi => (edge i (Nat.lt_of_succ_lt hi)).step.imp And.left And.left
      terminal := fun _ _ _ => by linarith only [last, short] }
  refine ⟨g, ⟨c⟩, fun i hi => (edge i hi).clear, ?_⟩
  rintro (_ | i) hi ne
  · exact (ne rfl).elim
  rcases (edge i (Nat.lt_of_succ_lt hi)).step with h | ⟨eq, edit⟩
  · exact .inl h.2
  have lt : (f i).1 < n := eq.ge.trans (edge (i+1) hi).valid
  exact .inr ⟨_, lt, edit lt⟩

/-- Refine the physical event clock by any finite set of additional times. -/
theorem refine (lay : d.Layout n) (_lt : s < b) (short : b ≤ s + 1)
    (last : d.time n < b - s) (fin : E.Finite) :
    ∃ g : Grid s b, Nonempty (Clock d n g) ∧ (∀ i < g.size, ∀ t ∈ g.cell i, t ∉ E) := by
  obtain ⟨g, clock, clear, _⟩ := refine_with_cuts lay short last fin
  exact ⟨g, clock, clear⟩

/-- Every edit occurs at a stage change. In particular simultaneous edits
have different cut indices, since the departing stages are different. -/
theorem edit_cut {g : Grid s b} (c : Clock d n g) (lay : d.Layout n)
    (last : d.time n < b - s) {j : ℕ} (hj : j < n) :
    ∃ i, i+1 < g.size ∧ c.stage i = j ∧ c.stage (i+1) = j+1 ∧
      g.cut (i+1) = s + d.time (j+1) := by
  have some_later : ∃ k < g.size, j < c.stage k := by
    have pos : s < b := by linarith only [last, lay.time_le (Nat.zero_le n) le_rfl, lay.zero]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show g.size ≠ 0 from fun h =>
      pos.ne (g.first.symm.trans ((congrArg g.cut h.symm).trans g.last)))
    have lt : k < g.size := hk.ge
    refine ⟨k, lt, ?_⟩
    by_contra! le
    have hkn := le.trans_lt hj
    have end_le := c.finish k lt
    rw [← show g.size = k+1 from hk, g.last, PassageCap.span, ite_eq_right hkn.ne, Diagram.dt] at end_le
    linarith only [end_le, lay.time_le hkn le_rfl, last]
  obtain ⟨k, hk, h⟩ := some_later
  induction k with
  | zero => rw [c.first] at h; omega
  | succ i ih =>
    have hi := Nat.lt_of_succ_lt hk
    by_cases prev : j < c.stage i
    · exact ih hi prev
    have step := c.step i hk
    have left : c.stage i = j := by omega
    have right : c.stage (i+1) = j+1 := by omega
    refine ⟨i, hk, left, right, le_antisymm ?_ ?_⟩
    · have end_le := c.finish i hi
      rw [left, PassageCap.span, ite_eq_right hj.ne, Diagram.dt] at end_le
      linarith only [end_le]
    · simpa only [right] using c.start (i+1) hk

end Width.LiveTransit.Clock

namespace PeriodicLift

open Backward
open Width.LiveTransit (Clock)

/-- A finite set suffices for affineness on every closed subinterval
whose interior misses the set. -/
theorem affine_breakpoints (ds : List Slab) (dur : elapsed ds = b - s) (a x : ℝ) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ u v : ℝ, s ≤ u → u < v → v ≤ b →
      (∀ t ∈ Ioo u v, t ∉ F) →
      ∃ c w : ℝ, EqOn (fun t => curve ds a b t x) (fun t => c + w * t) (Icc u v) := by
  let good (t : ℝ) := t ∈ Ioo s b →
    ∃ c w : ℝ, (fun r => curve ds a b r x) =ᶠ[𝓝 t] fun r => c + w * r
  have h : ∀ᶠ t in cofinite, good t := by
    simpa only [good, dur, sub_sub_cancel] using polygonal ds a b x
  refine ⟨{t | good t}ᶜ, h, ?_⟩
  intro u v lo lt hi clear
  apply Width.affine_on_cell lt (curve_lip ds a b x).continuous.continuousOn
  intro t ht
  have ok : good t := not_not.mp (clear t ht)
  exact ok ⟨lo.trans_lt ht.1, ht.2.trans_le hi⟩

/-- Both boundary curves are affine up to the ends of each positive
cell of a single physical clock. Further prescribed times are allowed. -/
theorem refine_avoiding (lay : d.Layout n) (lt : s < b) (short : b ≤ s + 1)
    (last : d.time n < b - s) (ds : List Slab) (dur : elapsed ds = b - s)
    (a x y : ℝ) (fin : E.Finite) :
    ∃ g : Width.Grid s b, Nonempty (Clock d n g) ∧
      (∀ i < g.size, ∀ t ∈ g.cell i, t ∉ E) ∧
      ∀ i < g.size, g.cut i < g.cut (i+1) →
        (∃ c w : ℝ, EqOn (fun t => curve ds a b t x) (fun t => c + w * t)
          (Icc (g.cut i) (g.cut (i+1)))) ∧
        (∃ c w : ℝ, EqOn (fun t => curve ds a b t y) (fun t => c + w * t)
          (Icc (g.cut i) (g.cut (i+1)))) := by
  obtain ⟨X, fx, hx⟩ := affine_breakpoints ds dur a x
  obtain ⟨Y, fy, hy⟩ := affine_breakpoints ds dur a y
  obtain ⟨g, clock, clear⟩ := Clock.refine lay lt short last (fin.union (fx.union fy))
  refine ⟨g, clock, fun i hi t ht he => clear i hi t ht (.inl he), ?_⟩
  intro i hi pos
  have lo := g.first.ge.trans (g.mono (Nat.zero_le i))
  have up := (g.mono hi).trans g.last.le
  exact ⟨hx _ _ lo pos up (fun t ht he => clear i hi t ht (.inr (.inl he))),
    hy _ _ lo pos up (fun t ht he => clear i hi t ht (.inr (.inr he)))⟩

/-- A clock adapted to the two endpoints of a strip on a common list of slabs. -/
theorem refine (lay : d.Layout n) (lt : s < b) (short : b ≤ s + 1)
    (last : d.time n < b - s) (ds : List Slab) (dur : elapsed ds = b - s) (a x y : ℝ) :
    ∃ g : Width.Grid s b, Nonempty (Clock d n g) ∧
      ∀ i < g.size, g.cut i < g.cut (i+1) →
        (∃ c w : ℝ, EqOn (fun t => curve ds a b t x) (fun t => c + w * t)
          (Icc (g.cut i) (g.cut (i+1)))) ∧
        (∃ c w : ℝ, EqOn (fun t => curve ds a b t y) (fun t => c + w * t)
          (Icc (g.cut i) (g.cut (i+1)))) := by
  obtain ⟨g, clock, _, affine⟩ := refine_avoiding lay lt short last ds dur a x y finite_empty
  exact ⟨g, clock, affine⟩

end PeriodicLift

end PeriodicEuler
end
end
