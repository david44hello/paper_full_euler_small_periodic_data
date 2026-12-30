-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TurnCount

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace PrefixBook

open Finiteness LocalGeneration TransverseGeneration TurnCount
open PrefixLink.CrossingGeometry Filter

set_option autoImplicit false

/-! Lemma 2.5 on finite prefixes, including partial simultaneous groups.
The product estimate uses the same marked rows as the generation estimate,
at cutoff zero. No bound for the number of rows enters either estimate. -/

variable {C Δ ε θ R : ℝ} {b : Book} {d : Diagram} {t : Marks} {tags : ℕ → Tags}
  {l : Limits} {n : ℕ}

/-- A signed local solver edit. Only the generations on the newly allocated
labels are written here. The book may already name all later generations. -/
structure Replacement (b : Book) (i : ℕ) (a : Tags) (e : UnitInteractions.Event)
    (C ε : ℝ) : Prop where
  valid : a.Valid
  binary : Binary e
  solver : ∃ c, 0 ≤ c ∧ 2 * c ≤ C ∧ UnitInteractions.Event.Solver c e
  assigned : ∀ f ∈ Roster.ids (a.spawn ε e), b.gen f = a.assign b.gen ε e f
  rest : ∃ r : Roster, (a.first ∉ Roster.ids r ∧ a.other ∉ Roster.ids r) ∧
    b.live i = magnitudes (a.incoming e) + r ∧
    b.live (i+1) = magnitudes (a.outgoing b.gen ε e) + r

/-- Recover the two edit obligations from the signed rule and the mass cap. -/
theorem edits (h : Tagged d b tags ε θ) (he : 0 < ε) (hd : Δ ≤ 1)
    (cap : ∀ i ≤ b.n, UnitInteractions.mass (Roster.values (b.live i)) ≤ Δ)
    (localEdits : ∀ i < b.n, Replacement b i (tags i) (d.event i) C ε) :
    Edits b C Δ := by
  refine ⟨?_, cap, ?_⟩ <;> intro i hi
  · obtain ⟨_, binary, ⟨c, hc, hC, sol⟩, _, r, _, pre, _⟩ := localEdits i hi
    have live := binary.live sol
    have size := cap i hi.le
    rw [pre, values_add, UnitInteractions.mass_add,
      (tags i).incoming_mass (live.pattern sol)] at size
    rw [h.pair i hi]
    exact (tags i).pair_local b.gen live sol hc hC
      ((le_add_of_nonneg_right (UnitInteractions.mass_nonneg _)).trans size) hd
  · obtain ⟨valid, binary, ⟨_, _, _, sol⟩, gen, r, away, pre, post⟩ := localEdits i hi
    exact Tags.update valid he (binary.live sol) (h.pair i hi) (h.spawn i hi) gen away pre post

private theorem squares_step (a : Edits b C Δ) {i : ℕ} (hi : i < b.n) :
    (b.slice 0 i).squareChange ≤ b.squares 0 (i+1) - b.squares 0 i := by
  obtain ⟨r, _, hin, hout⟩ := (a.update i hi).edit
  have hn := (UnitInteractions.squares_bounds (Roster.tail b.gen 0 (b.spawn i))).1
  have hz : UnitInteractions.squares (Roster.tail b.gen 0 0) = 0 := by
    simp [Roster.tail, Roster.values, UnitInteractions.squares]
  unfold Book.squares Book.slice
  rw [hin, hout]
  cases hs : (b.event i).same <;>
    simp only [Roster.tail_add, Roster.tail_one, Nat.zero_le, Pair.view, Pair.full,
      hs, Bool.false_eq_true, ↓reduceIte, Slice.squareChange, UnitInteractions.squares_add,
      UnitInteractions.squares_front, hz] <;> linarith only [hn]

/-- At cutoff zero the six ordered crossings cost at most
`6 ((1+C) Δ² + 2 Δ L₀)`. Mergers cost at most `Δ² + 2 Δ L₀`.
Absorb the product term in the full loss bound before forming accounts. -/
theorem products (a : Edits b C Δ) (lay : d.Layout b.n) (lab : t.Labels d b)
    (s : Smallness C Δ)
    (move : ∀ i < b.n, 0 < d.dt i → ∃ v, 0 < v ∧ d.Motion v C i) :
    b.products ≤ 32 * C * Δ ^ 2 := by
  obtain ⟨v, hv, hc, motion⟩ :=
    Diagram.Motion.uniform lay le_rfl (zero_lt_one.trans_le s.one) move
  have cap (i : ℕ) (hi : i ≤ b.n) : b.mass 0 i ≤ Δ :=
    (Roster.tail_le _ _ _).trans (a.total i hi)
  have cross := lab.six lay a hv hc motion cap
  have step (i : ℕ) (hi : i ∈ Finset.range b.n) :
      (b.event i).product ≤ (b.event i).cross b.gen 0 +
        (b.squares 0 (i+1) - b.squares 0 i + 2 * Δ * (b.slice 0 i).loss) := by
    have h := Finset.mem_range.mp hi
    have split : (b.event i).product =
        (b.event i).cross b.gen 0 + (b.event i).merge b.gen 0 := by
      cases hs : (b.event i).same <;> simp [Pair.cross, Pair.merge, Pair.charge, hs]
    rw [split]
    exact add_le_add le_rfl (((a.pair i h).merge_le 0).trans
      (add_le_add (squares_step a h) le_rfl))
  have sum := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub,
    ← Finset.mul_sum] at sum
  have start : 0 ≤ b.squares 0 0 := (UnitInteractions.squares_bounds _).1
  have last : b.squares 0 b.n ≤ Δ ^ 2 :=
    (UnitInteractions.squares_bounds _).2.trans
      (pow_le_pow_left₀ (UnitInteractions.mass_nonneg _) (cap _ le_rfl) 2)
  have cost : b.products ≤ (21 + 6 * C) * Δ ^ 2 + 14 * C * Δ * b.products := by
    have loss := mul_le_mul_of_nonneg_left a.full_loss s.nonneg
    simp only [Book.products, Book.L] at loss cross ⊢
    linarith only [sum, cross, start, last, loss]
  have pos : 0 ≤ b.products :=
    Finset.sum_nonneg fun i hi => (a.pair i (Finset.mem_range.mp hi)).nonneg
  have small : 128 * C * Δ ≤ 1 := by linarith only [s.coeff, s.small]
  linarith only [cost, mul_le_mul_of_nonneg_right small pos,
    mul_le_mul_of_nonneg_right s.one (sq_nonneg Δ), sq_nonneg Δ]

/-- The unfiltered prefix. Supply `edits` directly or use `PrefixBook.edits`.
The physical and mixed counts are both read on these rows. -/
structure Raw (b : Book) (C Δ ε θ : ℝ) where
  diagram : Diagram
  marks : Marks
  tags : ℕ → Tags
  tagged : Tagged diagram b tags ε θ
  edits : Edits b C Δ
  layout : diagram.Layout b.n
  labels : marks.Labels diagram b
  one : ∀ f ∈ b.initial, b.gen f = 1
  move : ∀ i < b.n, 0 < diagram.dt i → ∃ v, 0 < v ∧ diagram.Motion v C i
  mixed : ∃ stamp H V v, Mixed diagram b marks stamp H V v C ∧ 0 < v

/-- The only data needed from sampling, shared by all prefixes and thresholds. -/
structure Seed (l : Limits) (C Δ ε : ℝ) (w : Roster) : Prop where
  positive : 0 < ε
  mesh : ∃ J B D, Δ ≤ D ∧ l = Limits.mesh J B D (turns C) ε
  nodup : (w.map Prod.fst).Nodup
  bound : (Roster.ids w).card ≤ l.start

theorem Raw.certificates (h : Raw b C Δ ε θ) (s : Smallness C Δ)
    (z : Seed l C Δ ε (b.live 0)) : b.Accounts C Δ ∧ b.Counting l θ := by
  obtain ⟨J, B, D, hD, rfl⟩ := z.mesh
  obtain ⟨stamp, H, V, v, mix, hv⟩ := h.mixed
  obtain ⟨a, count⟩ := h.tagged.certificates (J := J) (B := B)
    h.edits h.layout h.labels z.nodup z.bound z.positive s
    (products h.edits h.layout h.labels s h.move) h.one h.move mix hv
  refine ⟨a, count.start, count.birth, ?_, count.fresh, count.turns, count.mixed,
    count.mixedTurns⟩
  intro i hi
  exact (count.fan i hi).trans
    (Nat.ceil_mono (add_le_add le_rfl (div_le_div_of_nonneg_right hD z.positive.le)))

variable {F : RiemannSolver} {u : Profile}

theorem eventual_seed (p : Sampling.Plan F u) (C Δ : ℝ) :
    ∀ᶠ k in atTop, Seed (planLimits p Δ C (p.η k)) C Δ (p.η k) (p.initialRoster k (p.η k)) := by
  filter_upwards [p.eventual_initial_count Δ (turns C)] with k bound
  exact ⟨(p.grid k).grid.positive, ⟨_, _, Δ, le_rfl, rfl⟩, p.initial_nodup k _, bound⟩

variable {w : Roster} {r : Run}

/-- All numerical conditions are fixed outside the choice of prefix and tracker. -/
structure Scale (w : Roster) (l : Limits) (C R Δ ε θ : ℝ) : Prop where
  seed : Seed l C Δ ε w
  small : Smallness C Δ
  choice : ∃ j, Choice l C ε θ j
  radius : 0 < R
  size : C * Δ ≤ R / 8
  mesh : C * ε ≤ R / 8

theorem Scale.positive (h : Scale w l C R Δ ε θ) : 0 < θ := by
  obtain ⟨_, q⟩ := h.choice
  exact q.positive

theorem Seed.threshold (z : Seed l C Δ ε w) (s : Smallness C Δ) (hr : 0 < R)
    (hd : C * Δ ≤ R / 8) (hm : C * ε ≤ R / 8) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → Scale w l C R Δ ε θ := by
  obtain ⟨j, θ₀, hp, q⟩ := Finiteness.threshold l (zero_le_one.trans s.one) z.positive
  exact ⟨θ₀, hp, fun θ ht hθ => ⟨z, s, ⟨j, q θ ht hθ⟩, hr, hd, hm⟩⟩

/-- A new path from a physical edit has just its birth entry. At a mixed
edit an old path can acquire one more entry. No estimates on the next
prefix as a whole are required. -/
structure ErrorEdit (b c : Book) (C θ : ℝ) : Prop where
  old : ∀ i < b.n, c.error i = b.error i ∨
    ((c.error i).last = (b.error i).last + 1 ∧
      (∀ k ≤ (b.error i).last, (c.error i).size k = (b.error i).size k) ∧
      (c.error i).size (c.error i).last ≤ 2 * (b.error i).size (b.error i).last)
  birth : c.n = b.n ∨ (c.n = b.n + 1 ∧ (c.error b.n).last = 0 ∧
    (c.error b.n).size 0 ≤
      if θ ≤ (c.event b.n).product then 0 else C * (c.event b.n).product)

private theorem le_peak (p : Finiteness.Path) {k : ℕ} (hk : k ≤ p.last) :
    p.size k ≤ p.peak :=
  Finset.le_sup' p.size (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem ErrorEdit.bound {c : Book} (h : ErrorEdit b c C θ)
    (pos : ∀ i < b.n, 0 ≤ (b.error i).size 0) (hc : 0 ≤ C) (ht : 0 ≤ θ) :
    c.nonphysical ≤ 2 * b.nonphysical + C * θ := by
  have keep (i : ℕ) (hi : i ∈ Finset.range b.n) :
      (c.error i).peak ≤ 2 * (b.error i).peak := by
    have hi' := Finset.mem_range.mp hi
    have hp := (pos i hi').trans (le_peak _ (Nat.zero_le _))
    have twice : (b.error i).peak ≤ 2 * (b.error i).peak := by linarith only [hp]
    rcases h.old i hi' with e | ⟨last, old, grow⟩
    · rw [e]
      exact twice
    refine Finset.sup'_le _ _ fun k hk => ?_
    rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).eq_or_lt with rfl | lt
    · exact grow.trans (mul_le_mul_of_nonneg_left (le_peak _ le_rfl) (by norm_num))
    · rw [last] at lt
      rw [old k (Nat.le_of_lt_succ lt)]
      exact (le_peak _ (Nat.le_of_lt_succ lt)).trans twice
  have total := Finset.sum_le_sum keep
  rw [← Finset.mul_sum] at total
  unfold Book.nonphysical
  rcases h.birth with e | ⟨e, last, birth⟩
  · rw [e]
    exact total.trans (le_add_of_nonneg_right (mul_nonneg hc ht))
  rw [e, Finset.sum_range_succ]
  refine add_le_add total (Finset.sup'_le _ _ fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [last] at hk'
  rw [show k = 0 by omega]
  refine birth.trans ?_
  split
  · exact mul_nonneg hc ht
  · next lt => exact mul_le_mul_of_nonneg_left (le_of_not_ge lt) hc

/-- Data only required while the two provisional bounds hold. -/
structure Evidence (w : Roster) (b : Book) (C Δ ε θ : ℝ) : Prop where
  start : b.live 0 = w
  raw : Nonempty (Raw b C Δ ε θ)
  paths : b.Paths C Δ θ ε
  positive : ∀ i < b.n, 0 ≤ (b.error i).size 0

theorem Evidence.certificates (e : Evidence w b C Δ ε θ) (s : Scale w l C R Δ ε θ) :
    b.Accounts C Δ ∧ b.Counting l θ := by
  obtain ⟨h⟩ := e.raw
  exact h.certificates s.small (e.start.symm ▸ s.seed)

/-- Package the same birth labels for the active nonphysical fronts of
an observed slice. No separate budget for that slice is assumed. -/
def Evidence.extraTraces (e : Evidence w b C Δ ε θ) (s : Scale w l C R Δ ε θ)
    (fronts : List (ℕ × StripHistory.Extra)) (distinct : (fronts.map Prod.fst).Nodup)
    (traced : ∀ z ∈ fronts, z.1 < b.n ∧
      ∃ k ≤ (b.error z.1).last, z.2.size ≤ (b.error z.1).size k) :
    StripHistory.ExtraTraces ε where
  book := b
  limits := l
  C := C
  Δ := Δ
  θ := θ
  j := s.choice.choose
  choice := s.choice.choose_spec
  small := s.small
  path := e.paths
  accounts := (e.certificates s).1
  count := (e.certificates s).2
  positive := e.positive
  labels := fronts
  distinct := distinct
  traced := traced

/-- The history may have arbitrarily long prefixes. The step only looks
at the safety of its source, including between edits of the same group. -/
structure Data (r : Run) (w : Roster) (C R Δ ε θ : ℝ) : Prop where
  initial : r.radius 0 ≤ R / 4
  evidence : ∀ n, r.reached n → r.Safe R ε n → Evidence w (r.book n) C Δ ε θ
  line : ∀ n, r.reached n → r.Safe R ε n →
    r.radius n ≤ r.radius 0 + C * Δ + C * (r.book n).nonphysical
  step : ∀ n, r.reached (n+1) → r.Safe R ε n →
    r.radius (n+1) ≤ r.radius n + C * (Δ + ε) ∧ ErrorEdit (r.book n) (r.book (n+1)) C θ

theorem Data.inputs (h : Data r w C R Δ ε θ) (s : Scale w l C R Δ ε θ) :
    r.Inputs l C R Δ ε θ := by
  refine ⟨h.initial, fun i hi ok => ((h.evidence i hi ok).certificates s).1,
    fun i hi ok => ((h.evidence i hi ok).certificates s).2,
    fun i hi ok => (h.evidence i hi ok).paths, h.line, ?_⟩
  intro i hi ok
  obtain ⟨state, edit⟩ := h.step i hi ok
  exact ⟨state, edit.bound (h.evidence i (r.earlier (Nat.le_succ i) hi) ok).positive
    (zero_le_one.trans s.small.one) s.positive.le⟩

theorem Data.safe (h : Data r w C R Δ ε θ) (s : Scale w l C R Δ ε θ) :
    ∀ i, r.reached i → r.Safe R ε i := by
  obtain ⟨_, q⟩ := s.choice
  exact (h.inputs s).safe s.small q s.radius s.seed.positive s.size s.mesh

theorem Data.conclusion (h : Data r w C R Δ ε θ) (s : Scale w l C R Δ ε θ) :
    r.Conclusion l C R Δ ε θ := by
  obtain ⟨_, q⟩ := s.choice
  exact (h.inputs s).conclusion s.small q s.radius s.seed.positive s.size s.mesh

open FreeFlight

variable {ι α : Type*} [DecidableEq ι] {A : Tracker ι α} {x : α}
  {time : ℝ} {scene : Scene ι} {pending : Finset (ι × ι)}

/-- If the mass and motion hypotheses are already unconditional, termination
works at every positive threshold, without paths or a state bootstrap. -/
theorem through_unit (h : A.Inputs 1) (z : Seed l C Δ ε w) (s : Smallness C Δ)
    (ht : 0 < θ) (read : ∀ {n t x F p}, A.Prefix 1 n t x F p →
      ∃ b : Book, b.n + b.m = n ∧ b.live 0 = w ∧ Nonempty (Raw b C Δ ε θ)) :
    ∃ n ≤ l.allEvents (frontBound l C Δ θ), ∃ x G, A.Finished 1 n x G := by
  apply h.through_unit ht
  intro n t x F p prev
  obtain ⟨b, len, start, ⟨raw⟩⟩ := read prev
  exact ⟨b, len, raw.certificates s (start.symm ▸ z)⟩

/-- One genuine tracker edit. This includes edits during a partially
processed group. Flights alone leave the auxiliary data unchanged. -/
def Replaces (A : Tracker ι α) (n : ℕ) (x y : α) : Prop :=
  ∃ t F s p G, A.Prefix 1 n t x F s ∧ p ∈ s ∧ A.solve t x F p y G ∧
    F.Local G (F.site p.1 0)

/-- Extract a branch of the tracker, retaining the auxiliary state after
each replacement. Different branches of equal length need not agree. -/
private theorem chain (p : A.Prefix 1 n time x scene pending) :
    ∃ f : ℕ → α, f 0 = A.data ∧ f n = x ∧ ∀ i < n, Replaces A i (f i) (f (i+1)) := by
  induction p with
  | start => exact ⟨fun _ => A.data, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | fly _ _ _ _ ih => exact ih
  | @replace n t x y F G s p prev hp rule loc ih =>
    obtain ⟨f, zero, last, steps⟩ := ih
    let g := fun i => if i ≤ n then f i else y
    refine ⟨g, by simp [g, zero], by simp [g], ?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
    · simp only [g, le_refl, ↓reduceIte, Nat.not_succ_le_self, last]
      exact ⟨t, F, s, p, G, prev, hp, rule, loc⟩
    · simpa only [g, lt.le, Nat.succ_le_of_lt lt, ↓reduceIte] using steps i lt

/-- Read the stored book and the running state radius from the auxiliary
data. Neither is changed by translating the scene in a free flight. -/
structure Read (α : Type*) where
  book : α → Book
  radius : α → ℝ

def Read.Safe (v : Read α) (R ε : ℝ) (x : α) :=
  v.radius x ≤ R ∧ (v.book x).nonphysical ≤ 4 * ε

/-- Local checks on reachable configurations. The event counter alone
is structural. All physical estimates may use the provisional bounds. -/
structure Ledger (A : Tracker ι α) (v : Read α) (w : Roster) (C R Δ ε θ : ℝ) : Prop where
  empty : (v.book A.data).n + (v.book A.data).m = 0
  initial : v.radius A.data ≤ R / 4
  prefixData : ∀ {n t x F p}, A.Prefix 1 n t x F p → v.Safe R ε x →
    Evidence w (v.book x) C Δ ε θ ∧
    v.radius x ≤ v.radius A.data + C * Δ + C * (v.book x).nonphysical
  step : ∀ {n x y}, Replaces A n x y →
    (v.book y).n + (v.book y).m = (v.book x).n + (v.book x).m + 1 ∧
    (v.Safe R ε x → v.radius y ≤ v.radius x + C * (Δ + ε) ∧
      ErrorEdit (v.book x) (v.book y) C θ)

variable {v : Read α}

namespace Ledger

theorem length (h : Ledger A v w C R Δ ε θ) (p : A.Prefix 1 n time x scene pending) :
    (v.book x).n + (v.book x).m = n := by
  induction p with
  | start => exact h.empty
  | fly _ _ _ _ ih => exact ih
  | @replace n t x y F G s p prev hp rule loc ih =>
    have step : Replaces A n x y := ⟨t, F, s, p, G, prev, hp, rule, loc⟩
    exact (h.step step).1.trans (congrArg Nat.succ ih)

/-- Realize just the ancestry of this prefix as a run. Reaching the
horizon and a bound on the length are both conclusions downstream. -/
theorem run (h : Ledger A v w C R Δ ε θ) (p : A.Prefix 1 n time x scene pending) :
    ∃ r : Run, r.reached n ∧ r.book n = v.book x ∧ r.radius n = v.radius x ∧
      Data r w C R Δ ε θ := by
  obtain ⟨f, zero, last, steps⟩ := chain p
  have reached (i : ℕ) (hi : i ≤ n) : ∃ t F s, A.Prefix 1 i t (f i) F s := by
    rcases hi.eq_or_lt with rfl | lt
    · rw [last]
      exact ⟨_, _, _, p⟩
    · obtain ⟨t, F, s, _, _, prev, _⟩ := steps i lt
      exact ⟨t, F, s, prev⟩
  let r : Run := {
    reached := fun i => i ≤ n
    zero := Nat.zero_le n
    earlier := fun hi hn => hi.trans hn
    book := fun i => v.book (f i)
    length := by
      intro i hi
      obtain ⟨_, _, _, prev⟩ := reached i hi
      exact h.length prev
    radius := fun i => v.radius (f i) }
  refine ⟨r, le_rfl, congrArg v.book last, congrArg v.radius last, ?_⟩
  have init : r.radius 0 = v.radius A.data := congrArg v.radius zero
  refine ⟨init.trans_le h.initial, ?_, ?_, ?_⟩
  · intro i hi ok
    obtain ⟨_, _, _, prev⟩ := reached i hi
    exact (h.prefixData prev ok).1
  · intro i hi ok
    obtain ⟨_, _, _, prev⟩ := reached i hi
    rw [init]
    exact (h.prefixData prev ok).2
  · intro i hi ok
    exact (h.step (steps i hi)).2 ok

theorem safe (h : Ledger A v w C R Δ ε θ) (s : Scale w l C R Δ ε θ)
    (p : A.Prefix 1 n time x scene pending) : v.Safe R ε x := by
  obtain ⟨r, hn, book, radius, data⟩ := h.run p
  have ok := data.safe s n hn
  rw [Run.Safe, book, radius] at ok
  exact ok

theorem evidence (h : Ledger A v w C R Δ ε θ) (s : Scale w l C R Δ ε θ)
    (p : A.Prefix 1 n time x scene pending) : Evidence w (v.book x) C Δ ε θ :=
  (h.prefixData p (h.safe s p)).1

/-- The threshold is independent of the execution and of the order
chosen for simultaneous edits. -/
theorem finish (h : Ledger A v w C R Δ ε θ) (s : Scale w l C R Δ ε θ) (a : A.Inputs 1) :
    ∃ n ≤ l.allEvents (frontBound l C Δ θ), ∃ x G, A.Finished 1 n x G := by
  apply through_unit a s.seed s.small s.positive
  intro n t x F q p
  have e := h.evidence s p
  exact ⟨v.book x, h.length p, e.start, e.raw⟩

end Ledger

/-- Checks needed for progress only inside the controlled region. -/
structure Ready (A : Tracker ι α) (v : Read α) (R ε : ℝ) : Prop where
  positive : 0 < A.ε
  separated : ∀ {n t x F}, A.Prefix 1 n t x F ∅ → v.Safe R ε x → t < 1 →
    ((A.launch x F).restrict ((A.launch x F).rigid A.c)).Separated
  localSolver : ∀ {n t x F s}, A.Prefix 1 n t x F s → v.Safe R ε x →
    ∀ p ∈ s, F.Incoming p → ∃ y G, A.solve t x F p y G ∧ F.Local G (F.site p.1 0)

theorem Ready.of_inputs (a : A.Inputs 1) : Ready A v R ε :=
  ⟨a.positive, fun p _ => a.separated p, fun p _ => a.localSolver p⟩

theorem Ledger.inputs (h : Ledger A v w C R Δ ε θ) (s : Scale w l C R Δ ε θ)
    (a : Ready A v R ε) : A.Inputs 1 :=
  ⟨a.positive, fun p => a.separated p (h.safe s p),
    fun p => a.localSolver p (h.safe s p)⟩

/-- Bounds for the specific book carried by the tracker at this prefix. -/
structure Bounds (b : Book) (l : Limits) (C Δ ε θ : ℝ) : Prop where
  accounts : b.Accounts C Δ
  counting : b.Counting l θ
  fronts : b.fronts.card ≤ frontBound l C Δ θ
  events : b.n + b.m ≤ l.allEvents (frontBound l C Δ θ)
  rarefactions : ∀ f ∈ b.rare, (b.fan f).peak ≤ 2 * ε
  errors : b.nonphysical ≤ ε / 2
  generations : ∀ j, b.X (j+1) ≤ (1 / 2 : ℝ) ^ (j+1)

theorem Evidence.bounds (e : Evidence w b C Δ ε θ) (s : Scale w l C R Δ ε θ) :
    Bounds b l C Δ ε θ := by
  obtain ⟨a, c⟩ := e.certificates s
  obtain ⟨_, q⟩ := s.choice
  exact ⟨a, c, c.all_fronts a q.positive, c.all_events a q.positive,
    e.paths.rarefactions s.small s.seed.positive.le,
    Book.nonphysical_budget e.paths a c s.small q, a.geometric s.small⟩

structure Result (A : Tracker ι α) (v : Read α) (l : Limits) (C R Δ ε θ : ℝ) : Prop where
  prefixes : ∀ {n t x F p}, A.Prefix 1 n t x F p →
    (v.book x).n + (v.book x).m = n ∧ v.Safe R ε x ∧ Bounds (v.book x) l C Δ ε θ
  finished : ∃ n ≤ l.allEvents (frontBound l C Δ θ), ∃ x G, A.Finished 1 n x G

theorem Ledger.conclusion (h : Ledger A v w C R Δ ε θ) (s : Scale w l C R Δ ε θ)
    (a : Ready A v R ε) : Result A v l C R Δ ε θ :=
  ⟨fun p => ⟨h.length p, h.safe s p, (h.evidence s p).bounds s⟩,
    h.finish s (h.inputs s a)⟩

/-- Allow a smaller physical mass cap while retaining the mesh and
threshold chosen for the upper cap. -/
theorem Scale.shrink {D : ℝ} (s : Scale w l C R D ε θ) (hd : 0 ≤ Δ) (le : Δ ≤ D) :
    Scale w l C R Δ ε θ := by
  obtain ⟨J, B, d, hd', eq⟩ := s.seed.mesh
  exact ⟨⟨s.seed.positive, ⟨J, B, d, le.trans hd', eq⟩, s.seed.nodup, s.seed.bound⟩,
    ⟨s.small.one, hd, le.trans s.small.le_one,
      (mul_le_mul_of_nonneg_left le (by positivity)).trans s.small.small⟩,
    s.choice, s.radius, (mul_le_mul_of_nonneg_left le (zero_le_one.trans s.small.one)).trans
      s.size, s.mesh⟩

/-- The actual sampled mesh eventually meets both numerical restrictions.
Choose one threshold before choosing a prefix, a tracker, or a smaller cap. -/
theorem eventual_threshold (p : Sampling.Plan F u) (s : Smallness C Δ)
    (hr : 0 < R) (hd : C * Δ ≤ R / 8) :
    ∀ᶠ k in atTop, ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      Scale (p.initialRoster k (p.η k)) (planLimits p Δ C (p.η k)) C R Δ (p.η k) θ := by
  have room : C * 0 < R / 8 := by rw [mul_zero]; positivity
  filter_upwards [eventual_seed p C Δ, (p.vanish.const_mul C).eventually (gt_mem_nhds room)]
    with k z hm
  exact z.threshold s hr hd hm.le

/-- Lemma 2.5 with the roster of the sampling plan. The same choice works
for abstract runs and for every branch of a tracker with local progress.
The threshold may depend on the mesh accuracy but is uniform in the
smaller mass cap, the number of events and the order of simultaneous edits. -/
theorem sampled (p : Sampling.Plan F u) (hc : 1 ≤ C) (hr : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∃ θ₀ : ℝ, 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ D →
      let ε := p.η k
      let w := p.initialRoster k ε
      let l := planLimits p D C ε
      Scale w l C R Δ ε θ ∧
      (∀ r : Run, Data r w C R Δ ε θ → r.Conclusion l C R Δ ε θ) ∧
      ∀ {ι α : Type*} [DecidableEq ι] (A : Tracker ι α) (v : Read α),
        Ledger A v w C R Δ ε θ → Ready A v R ε → Result A v l C R Δ ε θ := by
  have pos := zero_lt_one.trans_le hc
  let D := min 1 (min (1 / (128 * C ^ 2)) (R / 8 / C))
  have hp : 0 < D := by unfold D; positivity
  have ⟨one, tiny, room⟩ : D ≤ 1 ∧ D ≤ 1 / (128 * C ^ 2) ∧ D ≤ R / 8 / C := by
    simp only [← le_min_iff]
    exact le_rfl
  have s : Smallness C D :=
    ⟨hc, hp.le, one, by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp tiny⟩
  have size : C * D ≤ R / 8 := by rw [mul_comm]; exact (le_div_iff₀ pos).mp room
  refine ⟨D, hp, ?_⟩
  filter_upwards [eventual_threshold p s hr size] with k bound
  obtain ⟨θ₀, positive, choices⟩ := bound
  refine ⟨θ₀, positive, ?_⟩
  intro θ ht hθ Δ hd le
  have scale := (choices θ ht hθ).shrink hd le
  exact ⟨scale, fun _ h => h.conclusion scale, fun _ _ h => h.conclusion scale⟩

end PrefixBook
end PeriodicEuler
end
end
