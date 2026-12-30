-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Width

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace Width

set_option autoImplicit false

/-! The crossing part of the width lemma. Work on the covering line, with
the orientation in which the left boundary advances. A row records the
two positions of each front during a free flight. Group the incident
fronts by position at each edit to allow arbitrary splits and mergers. -/

namespace TransitRows

open scoped Classical

variable {s b v d : ℝ} {g : Grid s b} {ι : Type*}

/-- Only the boundary displacements between adjacent cuts are used. -/
structure Strip (g : Grid s b) (v d : ℝ) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  speed : 0 < v
  advance : ∀ i < g.size, v * (g.cut (i+1) - g.cut i) ≤ left (g.cut (i+1)) - left (g.cut i)
  forward : ∀ i < g.size, right (g.cut i) ≤ right (g.cut (i+1))
  width : ∀ i ≤ g.size, right (g.cut i) - left (g.cut i) ∈ Icc 0 d

namespace Strip

variable (P : Strip g v d)

def L (i : ℕ) := P.left (g.cut i)
def R (i : ℕ) := P.right (g.cut i)

theorem ordered {i : ℕ} (hi : i ≤ g.size) : P.L i ≤ P.R i :=
  sub_nonneg.mp (P.width i hi).1

include P in
theorem nonneg : 0 ≤ d := (P.width 0 (Nat.zero_le _)).1.trans (P.width 0 (Nat.zero_le _)).2

theorem left_le {i j : ℕ} (h : i ≤ j) (hj : j ≤ g.size) : P.L i ≤ P.L j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (sub_nonneg.mp
      ((mul_nonneg P.speed.le (sub_nonneg.mpr (g.step k))).trans (P.advance k hj)))

theorem right_le {i j : ℕ} (h : i ≤ j) (hj : j ≤ g.size) : P.R i ≤ P.R j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (P.forward k hj)

/-- For strips of initial length at most one, bound the sweep from the
upper speed of the right edge. Only displacements on the grid enter. -/
theorem sweep_lt {C : ℝ} {M : ℕ} (h0 : P.R 0 - P.L 0 ≤ 1)
    (hr : ∀ i < g.size, P.R (i+1) - P.R i ≤ C * (g.cut (i+1) - g.cut i))
    (hm : 1 + C * (b - s) < M) : P.R g.size - P.L 0 < M := by
  have h := Finset.sum_le_sum (s := Finset.range g.size)
    fun i hi => hr i (Finset.mem_range.mp hi)
  rw [Finset.sum_range_sub, ← Finset.mul_sum, Finset.sum_range_sub, g.first, g.last] at h
  linarith only [h, h0, hm]

/-- Use the supremum supplied for the run and the lower spatial width bound. -/
def of_width {D : ℝ → ℝ} (left right : ℝ → ℝ) (hv : 0 < v)
    (hL : ∀ i < g.size, v * (g.cut (i+1) - g.cut i) ≤ left (g.cut (i+1)) - left (g.cut i))
    (hR : ∀ i < g.size, right (g.cut i) ≤ right (g.cut (i+1)))
    (hw : ∀ t ∈ Icc s b, right t - left t ∈ Icc 0 (D t))
    (hsup : IsLUB (D '' Icc s b) d) : Strip g v d where
  left := left
  right := right
  speed := hv
  advance := hL
  forward := hR
  width i hi := by
    have h : g.cut i ∈ Icc s b := ⟨g.first.ge.trans (g.mono (Nat.zero_le i)),
      (g.mono hi).trans g.last.le⟩
    exact ⟨(hw _ h).1, (hw _ h).2.trans (hsup.1 ⟨_, h, rfl⟩)⟩

end Strip

/-- Individual strengths may be unsigned wave sizes or stationary label caps. -/
structure Row (ι : Type*) where
  roster : Finset ι
  amp : ι → ℝ
  start : ι → ℝ
  stop : ι → ℝ
  nonneg : ∀ a ∈ roster, 0 ≤ amp a

variable {P : Strip g v d}

namespace Row

variable (r : Row ι)

def total := ∑ a ∈ r.roster, r.amp a

def moment (x : ι → ℝ) (l : ℝ) := ∑ a ∈ r.roster, (x a - l) * r.amp a

/-- The last condition handles zero-duration edits. On a positive flight
the speed gap is tested by a displacement inequality for each front. -/
structure Fits (P : Strip g v d) (i : ℕ) : Prop where
  start : ∀ a ∈ r.roster, r.start a ∈ Icc (P.L i) (P.R i)
  stop : ∀ a ∈ r.roster, r.stop a ∈ Icc (P.L (i+1)) (P.R (i+1))
  gap : ∀ a ∈ r.roster,
    v * (g.cut (i+1) - g.cut i) ≤ P.L (i+1) - P.L i - (r.stop a - r.start a)
  instant : g.cut i = g.cut (i+1) → ∀ a ∈ r.roster, r.stop a = r.start a

variable {r} {i : ℕ}

/-- In particular every left-moving or fixed front has the required gap. -/
theorem fits_of_nonincreasing (hi : i < g.size)
    (hs : ∀ a ∈ r.roster, r.start a ≤ P.R i)
    (he : ∀ a ∈ r.roster, P.L (i+1) ≤ r.stop a)
    (hm : ∀ a ∈ r.roster, r.stop a ≤ r.start a)
    (hz : g.cut i = g.cut (i+1) → ∀ a ∈ r.roster, r.stop a = r.start a) :
    r.Fits P i where
  start a ha := ⟨(P.left_le (Nat.le_succ i) hi).trans ((he a ha).trans (hm a ha)), hs a ha⟩
  stop a ha := ⟨he a ha, (hm a ha).trans ((hs a ha).trans (P.forward i hi))⟩
  gap a ha := (P.advance i hi).trans (by unfold Strip.L; linarith only [hm a ha])
  instant := hz

theorem Fits.drop (h : r.Fits P i) :
    v * r.total * (g.cut (i+1) - g.cut i) ≤
      r.moment r.start (P.L i) - r.moment r.stop (P.L (i+1)) := by
  rw [total, Finset.mul_sum, Finset.sum_mul, moment, moment, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  linarith only [mul_le_mul_of_nonneg_right (h.gap a ha) (r.nonneg a ha)]

variable (r P i)

/-- Interpolate the two moments. This is the moment of the linearly
interpolated relative positions with the row strengths held fixed. -/
def slope := (r.moment r.stop (P.L (i+1)) - r.moment r.start (P.L i)) /
    (g.cut (i+1) - g.cut i)

def Z (t : ℝ) := r.moment r.start (P.L i) + (t - g.cut i) * r.slope P i

theorem hasDerivAt (t : ℝ) : HasDerivAt (r.Z P i) (r.slope P i) t := by
  have h := (((hasDerivAt_id' t).sub_const (g.cut i)).mul_const
    (r.slope P i)).const_add (r.moment r.start (P.L i))
  rw [one_mul] at h
  exact h

variable {r P i}

theorem Fits.finish (h : r.Fits P i) :
    r.Z P i (g.cut (i+1)) = r.moment r.stop (P.L (i+1)) := by
  rcases (g.step i).eq_or_lt with he | hl
  · simp only [Z, ← he, sub_self, zero_mul, add_zero, moment, Strip.L]
    exact Finset.sum_congr rfl fun a ha => by rw [h.instant he a ha, he]
  · rw [Z, slope, mul_div_cancel₀ _ (sub_pos.mpr hl).ne']
    ring

end Row

/-- The first cut has no incoming fronts. -/
def previous (rows : ℕ → Row ι) : ℕ → Row ι
  | 0 => ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0, by simp⟩
  | i+1 => rows i

/-- Convert a finite set of row traces into a transit. Below the two
kinds of rows have separate geometric proofs of the cut inequality. -/
def Row.toTransit (P : Strip g v d) (rows : ℕ → Row ι) (charge : ℕ → ℝ)
    {f : ℝ → ℝ} (hfit : ∀ i < g.size, (rows i).Fits P i)
    (hobs : ∀ i < g.size, ∀ t ∈ g.cell i, f t ≤ (rows i).total)
    (hcut : ∀ i < g.size,
      (rows i).moment (rows i).start (P.L i) -
        (previous rows i).moment (previous rows i).stop (P.L i) ≤ d * charge i) :
    Transit g f v d where
  Z i := (rows i).Z P i
  trace i := (previous rows i).moment (previous rows i).stop (P.L i)
  charge := charge
  initial := by simp [previous, Row.moment]
  final := by
    generalize hn : g.size = n
    cases n with
    | zero => simp [previous, Row.moment]
    | succ j =>
      have hj : j < g.size := hn.symm.le
      exact Finset.sum_nonneg fun a ha =>
        mul_nonneg (sub_nonneg.mpr ((hfit j hj).stop a ha).1) ((rows j).nonneg a ha)
  jump i hi := by simpa only [Row.Z, sub_self, zero_mul, add_zero] using hcut i hi
  incoming i hi := (hfit i hi).finish
  continuous i _ t _ := ((rows i).hasDerivAt P i t).continuousAt.continuousWithinAt
  diff i _ t _ := ((rows i).hasDerivAt P i t).differentiableAt
  integrable i _ := by
    have e : deriv ((rows i).Z P i) = fun _ => (rows i).slope P i :=
      funext fun t => ((rows i).hasDerivAt P i t).deriv
    rw [e]
    exact intervalIntegrable_const
  decay i hi t ht := by
    rw [((rows i).hasDerivAt P i t).deriv, Row.slope, ← neg_div, neg_sub]
    exact (mul_le_mul_of_nonneg_left (hobs i hi t ht) P.speed.le).trans
      ((le_div_iff₀ (sub_pos.mpr (ht.1.trans ht.2))).mpr (hfit i hi).drop)


namespace Row

variable (r : Row ι)

/-- Total unsigned strength at one site, including all pieces of a fan. -/
def atSite (x : ι → ℝ) (y : ℝ) := ∑ a ∈ r.roster with x a = y, r.amp a

theorem atSite_nonneg (x : ι → ℝ) (y : ℝ) : 0 ≤ r.atSite x y :=
  Finset.sum_nonneg fun a ha => r.nonneg a (Finset.mem_filter.mp ha).1

theorem by_site {S : Finset ℝ} {x : ι → ℝ} (l : ℝ) (h : ∀ a ∈ r.roster, x a ∈ S) :
    r.moment x l = ∑ y ∈ S, (y - l) * r.atSite x y := by
  unfold moment
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [atSite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

end Row

/-- The exterior row supplies only incoming fronts at the right boundary.
This counts incoming strength even when the crossing is an interaction. -/
structure Moving (P : Strip g v d) (ι : Type*) where
  row : ℕ → Row ι
  fits : ∀ i < g.size, (row i).Fits P i
  outside : ℕ → Row ι

namespace Moving

variable (m : Moving P ι) {Vz : ℝ → ℝ}

def Reads (Vz : ℝ → ℝ) := ∀ i < g.size, ∀ t ∈ g.cell i, Vz t = (m.row i).total

theorem integrable (h : m.Reads Vz) : IntervalIntegrable Vz volume s b :=
  g.integrable_step fun i hi => ⟨_, h i hi⟩

def sites (i : ℕ) :=
  insert (P.R i) (((m.row i).roster.image (m.row i).start) ∪
    ((previous m.row i).roster.image (previous m.row i).stop))

def outgoing (i : ℕ) := (m.row i).atSite (m.row i).start

def incoming (i : ℕ) := (previous m.row i).atSite (previous m.row i).stop

def hit (i : ℕ) := (previous m.outside i).atSite (previous m.outside i).stop (P.R i)

def entry (i : ℕ) := if i = 0 then (m.row 0).total else m.hit i

def entryAt (i : ℕ) (x : ℝ) :=
  if i = 0 then m.outgoing i x else if x = P.R i then m.hit i else 0

/-- Positive part *after* summing at each point. Neither a split nor
a merger need be paid for when the total strength is unchanged. -/
def increase (i : ℕ) (x : ℝ) :=
  max (m.outgoing i x - (m.incoming i x + m.entryAt i x)) 0

def gain (i : ℕ) := ∑ x ∈ m.sites i, m.increase i x

theorem gain_zero : m.gain 0 = 0 := by
  simp [gain, increase, entryAt, incoming, previous, Row.atSite]

theorem outgoing_mem (i : ℕ) (a : ι) (ha : a ∈ (m.row i).roster) :
    (m.row i).start a ∈ m.sites i :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))

theorem incoming_mem (i : ℕ) (a : ι) (ha : a ∈ (previous m.row i).roster) :
    (previous m.row i).stop a ∈ m.sites i :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

theorem site_mem {i : ℕ} (hi : i < g.size) {x : ℝ} (hx : x ∈ m.sites i) :
    x ∈ Icc (P.L i) (P.R i) := by
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact right_mem_Icc.mpr (P.ordered hi.le)
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact (m.fits i hi).start a ha
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    cases i with
    | zero => simp [previous] at ha
    | succ j => exact (m.fits j (Nat.lt_of_succ_lt hi)).stop a ha

theorem entry_eq (i : ℕ) : m.entry i = ∑ x ∈ m.sites i, m.entryAt i x := by
  by_cases h : i = 0
  · subst i
    simp only [entry, entryAt, ite_true, outgoing, Row.atSite, Row.total]
    exact (Finset.sum_fiberwise_of_maps_to (m.outgoing_mem 0) (m.row 0).amp).symm
  · simp only [entry, entryAt, ite_eq_right h, Finset.sum_ite_eq']
    rw [ite_eq_left (show P.R i ∈ m.sites i from Finset.mem_insert_self _ _)]

theorem entryAt_nonneg (i : ℕ) (x : ℝ) : 0 ≤ m.entryAt i x := by
  unfold entryAt
  split
  · exact Row.atSite_nonneg _ _ _
  split
  · exact Row.atSite_nonneg _ _ _
  exact le_rfl

/-- Left-edge departures cost zero. At the right edge the incoming
exterior strength and any increase pay for all outgoing fronts together. -/
theorem jump (i : ℕ) (hi : i < g.size) :
    (m.row i).moment (m.row i).start (P.L i) -
      (previous m.row i).moment (previous m.row i).stop (P.L i) ≤
        d * (m.entry i + m.gain i) := by
  rw [Row.by_site _ _ (m.outgoing_mem i), Row.by_site _ _ (m.incoming_mem i),
    m.entry_eq, gain, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hl, hr⟩ := m.site_mem hi hx
  have hd : x - P.L i ≤ d := (sub_le_sub hr (le_refl (P.L i))).trans (P.width i hi.le).2
  have hp : 0 ≤ m.increase i x := le_max_right _ _
  have hm : m.outgoing i x - m.incoming i x ≤ m.entryAt i x + m.increase i x := by
    unfold increase
    linarith only [le_max_left (m.outgoing i x - (m.incoming i x + m.entryAt i x)) 0]
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hl)).trans
    (mul_le_mul_of_nonneg_right hd (add_nonneg (m.entryAt_nonneg i x) hp))

/-- The sound-front witness for the run. -/
def fronts (h : m.Reads Vz) : Transit g Vz v d :=
  Row.toTransit P m.row (fun i => m.entry i + m.gain i) m.fits
    (fun i hi t ht => (h i hi t ht).le) m.jump

theorem entries_le :
    ∑ i ∈ Finset.range g.size, m.entry i ≤
      (m.row 0).total + ∑ i ∈ Finset.range g.size, m.hit i := by
  have h0 : 0 ≤ (m.row 0).total := Finset.sum_nonneg (m.row 0).nonneg
  have h : ∀ i, m.entry i ≤ (if i = 0 then (m.row 0).total else 0) + m.hit i := by
    intro i
    by_cases hi : i = 0
    · simp [entry, hi, hit, previous, Row.atSite]
    · simp [entry, hi]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  exact add_le_add (by split <;> first | exact le_rfl | exact h0) le_rfl

/-- The three budgets are respectively initial content, boundary crossings
with incoming strengths, and positive interaction gains. -/
theorem frontMass (h : m.Reads Vz) {I E G B A : ℝ}
    (hI : (m.row 0).total ≤ I)
    (hE : ∑ i ∈ Finset.range g.size, m.hit i ≤ E)
    (hG : ∑ i ∈ Finset.range g.size, m.gain i ≤ G)
    (hb : I + E + G ≤ B * A) : (m.fronts h).mass ≤ B * A :=
  ((m.fronts h).mass_le_of_crossings (entry := m.entry) (gain := m.gain)
    (fun _ _ => le_rfl) (m.entries_le.trans (add_le_add hI hE)) hG).trans hb

end Moving

/-- A finite window on the covering line. The window can be larger than
the strip. Each front moves to the left or stays fixed. -/
structure Flights (P : Strip g v d) (ι : Type*) where
  row : ℕ → Row ι
  toward : ∀ i < g.size, ∀ a ∈ (row i).roster, (row i).stop a ≤ (row i).start a
  instant : ∀ i < g.size, g.cut i = g.cut (i+1) →
    ∀ a ∈ (row i).roster, (row i).stop a = (row i).start a

namespace Flights

variable (F : Flights P ι)

def inside (i : ℕ) : Row ι :=
  { F.row i with
    roster := (F.row i).roster.filter fun a =>
      (F.row i).start a ≤ P.R i ∧ P.L (i+1) ≤ (F.row i).stop a
    nonneg := fun a ha => (F.row i).nonneg a (Finset.mem_filter.mp ha).1 }

def outside (i : ℕ) : Row ι :=
  { F.row i with
    roster := (F.row i).roster.filter fun a => P.R i < (F.row i).start a
    nonneg := fun a ha => (F.row i).nonneg a (Finset.mem_filter.mp ha).1 }

/-- Select the fronts present for the entire flight. The observation
identity on open cells checks that the grid resolves boundary crossings. -/
def moving : Moving P ι where
  row := F.inside
  outside := F.outside
  fits i hi := Row.fits_of_nonincreasing hi
    (fun _ ha => (Finset.mem_filter.mp ha).2.1)
    (fun _ ha => (Finset.mem_filter.mp ha).2.2)
    (fun a ha => F.toward i hi a (Finset.mem_filter.mp ha).1)
    (fun h a ha => F.instant i hi h a (Finset.mem_filter.mp ha).1)

/-- At cut zero the incoming row is empty, so the initial population
is already included. Later additions include births at the edge of the window. -/
def supply (i : ℕ) (x : ℝ) :=
  max ((F.row i).atSite (F.row i).start x -
    (previous F.row i).atSite (previous F.row i).stop x) 0

def sites (i : ℕ) :=
  insert (P.R i) (((F.row i).roster.image (F.row i).start) ∪
    ((previous F.row i).roster.image (previous F.row i).stop))

def added (i : ℕ) := ∑ x ∈ F.sites i, F.supply i x

theorem added_zero : F.added 0 = (F.row 0).total := by
  have e (x : ℝ) : F.supply 0 x = (F.row 0).atSite (F.row 0).start x := by
    have h : (previous F.row 0).atSite (previous F.row 0).stop x = 0 := by
      simp [previous, Row.atSite]
    rw [supply, h, sub_zero, max_eq_left (Row.atSite_nonneg _ _ _)]
  simp only [added, e]
  exact Finset.sum_fiberwise_of_maps_to (g := (F.row 0).start)
    (fun a ha => Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ ha))) (F.row 0).amp

def waiting (i : ℕ) := (previous F.outside i).total

def sent (i : ℕ) := (F.outside i).atSite (F.outside i).start
def held (i : ℕ) := (previous F.outside i).atSite (previous F.outside i).stop

private theorem selected (i : ℕ) (p : ι → ℝ) (x : ℝ) :
    (F.inside i).atSite p x + (F.outside i).atSite p x =
      ∑ a ∈ (F.row i).roster, if p a = x ∧
        ((F.row i).start a ≤ P.R i → P.L (i+1) ≤ (F.row i).stop a)
        then (F.row i).amp a else 0 := by
  simp only [Row.atSite, inside, outside, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases le_or_gt ((F.row i).start a) (P.R i) with h | h
  · by_cases he : P.L (i+1) ≤ (F.row i).stop a <;> simp [h, h.not_gt, he]
  · simp [h, h.not_ge]

private theorem all_in {i : ℕ} {x : ℝ} (hl : P.L i ≤ x) :
    F.moving.incoming i x + F.held i x = (previous F.row i).atSite (previous F.row i).stop x := by
  cases i with
  | zero => simp [Moving.incoming, held, previous, Row.atSite]
  | succ j =>
    refine (F.selected j (F.row j).stop x).trans ?_
    rw [Row.atSite, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases e : (F.row j).stop a = x
    · simp [e, hl, previous]
    · simp [e, previous]

private theorem flow (i : ℕ) (hi : i < g.size) (x : ℝ) :
    F.moving.outgoing i x + F.sent i x ≤
      F.moving.incoming i x + F.held i x + F.supply i x := by
  refine (F.selected i (F.row i).start x).le.trans ?_
  rcases le_or_gt (P.L i) x with hl | hl
  · rw [F.all_in hl]
    refine le_trans (b := (F.row i).atSite (F.row i).start x) ?_ ?_
    · rw [Row.atSite, Finset.sum_filter]
      refine Finset.sum_le_sum fun a ha => ?_
      split
      · rename_i h
        rw [ite_eq_left h.1]
      · split
        · exact (F.row i).nonneg a ha
        · exact le_rfl
    · exact sub_le_iff_le_add'.mp (le_max_left _ _)
  · rw [Finset.sum_eq_zero]
    · exact add_nonneg (add_nonneg (Row.atSite_nonneg _ _ _) (Row.atSite_nonneg _ _ _))
        (le_max_right _ _)
    intro a ha
    apply ite_eq_right
    rintro ⟨he, hs⟩
    have hx : (F.row i).start a < P.L i := he.trans_lt hl
    exact hx.not_ge ((P.left_le (Nat.le_succ i) hi).trans
      ((hs (hx.le.trans (P.ordered hi.le))).trans (F.toward i hi a ha)))

private theorem entry (i : ℕ) (hi : i < g.size) (x : ℝ) :
    F.moving.entryAt i x + F.sent i x ≤ F.held i x + F.supply i x := by
  have h := F.flow i hi x
  by_cases h0 : i = 0
  · subst i
    simpa [Moving.entryAt, Moving.incoming, previous, Row.atSite] using h
  rw [Moving.entryAt, ite_eq_right h0]
  rcases le_or_gt x (P.R i) with hr | hr
  · have e : F.sent i x = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
      exact ((Finset.mem_filter.mp ha).2.not_ge (he.le.trans hr)).elim
    rw [e, add_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (le_max_right _ _))
    split
    · subst x
      exact le_rfl
    · exact Row.atSite_nonneg _ _ _
  · have e : F.moving.incoming i x = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
      exact (hr.not_ge (he.ge.trans (F.moving.site_mem hi (F.moving.incoming_mem i a ha)).2)).elim
    rw [ite_eq_right hr.ne', zero_add]
    rw [e, zero_add] at h
    exact (le_add_of_nonneg_left (Row.atSite_nonneg _ _ _)).trans h

/-- At a site the charged entry and gain, together with the outgoing
exterior mass, are paid by the incoming exterior mass and the full gain. -/
theorem site_bound (i : ℕ) (hi : i < g.size) (x : ℝ) :
    F.moving.entryAt i x + F.moving.increase i x + F.sent i x ≤
      F.held i x + F.supply i x := by
  rw [Moving.increase]
  rcases max_choice (F.moving.outgoing i x -
    (F.moving.incoming i x + F.moving.entryAt i x)) 0 with e | e <;> rw [e]
  · linarith only [F.flow i hi x]
  · rw [add_zero]
    exact F.entry i hi x

private theorem subset (i : ℕ) : F.moving.sites i ⊆ F.sites i := by
  intro x hx
  rcases Finset.mem_insert.mp hx with e | h
  · exact Finset.mem_insert.mpr (.inl e)
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    cases i with
    | zero => simp [previous] at ha
    | succ j =>
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1)

private theorem sent_sum (i : ℕ) : ∑ x ∈ F.sites i, F.sent i x = F.waiting (i+1) := by
  refine Finset.sum_fiberwise_of_maps_to (g := (F.outside i).start) ?_ (F.outside i).amp
  intro a ha
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1))

private theorem held_sum (i : ℕ) : ∑ x ∈ F.sites i, F.held i x = F.waiting i := by
  refine Finset.sum_fiberwise_of_maps_to (g := (previous F.outside i).stop) ?_
    (previous F.outside i).amp
  intro a ha
  cases i with
  | zero => simp [previous] at ha
  | succ j =>
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1))

theorem step (i : ℕ) (hi : i < g.size) :
    F.moving.entry i + F.moving.gain i + (F.waiting (i+1) - F.waiting i) ≤ F.added i := by
  have h := Finset.sum_le_sum (s := F.sites i) (fun x _ => F.site_bound i hi x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := F.held i),
    F.sent_sum, F.held_sum] at h
  have hs : F.moving.entry i + F.moving.gain i ≤
      ∑ x ∈ F.sites i, (F.moving.entryAt i x + F.moving.increase i x) := by
    rw [F.moving.entry_eq, Moving.gain, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg (F.subset i)
      fun x _ _ => add_nonneg (F.moving.entryAt_nonneg i x) (le_max_right _ _)
  unfold added
  linarith only [hs, h]

/-- On a finite lifted window each sound entry is paid out of the exterior
row. Thus a single budget for initial fronts and positive additions in
the window suffices, without a separate crossing hypothesis. -/
theorem frontMass {Vz : ℝ → ℝ} (h : F.moving.Reads Vz) {B A : ℝ}
    (hb : ∑ i ∈ Finset.range g.size, F.added i ≤ B * A) :
    (F.moving.fronts h).mass ≤ B * A := by
  have hs := Finset.sum_le_sum (s := Finset.range g.size) fun i hi =>
    F.step i (Finset.mem_range.mp hi)
  have e : F.waiting 0 = 0 := by simp [waiting, previous, Row.total]
  have hn : 0 ≤ F.waiting g.size := Finset.sum_nonneg (previous F.outside g.size).nonneg
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, e, sub_zero] at hs
  exact (le_add_of_nonneg_right hn).trans (hs.trans hb)

end Flights

/-- One label per period, with a fixed representative. Use zero strength
before creation and after disappearance. The terminal row may be zero. -/
structure Stationary (P : Strip g v d) (ι : Type*) where
  labels : Finset ι
  loc : ι → ℝ
  σ : ℕ → ι → ℝ

namespace Stationary

variable (k : Stationary P ι) {Kp : ℝ → ℝ}

/-- Charge a label at its largest strength, including during portions
of a visit where the actual contact is absent. -/
def cap (l : ι) := (Finset.range (g.size+1)).sup' (by simp) (fun i => |k.σ i l|)

theorem le_cap {i : ℕ} (hi : i ≤ g.size) (l : ι) : |k.σ i l| ≤ k.cap l :=
  Finset.le_sup' (fun j => |k.σ j l|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem cap_nonneg (l : ι) : 0 ≤ k.cap l :=
  (abs_nonneg _).trans (k.le_cap (Nat.zero_le _) l)

def rise (i : ℕ) (l : ι) := max (|k.σ (i+1) l| - |k.σ i l|) 0

/-- A per-period initial budget and an interaction budget suffice for
the sum of the label maxima, even if attained at different times. -/
theorem cap_sum {K H : ℝ} (hK : ∑ l ∈ k.labels, |k.σ 0 l| ≤ K)
    (hH : ∑ i ∈ Finset.range g.size, ∑ l ∈ k.labels, k.rise i l ≤ H) :
    ∑ l ∈ k.labels, k.cap l ≤ K + H := by
  refine le_trans ?_ (add_le_add hK hH)
  rw [Finset.sum_comm (s := Finset.range g.size), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => Finset.sup'_le _ _ fun j hj => ?_
  rw [← sub_le_iff_le_add', ← Finset.sum_range_sub (fun i => |k.σ i l|)]
  refine (Finset.sum_le_sum (fun i _ => show |k.σ (i+1) l| - |k.σ i l| ≤ k.rise i l
    from le_max_left _ _)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (fun _ _ _ => le_max_right _ _)

/-- The finite list of translates is determined by the whole swept interval. -/
def shifts (l : ι) : Finset ℤ :=
  Finset.Icc ⌈P.L 0 - k.loc l⌉ ⌊P.R g.size - k.loc l⌋

theorem shifts_card {M : ℕ} (hs : P.R g.size - P.L 0 < M) (l : ι) :
    (k.shifts l).card ≤ M := by
  rw [shifts, Int.card_Icc]
  have h : ⌊P.R g.size - k.loc l⌋ - ⌈P.L 0 - k.loc l⌉ < (M : ℤ) := by
    have h' : (⌊P.R g.size - k.loc l⌋ : ℝ) - (⌈P.L 0 - k.loc l⌉ : ℝ) < (M : ℝ) := by
      linarith only [hs, Int.floor_le (P.R g.size - k.loc l), Int.le_ceil (P.L 0 - k.loc l)]
    exact_mod_cast h'
  omega

abbrev Copy (ι : Type*) := Σ _ : ι, ℤ

def copies : Finset (Copy ι) := k.labels.sigma k.shifts

def point (q : Copy ι) := k.loc q.1 + q.2

/-- A fixed position in the strip throughout the open flight lies
between the final left edge and the initial right edge. -/
def active (i : ℕ) :=
  k.copies.filter fun q => k.point q ∈ Icc (P.L (i+1)) (P.R i)

theorem active_iff {i : ℕ} (hi : i < g.size) (q : Copy ι) :
    q ∈ k.active i ↔ q.1 ∈ k.labels ∧ k.point q ∈ Icc (P.L (i+1)) (P.R i) := by
  rw [active, Finset.mem_filter, copies, Finset.mem_sigma]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  have hL := (P.left_le (Nat.zero_le _) hi).trans h.2.1
  have hR := h.2.2.trans (P.right_le hi.le le_rfl)
  rw [shifts, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  unfold point at hL hR
  constructor <;> linarith only [hL, hR]

def Reads (Kp : ℝ → ℝ) := ∀ i < g.size, ∀ t ∈ g.cell i,
  Kp t = ∑ q ∈ k.active i, |k.σ i q.1|

theorem integrable (h : k.Reads Kp) : IntervalIntegrable Kp volume s b :=
  g.integrable_step fun i hi => ⟨_, h i hi⟩

def row (i : ℕ) : Row (Copy ι) where
  roster := k.active i
  amp q := k.cap q.1
  start := k.point
  stop := k.point
  nonneg q _ := k.cap_nonneg q.1

theorem fits (i : ℕ) (hi : i < g.size) : (k.row i).Fits P i :=
  Row.fits_of_nonincreasing hi
    (fun q hq => ((k.active_iff hi q).mp hq).2.2)
    (fun q hq => ((k.active_iff hi q).mp hq).2.1)
    (fun _ _ => le_rfl) (fun _ _ _ => rfl)

/-- No label lift can be missed between two flights where it is present. -/
theorem between {i j n : ℕ} {q : Copy ι} (hn : n < g.size) (hij : i ≤ j) (hjn : j ≤ n)
    (ha : q ∈ k.active i) (hb : q ∈ k.active n) : q ∈ k.active j := by
  have hi := hij.trans_lt (hjn.trans_lt hn)
  have hj := hjn.trans_lt hn
  obtain ⟨hl, _, hr⟩ := (k.active_iff hi q).mp ha
  exact (k.active_iff hj q).mpr ⟨hl,
    (P.left_le (Nat.succ_le_succ hjn) hn).trans ((k.active_iff hn q).mp hb).2.1,
    hr.trans (P.right_le hij hj.le)⟩

/-- First active row of a visit, including initial occupancy. -/
def visits (q : Copy ι) := (Finset.range g.size).filter fun i =>
  q ∈ k.active i ∧ q ∉ (previous k.row i).roster

theorem visits_card (q : Copy ι) : (k.visits q).card ≤ 1 := by
  have no {i j : ℕ} (hi : i ∈ k.visits q) (hj : j ∈ k.visits q) (hlt : i < j) : False := by
    obtain ⟨hj', ha, hb⟩ := Finset.mem_filter.mp hj
    cases j with
    | zero => exact Nat.not_lt_zero _ hlt
    | succ n =>
      exact hb (k.between (Finset.mem_range.mp hj') (Nat.le_of_lt_succ hlt)
        (Nat.le_succ n) (Finset.mem_filter.mp hi).2.1 ha)
  exact Finset.card_le_one.mpr fun _ hi _ hj =>
    le_antisymm (le_of_not_gt (no hj hi)) (le_of_not_gt (no hi hj))

def charge (i : ℕ) := ∑ q ∈ k.copies, if i ∈ k.visits q then k.cap q.1 else 0

private theorem moment_eq (i : ℕ) (l : ℝ) :
    (k.row i).moment (k.row i).start l =
      ∑ q ∈ k.copies, if q ∈ k.active i then (k.point q - l) * k.cap q.1 else 0 := by
  rw [← Finset.sum_filter]
  have e : k.copies.filter (· ∈ k.active i) = k.active i := by
    ext q
    simp only [active, Finset.mem_filter, and_self_left]
  rw [e]
  rfl

private theorem previous_eq (i : ℕ) (l : ℝ) :
    (previous k.row i).moment (previous k.row i).stop l =
      ∑ q ∈ k.copies, if q ∈ (previous k.row i).roster then (k.point q - l) * k.cap q.1
        else 0 := by
  cases i with
  | zero => simp [previous, Row.moment]
  | succ n => exact k.moment_eq n l

/-- A continuing label has identical weight and position on both sides
of an edit. Dropping a label can only decrease the moment. -/
theorem jump (i : ℕ) (hi : i < g.size) :
    (k.row i).moment (k.row i).start (P.L i) -
      (previous k.row i).moment (previous k.row i).stop (P.L i) ≤ d * k.charge i := by
  rw [k.moment_eq, k.previous_eq, charge, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases now : q ∈ k.active i
  · by_cases was : q ∈ (previous k.row i).roster
    · simp [visits, now, was]
    · simp only [visits, Finset.mem_filter, Finset.mem_range, hi, now, was, not_false_eq_true,
        and_self, ite_true, ite_false, sub_zero]
      exact mul_le_mul_of_nonneg_right
        ((sub_le_sub ((k.active_iff hi q).mp now).2.2 le_rfl).trans (P.width i hi.le).2)
        (k.cap_nonneg _)
  · by_cases was : q ∈ (previous k.row i).roster
    · have hl : P.L i ≤ k.point q := by
        cases i with
        | zero => simp [previous] at was
        | succ j => exact ((k.fits j (Nat.lt_of_succ_lt hi)).stop q was).1
      simp only [visits, Finset.mem_filter, now, was, false_and, and_false, ite_false,
        ite_true, zero_sub, mul_zero]
      exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hl) (k.cap_nonneg _))
    · simp [visits, now, was]

/-- The stationary witness uses the maxima for its potential and the
actual contact strengths in the integrand. -/
def fixed (h : k.Reads Kp) : Transit g Kp v d :=
  Row.toTransit P k.row k.charge k.fits (by
    intro i hi t ht
    rw [h i hi t ht]
    exact Finset.sum_le_sum fun q _ => k.le_cap hi.le q.1) k.jump

theorem copies_le {M : ℕ} (hs : P.R g.size - P.L 0 < M) :
    ∑ q ∈ k.copies, k.cap q.1 ≤ M * ∑ l ∈ k.labels, k.cap l := by
  rw [copies, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  change (∑ _ ∈ k.shifts l, k.cap l) ≤ (M : ℝ) * k.cap l
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (k.shifts_card hs l)) (k.cap_nonneg l)

/-- A bound on the sweep and on the maxima per period pays for all
visits. No separate bound on the number of entries is needed. -/
theorem contactMass (h : k.Reads Kp) {M : ℕ} {J B K A : ℝ}
    (hs : P.R g.size - P.L 0 < M)
    (hJ : ∑ l ∈ k.labels, k.cap l ≤ J)
    (hb : M * J ≤ B * (K + A ^ 2)) :
    (k.fixed h).mass ≤ B * (K + A ^ 2) := by
  have hc := (k.copies_le hs).trans (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg M))
  have hm := (k.fixed h).mass_le_of_contacts k.copies (fun q => k.cap q.1) k.visits
    (fun q _ => k.cap_nonneg q.1) (fun _ _ => le_rfl) (fun q _ => k.visits_card q) hc
  rw [Nat.cast_one, one_mul] at hm
  exact hm.trans hb

/-- Unit-time version with a cubic contact increase budget. -/
theorem contactMass_of_rises (h : k.Reads Kp) {M : ℕ} {C B K A : ℝ}
    (hs : P.R g.size - P.L 0 < M)
    (hK : ∑ l ∈ k.labels, |k.σ 0 l| ≤ K)
    (hH : ∑ i ∈ Finset.range g.size, ∑ l ∈ k.labels, k.rise i l ≤ C * A ^ 3)
    (hA : A ≤ 1) (hC : 0 ≤ C) (hB : M * (1 + C) ≤ B) :
    (k.fixed h).mass ≤ B * (K + A ^ 2) := by
  have hk : 0 ≤ K := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hK
  apply k.contactMass h hs (k.cap_sum hK hH)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (add_nonneg hk (sq_nonneg _)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [mul_nonneg hC hk, sq_nonneg A, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hA (sq_nonneg A)) hC]

end Stationary

/-- The fields of a width run supplied by the crossing calculation.
There are no assumptions on the strength representatives at the cuts. -/
structure RunFields (g : Grid s b) (Vz Kp : ℝ → ℝ) (v d B A K : ℝ) where
  fronts : Transit g Vz v d
  fixed : Transit g Kp v d
  frontMass : fronts.mass ≤ B * A
  contactMass : fixed.mass ≤ B * (K + A ^ 2)
  intZ : IntervalIntegrable Vz volume s b
  intK : IntervalIntegrable Kp volume s b

/-- Both witnesses on one grid, with independent label types. The two
budgets concern sound additions in the lifted window and stationary
maxima in one period. For the latter one may use `Stationary.cap_sum`. -/
def runFields {κ : Type*} {Vz Kp : ℝ → ℝ} {B A K J : ℝ} {M : ℕ}
    (F : Flights P ι) (k : Stationary P κ) (hz : F.moving.Reads Vz) (hk : k.Reads Kp)
    (hF : ∑ i ∈ Finset.range g.size, F.added i ≤ B * A)
    (hs : P.R g.size - P.L 0 < M)
    (hJ : ∑ l ∈ k.labels, k.cap l ≤ J)
    (hb : M * J ≤ B * (K + A ^ 2)) : RunFields g Vz Kp v d B A K where
  fronts := F.moving.fronts hz
  fixed := k.fixed hk
  frontMass := F.frontMass hz hF
  contactMass := k.contactMass hk hs hJ hb
  intZ := F.moving.integrable hz
  intK := k.integrable hk

end TransitRows

end Width
end PeriodicEuler
end
end
