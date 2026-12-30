-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Unit

@[expose] public section
noncomputable section
open Finset
namespace PeriodicEuler
namespace Charge

open UnitInteractions

set_option autoImplicit false

/-! Lemma 3.2. Work in one fixed family. Each vertex in one period is
listed once. The geometry from Lemma 3.1 is encoded by which incident
fronts can be assigned independently, and by the unchanged fronts in
each step of a strip. -/

/-- Repeated strengths are allowed. Outgoing fronts are labelled so that
two equal pieces of a fan can belong to different strips. -/
structure Vertex where
  incoming : Multiset ℝ
  fan : Finset ℕ
  σ : ℕ → ℝ
  sign : (∀ i ∈ fan, 0 ≤ σ i) ∨ (∀ i ∈ fan, σ i ≤ 0)

/-- A single label for the entire vertex when w-fronts arrive, and one
label per outgoing front at a birth. This is the same-side condition of
Lemma 3.1(ii), including the case of complete cancellation. -/
abbrev Label := Option ℕ

namespace Vertex

variable (v : Vertex)

def labels : Finset Label :=
  if v.incoming = 0 then v.fan.image some else {none}

def q := |(∑ i ∈ v.fan, v.σ i) - v.incoming.sum|

def inputs (P : Finset Label) : Multiset ℝ :=
  if none ∈ P then v.incoming else 0

def selected (P : Finset Label) : Finset ℕ :=
  if v.incoming = 0 then v.fan.filter (fun i => some i ∈ P)
  else if none ∈ P then v.fan else ∅

def outputs (P : Finset Label) : Multiset ℝ :=
  (v.selected P).val.map v.σ

def change (P : Finset Label) := (v.outputs P).sum - (v.inputs P).sum

/-- Take the absolute value only after restricting both sums to the strip. -/
def charge (P : Finset Label) := |v.change P|

theorem incoming_cases (P : Finset Label) (h : v.incoming ≠ 0) :
    (v.inputs P = v.incoming ∧ v.selected P = v.fan ∧ v.charge P = v.q) ∨
    (v.inputs P = 0 ∧ v.selected P = ∅ ∧ v.charge P = 0) := by
  by_cases hP : none ∈ P
  · left
    simp [inputs, selected, h, hP, charge, change, outputs, q]
  · right
    simp [inputs, selected, h, hP, charge, change, outputs]

theorem selected_subset (P : Finset Label) : v.selected P ⊆ v.fan := by
  unfold selected
  split
  · exact filter_subset _ _
  · split <;> simp

/-- Splitting a vertex never reverses the sign of the signed change. -/
theorem coherent (P : Finset Label) :
    (0 ≤ v.change P ∧ 0 ≤ v.change v.labels) ∨
    (v.change P ≤ 0 ∧ v.change v.labels ≤ 0) := by
  by_cases h : v.incoming = 0
  · have he (Q : Finset Label) : v.change Q = ∑ i ∈ v.selected Q, v.σ i := by
      simp [change, inputs, outputs, h]
    rw [he, he]
    rcases v.sign with hp | hn
    · have pos (Q) := sum_nonneg (fun i hi => hp i (v.selected_subset Q hi))
      exact Or.inl ⟨pos _, pos _⟩
    · have neg (Q) := sum_nonpos (fun i hi => hn i (v.selected_subset Q hi))
      exact Or.inr ⟨neg _, neg _⟩
  · by_cases hp : none ∈ P
    · have he : v.change P = v.change v.labels := by
        simp [change, inputs, outputs, selected, labels, h, hp]
      rw [he]
      simpa using le_total 0 (v.change v.labels)
    · have he : v.change P = 0 := by simp [change, inputs, outputs, selected, h, hp]
      rw [he]
      simpa using le_total 0 (v.change v.labels)

theorem output_mass (P : Finset Label) : mass (v.outputs P) = |(v.outputs P).sum| := by
  have sub := v.selected_subset P
  change ((Multiset.map v.σ (v.selected P).val).map abs).sum =
    |(Multiset.map v.σ (v.selected P).val).sum|
  rw [Multiset.map_map]
  change (∑ i ∈ v.selected P, |v.σ i|) = |∑ i ∈ v.selected P, v.σ i|
  rcases v.sign with h | h
  · rw [abs_of_nonneg (sum_nonneg fun i hi => h i (sub hi))]
    exact sum_congr rfl fun i hi => abs_of_nonneg (h i (sub hi))
  · rw [abs_of_nonpos (sum_nonpos fun i hi => h i (sub hi)), ← sum_neg_distrib]
    exact sum_congr rfl fun i hi => abs_of_nonpos (h i (sub hi))

theorem born (P : Finset Label) (h : v.incoming = 0) :
    v.charge P = ∑ i ∈ v.fan with some i ∈ P, |v.σ i| := by
  have hi : v.inputs P = 0 := by simp [inputs, h]
  rw [charge, change, hi, Multiset.sum_zero, sub_zero, ← v.output_mass]
  simp only [mass, outputs, selected, h, ite_true, Multiset.map_map]
  rfl

private theorem net_le_mass (s : Multiset ℝ) : |s.sum| ≤ mass s := by
  induction s using Multiset.induction_on with
  | empty => simp [mass]
  | cons x s ih =>
    rw [Multiset.sum_cons]
    exact (abs_add_le _ _).trans (by simpa [mass] using ih)

/-- The signed jump and the one-sided variation estimate at a vertex. -/
theorem local_bounds (P : Finset Label) :
    (-v.charge P ≤ v.change P ∧ v.change P ≤ v.charge P) ∧
    mass (v.outputs P) ≤ mass (v.inputs P) + v.charge P := by
  refine ⟨abs_le.mp le_rfl, ?_⟩
  rw [v.output_mass, charge, change]
  linarith only [net_le_mass (v.inputs P),
    abs_sub_abs_le_abs_sub (v.outputs P).sum (v.inputs P).sum]

/-- Atomic costs on the labels used by the geometry. -/
def cost : Label → ℝ
  | none => v.q
  | some i => |v.σ i|

theorem cost_nonneg (a : Label) : 0 ≤ v.cost a := by
  cases a <;> exact abs_nonneg _

theorem charge_eq_sum (P : Finset Label) (hP : P ⊆ v.labels) :
    v.charge P = ∑ a ∈ P, v.cost a := by
  have hf : v.labels.filter (fun a => a ∈ P) = P := by
    ext a
    exact mem_filter.trans ⟨And.right, fun h => ⟨hP h, h⟩⟩
  by_cases h : v.incoming = 0
  · rw [v.born P h]
    conv_rhs => rw [← hf, labels, ite_eq_left h, filter_image]
    rw [sum_image (fun _ _ _ _ he => Option.some.inj he)]
    rfl
  · have h' : P ⊆ {none} := by simpa [labels, h] using hP
    by_cases hn : none ∈ P
    · have he : P = {none} := Subset.antisymm h' (singleton_subset_iff.mpr hn)
      simp [he, charge, change, outputs, selected, inputs, h, q, cost]
    · have he : P = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        hn ((mem_singleton.mp (h' ha)) ▸ ha)
      simp [he, charge, change, outputs, selected, inputs, h]

theorem charge_all : v.charge v.labels = v.q := by
  by_cases h : v.incoming = 0
  · have he : v.selected v.labels = v.fan := by
      ext i
      simp [selected, labels, h]
    simp [charge, change, outputs, he, inputs, h, q]
  · simp [charge, change, outputs, selected, inputs, labels, h, q]

variable {v} {ι : Type*} {J : Finset ι} {P : ι → Finset Label}

/-- Each selected label belongs to one child, including fronts exactly
on a dividing curve. No bound on the number of children is needed. -/
theorem split (h : ∀ j ∈ J, P j ⊆ v.labels)
    (hd : Set.PairwiseDisjoint (J : Set ι) P) :
    ∑ j ∈ J, v.charge (P j) = v.charge (J.biUnion P) := by
  rw [v.charge_eq_sum _ (biUnion_subset.mpr h), sum_biUnion hd]
  exact sum_congr rfl fun j hj => v.charge_eq_sum _ (h j hj)

theorem disjoint_le (h : ∀ j ∈ J, P j ⊆ v.labels)
    (hd : Set.PairwiseDisjoint (J : Set ι) P) :
    ∑ j ∈ J, v.charge (P j) ≤ v.q := by
  have sub : J.biUnion P ⊆ v.labels := biUnion_subset.mpr h
  rw [split h hd, v.charge_eq_sum _ sub, ← v.charge_all, v.charge_eq_sum _ Subset.rfl]
  exact sum_le_sum_of_subset_of_nonneg sub fun a _ _ => v.cost_nonneg a

end Vertex

/-- A list of interactions in a fundamental period. Only the first n
entries are used. Simultaneous interactions may be ordered arbitrarily. -/
structure Run where
  vertex : ℕ → Vertex
  time : ℕ → ℝ

/-- For each incident label the geometry supplies the unique integer k
with X+k in the strip, if any. The side chosen on a shared boundary
decides membership. Outside the time window the assignment is ignored. -/
structure Strip (r : Run) where
  start : ℝ
  stop : ℝ
  translate : ℕ → Label → Option ℤ

namespace Strip

variable {r : Run} (P : Strip r)

def cut (x : ℕ) : Finset Label :=
  (r.vertex x).labels.filter fun a =>
    P.start ≤ r.time x ∧ r.time x < P.stop ∧ P.translate x a ≠ none

theorem cut_subset (x : ℕ) : P.cut x ⊆ (r.vertex x).labels := filter_subset _ _

/-- Charge of all translates at one period representative. -/
def q (x : ℕ) := (r.vertex x).charge (P.cut x)

def source (n : ℕ) := ∑ x ∈ range n, P.q x

theorem q_nonneg (x : ℕ) : 0 ≤ P.q x := abs_nonneg _

theorem source_nonneg (n : ℕ) : 0 ≤ P.source n := sum_nonneg fun x _ => P.q_nonneg x

theorem q_le (x : ℕ) : P.q x ≤ (r.vertex x).q := by
  let v := r.vertex x
  rw [q, v.charge_eq_sum _ (P.cut_subset x), ← v.charge_all, v.charge_eq_sum _ Subset.rfl]
  exact sum_le_sum_of_subset_of_nonneg (P.cut_subset x) fun a _ _ => v.cost_nonneg a

theorem final_zero {x : ℕ} (hx : P.stop ≤ r.time x) : P.q x = 0 := by
  rw [q, (r.vertex x).charge_eq_sum _ (P.cut_subset x)]
  simp [cut, not_lt.mpr hx]

def piece (x : ℕ) (k : ℤ) : Finset Label :=
  (P.cut x).filter fun a => P.translate x a = some k

def atTranslate (x : ℕ) (k : ℤ) := (r.vertex x).charge (P.piece x k)

/-- Although the integer sum ranges over all translates, only the image
of the finite set of incident labels can contribute. -/
theorem translates (x : ℕ) : ∑' k : ℤ, P.atTranslate x k = P.q x := by
  let K := (P.cut x).image fun a => (P.translate x a).getD 0
  have cover : K.biUnion (P.piece x) = P.cut x := by
    ext a
    rw [mem_biUnion]
    constructor
    · rintro ⟨k, _, ha⟩
      exact (mem_filter.mp ha).1
    · intro ha
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp ha).2.2.2
      exact ⟨k, mem_image.mpr ⟨a, ha, by simp [hk]⟩, mem_filter.mpr ⟨ha, hk⟩⟩
  have sub (k : ℤ) : P.piece x k ⊆ (r.vertex x).labels :=
    (filter_subset _ _).trans (P.cut_subset x)
  have hd : Set.PairwiseDisjoint (K : Set ℤ) (P.piece x) := by
    intro k _ l _ hne
    exact disjoint_left.mpr fun a ha hb =>
      hne (Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  rw [tsum_eq_sum (s := K)]
  · exact (Vertex.split (fun k _ => sub k) hd).trans (congrArg (r.vertex x).charge cover)
  · intro k hk
    rw [atTranslate, (r.vertex x).charge_eq_sum _ (sub k)]
    exact sum_eq_zero fun a ha => (hk (mem_image.mpr ⟨a, (mem_filter.mp ha).1,
      by simp [(mem_filter.mp ha).2]⟩)).elim

variable {ι : Type*} {J : Finset ι} {F : ι → Strip r} {n x : ℕ}

/-- Disjointness includes translates. Two strips may meet at X provided
that they take different labels there. -/
def DisjointAt (J : Finset ι) (F : ι → Strip r) (x : ℕ) : Prop :=
  Set.PairwiseDisjoint (J : Set ι) (fun j => (F j).cut x)

theorem sum_q_le (hd : DisjointAt J F x) :
    ∑ j ∈ J, (F j).q x ≤ (r.vertex x).q :=
  Vertex.disjoint_le (fun j _ => (F j).cut_subset x) hd

theorem sum_translates_le (hd : DisjointAt J F x) :
    ∑ j ∈ J, ∑' k : ℤ, (F j).atTranslate x k ≤ (r.vertex x).q := by
  simpa only [translates] using sum_q_le hd

/-- Additivity only needs a partition of the incident labels, so the
cuts can change with the vertex. -/
theorem sum_sources (hd : ∀ x < n, DisjointAt J F x)
    (cover : ∀ x < n, J.biUnion (fun j => (F j).cut x) = P.cut x) :
    ∑ j ∈ J, (F j).source n = P.source n := by
  unfold source
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  exact (Vertex.split (fun j _ => (F j).cut_subset x) (hd x (mem_range.mp hx))).trans
    (congrArg (r.vertex x).charge (cover x (mem_range.mp hx)))

theorem sum_sources_le (hd : ∀ x < n, DisjointAt J F x) :
    ∑ j ∈ J, (F j).source n ≤ ∑ x ∈ range n, (r.vertex x).q := by
  unfold source
  rw [sum_comm]
  exact sum_le_sum fun x hx => sum_q_le (hd x (mem_range.mp hx))

open Filter

/-- An arbitrary division is already exhausted, as far as sources are
concerned, once a finite subfamily contains the owner of each label. -/
theorem hasSum_sources (hd : ∀ J : Finset ι, ∀ x < n, DisjointAt J F x)
    (cover : ∀ x < n, ∀ a, a ∈ P.cut x ↔ ∃ j, a ∈ (F j).cut x) :
    HasSum (fun j => (F j).source n) (P.source n) := by
  classical
  have eventual : ∀ᶠ J : Finset ι in atTop, ∀ x ∈ range n,
      ∀ a ∈ P.cut x, ∃ j ∈ J, a ∈ (F j).cut x := by
    refine (eventually_all_finset _).mpr fun x hx =>
      (eventually_all_finset _).mpr fun a ha => ?_
    obtain ⟨j, hj⟩ := (cover x (mem_range.mp hx) a).mp ha
    filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with J hJ
    exact ⟨j, hJ (mem_singleton_self _), hj⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventual] with J hJ
  symm
  refine P.sum_sources (hd J) fun x hx => ?_
  ext a
  rw [mem_biUnion]
  exact ⟨fun ⟨j, _, hj⟩ => (cover x hx a).mpr ⟨j, hj⟩, hJ x (mem_range.mpr hx) a⟩

theorem tsum_translates_le (hd : ∀ J : Finset ι, DisjointAt J F x) :
    ∑' j, ∑' k : ℤ, (F j).atTranslate x k ≤ (r.vertex x).q := by
  simp only [translates]
  have hs := summable_of_sum_le (fun j => (F j).q_nonneg x) (fun J => sum_q_le (hd J))
  exact hs.tsum_le_of_sum_le (fun J => sum_q_le (hd J))

section Division

variable [DecidableEq ι] (owner : ℕ → Label → ι)

/-- Construct child strips by retaining a translate precisely when the
label belongs to that child. At a birth each fan index may have its own
owner. With incoming fronts only the owner of none matters. -/
def child (j : ι) : Strip r where
  start := P.start
  stop := P.stop
  translate x a := if owner x a = j then P.translate x a else none

theorem mem_child (j : ι) (a : Label) :
    a ∈ (P.child owner j).cut x ↔ a ∈ P.cut x ∧ owner x a = j := by
  by_cases h : owner x a = j <;> simp [cut, child, h]

theorem child_disjoint (J : Finset ι) (x : ℕ) :
    DisjointAt J (P.child owner) x := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun a ha hb => hij ?_
  exact ((P.mem_child owner i a).mp ha).2.symm.trans ((P.mem_child owner j a).mp hb).2

theorem child_sources (h : ∀ x < n, ∀ a ∈ P.cut x, owner x a ∈ J) :
    ∑ j ∈ J, (P.child owner j).source n = P.source n := by
  refine P.sum_sources (fun x _ => P.child_disjoint owner J x) fun x hx => ?_
  ext a
  rw [mem_biUnion]
  constructor
  · rintro ⟨j, _, ha⟩
    exact ((P.mem_child owner j a).mp ha).1
  · intro ha
    exact ⟨_, h x hx a ha, (P.mem_child owner _ a).mpr ⟨ha, rfl⟩⟩

end Division

section Boundaries

variable (leftOf : ℕ → ℕ → Label → Prop)

/-- Here leftOf i x a means that label a at vertex x, in the translate
selected by the parent, lies to the left of curve i. At equality this
uses the assigned side. Child i lies between curves i and i+1. -/
def between (i : ℕ) : Strip r := by
  classical
  exact { P with translate := fun x a =>
    if (¬ leftOf i x a ∧ leftOf (i + 1) x a) then P.translate x a else none }

theorem mem_between (i : ℕ) (a : Label) :
    a ∈ (P.between leftOf i).cut x ↔
      a ∈ P.cut x ∧ ¬ leftOf i x a ∧ leftOf (i + 1) x a := by
  classical
  simp [cut, between, and_assoc, and_left_comm, and_comm]

/-- Ordered sides and the two outer boundary conditions suffice. In
particular there is no need to supply a partition or a charge identity. -/
theorem between_sources {m : ℕ}
    (order : ∀ x < n, ∀ a ∈ P.cut x, ∀ i j, i ≤ j → j ≤ m → leftOf i x a → leftOf j x a)
    (outer : ∀ x < n, ∀ a ∈ P.cut x, ¬ leftOf 0 x a ∧ leftOf m x a) :
    ∑ i ∈ range m, (P.between leftOf i).source n = P.source n := by
  refine P.sum_sources (fun x hx => ?_) fun x hx => ?_
  · intro i hi j hj hne
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨ha, h₁, h₂⟩ := (P.mem_between leftOf i a).mp ha
    obtain ⟨_, h₃, h₄⟩ := (P.mem_between leftOf j a).mp hb
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h₃ (order x hx a ha _ _ hij (mem_range.mp hj).le h₂)
    · exact h₁ (order x hx a ha _ _ hji (mem_range.mp hi).le h₄)
  · ext a
    rw [mem_biUnion]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ((P.mem_between leftOf i a).mp hi).1
    · intro ha
      obtain ⟨hl, hr⟩ := outer x hx a ha
      have cross (j : ℕ) (h : leftOf j x a) :
          ∃ i ∈ range j, a ∈ (P.between leftOf i).cut x := by
        induction j with
        | zero => exact (hl h).elim
        | succ j ih =>
          by_cases hj : leftOf j x a
          · obtain ⟨i, hi, hm⟩ := ih hj
            exact ⟨i, range_mono (Nat.le_succ _) hi, hm⟩
          · exact ⟨j, mem_range.mpr (Nat.lt_succ_self _),
              (P.mem_between leftOf j a).mpr ⟨ha, hj, h⟩⟩
      exact cross m hr

end Boundaries

/-- On a zero-charge vertex use the supplied geometric share, for example
one for an interior owner and zero for every other strip. -/
def weight (x : ℕ) (zeroShare : ℝ) :=
  if (r.vertex x).q = 0 then zeroShare else P.q x / (r.vertex x).q

theorem weight_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ P.weight x d := by
  unfold weight
  split
  · exact hd
  · exact div_nonneg (P.q_nonneg x) (abs_nonneg _)

theorem weighted_charge (x : ℕ) (d : ℝ) :
    P.q x = P.weight x d * (r.vertex x).q := by
  unfold weight
  split
  · rename_i h
    rw [h, mul_zero]
    exact le_antisymm ((P.q_le x).trans_eq h) (P.q_nonneg x)
  · rename_i h
    exact (div_mul_cancel₀ _ h).symm

/-- The same weight works before taking the absolute value. -/
theorem weighted_change (x : ℕ) (d : ℝ) :
    (r.vertex x).change (P.cut x) =
      P.weight x d * (r.vertex x).change (r.vertex x).labels := by
  have h := P.weighted_charge x d
  rw [q, ← (r.vertex x).charge_all, Vertex.charge, Vertex.charge] at h
  rcases (r.vertex x).coherent (P.cut x) with ⟨hp, hv⟩ | ⟨hp, hv⟩
  · rwa [abs_of_nonneg hp, abs_of_nonneg hv] at h
  · simpa only [abs_of_nonpos hp, abs_of_nonpos hv, mul_neg, neg_inj] using h

theorem weight_full (h : P.cut x = (r.vertex x).labels) :
    P.weight x 1 = 1 := by
  rw [weight, q, h, Vertex.charge_all]
  split
  · rfl
  · exact div_self (by assumption)

theorem sum_weights_le (hd : DisjointAt J F x) {d : ι → ℝ} (h : ∑ j ∈ J, d j ≤ 1) :
    ∑ j ∈ J, (F j).weight x (d j) ≤ 1 := by
  by_cases hq : (r.vertex x).q = 0
  · simpa [weight, hq] using h
  simp only [weight, hq, ite_false, ← sum_div]
  exact (div_le_one (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hq))).mpr (sum_q_le hd)

theorem weighted_source (n : ℕ) (d : ℕ → ℝ) :
    P.source n = ∑ x ∈ range n, P.weight x (d x) * (r.vertex x).q :=
  sum_congr rfl fun x _ => P.weighted_charge x (d x)

/-- No boundary flux. The very same multiset of untouched strip fronts
occurs before and after the vertex. Outside the time window the state
is extended constantly. -/
def Trace (w : ℕ → Multiset ℝ) (n : ℕ) : Prop :=
  ∀ x < n, ∃ rest : Multiset ℝ,
    w x = (r.vertex x).inputs (P.cut x) + rest ∧
    w (x + 1) = (r.vertex x).outputs (P.cut x) + rest

variable {P} {w : ℕ → Multiset ℝ}

theorem Trace.step (h : P.Trace w n) (hx : x < n) :
    |(w (x + 1)).sum - (w x).sum| = P.q x ∧
    mass (w (x + 1)) ≤ mass (w x) + P.q x := by
  obtain ⟨rest, h₁, h₂⟩ := h x hx
  rw [h₁, h₂, Multiset.sum_add, Multiset.sum_add, add_sub_add_right_eq_sub,
    mass_add, mass_add, q]
  exact ⟨rfl, by linarith only [((r.vertex x).local_bounds (P.cut x)).2]⟩

/-- The sharper bounds charge only the intervening vertices. -/
theorem Trace.interval (h : P.Trace w n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    |(w b).sum - (w a).sum| ≤ P.source b - P.source a ∧
    mass (w b) ≤ mass (w a) + (P.source b - P.source a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    obtain ⟨hp, hm⟩ := ih (Nat.le_of_succ_le hb)
    obtain ⟨hq, hv⟩ := h.step (Nat.lt_of_succ_le hb)
    have hs : P.source (b + 1) = P.source b + P.q b := sum_range_succ _ _
    rw [hs]
    constructor
    · exact (abs_sub_le _ (w b).sum _).trans (by linarith only [hp, hq])
    · linarith only [hm, hv]

theorem Trace.bounds (h : P.Trace w n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    |(w b).sum - (w a).sum| ≤ P.source n ∧
    mass (w b) ≤ mass (w a) + P.source n := by
  have hs : P.source b - P.source a ≤ P.source n :=
    (sub_le_self _ (P.source_nonneg a)).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hb) fun j _ _ => P.q_nonneg j)
  obtain ⟨hn, hm⟩ := h.interval hab hb
  exact ⟨hn.trans hs, hm.trans (add_le_add le_rfl hs)⟩

variable (P)

/-- Take the right trace at ordinary times and the left trace at the end.
All simultaneous events at the final time are excluded. -/
def index (n : ℕ) (t : ℝ) :=
  ((range n).filter fun x => r.time x ≤ t ∧ r.time x < P.stop).card

theorem index_le (n : ℕ) (t : ℝ) : P.index n t ≤ n :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range n)

theorem index_mono (n : ℕ) : Monotone (P.index n) := by
  intro s t hst
  refine card_le_card fun x hx => ?_
  obtain ⟨hx, hs, hf⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, hs.trans hst, hf⟩

/-- With chronological enumeration the index counts precisely the prefix
ending at the required trace. -/
theorem before_index (order : MonotoneOn r.time (Set.Iio n)) (hx : x < n) (t : ℝ) :
    x < P.index n t ↔ r.time x ≤ t ∧ r.time x < P.stop := by
  constructor
  · intro h
    by_contra h'
    apply (not_le.mpr h)
    refine (card_le_card ?_).trans_eq (card_range x)
    intro y hy
    obtain ⟨hy, hyt, hyf⟩ := mem_filter.mp hy
    refine mem_range.mpr (lt_of_not_ge fun hxy => h' ?_)
    have htime := order hx (mem_range.mp hy) hxy
    exact ⟨htime.trans hyt, htime.trans_lt hyf⟩
  · rintro ⟨ht, hf⟩
    refine Nat.lt_of_succ_le ((card_range (x + 1)).symm.le.trans (card_le_card ?_))
    intro y hy
    have hyx := Nat.le_of_lt_succ (mem_range.mp hy)
    have hyn := hyx.trans_lt hx
    have htime := order hyn hx hyx
    exact mem_filter.mpr ⟨mem_range.mpr hyn, htime.trans ht, htime.trans_lt hf⟩

def fronts (w : ℕ → Multiset ℝ) (n : ℕ) (t : ℝ) := w (P.index n t)

/-- Lemma 3.2(i), including the endpoint convention. -/
theorem H2 (h : P.Trace w n) {s t : ℝ} (hst : s ≤ t) :
    |(P.fronts w n t).sum - (P.fronts w n s).sum| ≤ P.source n ∧
    mass (P.fronts w n t) ≤ mass (P.fronts w n s) + P.source n :=
  h.bounds (P.index_mono n hst) (P.index_le n t)

end Strip

/-! Link the signed sums to the interaction estimates of Lemmas 2.1
and 2.4. In UnitInteractions.Event the first sound family may be either
w or z, depending on the event. -/

namespace Vertex

/-- Identify the actual incoming multiset and the signed total of the
outgoing fronts with the chosen family of the solver. -/
def Matches (v : Vertex) (e : Event) : Prop :=
  (v.incoming = front e.x + front e.y ∧ (∑ i ∈ v.fan, v.σ i) = e.u) ∨
  (v.incoming = front e.z ∧ (∑ i ∈ v.fan, v.σ i) = e.v)

variable {v : Vertex} {e : Event} {C : ℝ}

private theorem sum_front (a : ℝ) : (front a).sum = a := by
  by_cases h : a = 0 <;> simp [front, h]

theorem Matches.q_le_N (h : v.Matches e) : v.q ≤ e.N := by
  unfold q Event.N
  rcases h with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · rw [hi, ho, Multiset.sum_add, sum_front, sum_front]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [hi, ho, sum_front]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- Both the simplified solver and a nonphysical crossing preserve
signed superposition, even if opposite signs cancel. -/
theorem Matches.zero (h : v.Matches e) (hu : e.u = e.x + e.y) (hv : e.v = e.z) :
    v.q = 0 := by
  exact le_antisymm (h.q_le_N.trans (by simp [Event.N, hu, hv])) (abs_nonneg _)

end Vertex

/-- Only one of the three products can be nonzero for a binary solver
event. The last two terms account for both kinds of sound pairs. -/
def interactionCost (e : Event) :=
  |e.k * e.x| + |e.x * e.y| * (|e.x| + |e.y|) + |e.x * e.z| * (|e.x| + |e.z|)

variable {A K C : ℝ} {r : Run} {v : Vertex} {e : Event}

/-- Equation (charge). For distinct sound families the solver gives the
stronger factor x² + z², which can be relaxed for waves of size at most one. -/
theorem Vertex.Matches.charge_le (h : v.Matches e) (hs : Event.Solver C e)
    (hc : 0 ≤ C) (hx : |e.x| ≤ 1) (hz : |e.z| ≤ 1) :
    v.q ≤ C * interactionCost e := by
  refine h.q_le_N.trans ?_
  unfold Event.N interactionCost
  cases hs with
  | contact hy hz' he _ => simpa [hy, hz'] using he
  | same hz' hk he =>
    simp only [hz', hk, sub_zero, zero_mul, abs_zero, zero_add, mul_zero, add_zero]
    rw [← mul_assoc]
    exact (le_add_of_nonneg_right (abs_nonneg e.l)).trans he
  | different hy hk he =>
    simp only [hy, hk, zero_mul, abs_zero, zero_add, mul_zero, add_zero]
    rw [← mul_assoc]
    have sq_le (a : ℝ) (ha : |a| ≤ 1) : a ^ 2 ≤ |a| := by
      simpa [← sq] using mul_le_mul_of_nonneg_left ha (abs_nonneg a)
    exact ((le_add_of_nonneg_right (abs_nonneg e.l)).trans he).trans
      (mul_le_mul_of_nonneg_left (add_le_add (sq_le _ hx) (sq_le _ hz)) (by positivity))

namespace Strip

variable (P : Strip r) {x n : ℕ} {f : ℕ → Event} {w : ℕ → Multiset ℝ}

/-- A zero-charge event can be kept in the enumeration. -/
theorem zero_of_superposition (h : (r.vertex x).Matches e)
    (hu : e.u = e.x + e.y) (hv : e.v = e.z) : P.q x = 0 :=
  le_antisymm ((P.q_le x).trans_eq (h.zero hu hv)) (P.q_nonneg x)

/-- The strip pays its own share of the contact and sound products. -/
theorem weighted_products (m : ∀ x < n, (r.vertex x).Matches (f x))
    (s : ∀ x < n, Event.Solver C (f x)) (hc : 0 ≤ C)
    (size : ∀ x < n, |(f x).x| ≤ 1 ∧ |(f x).z| ≤ 1)
    {d : ℕ → ℝ} (hd : ∀ x < n, 0 ≤ d x) :
    P.source n ≤ C * ∑ x ∈ range n, P.weight x (d x) * interactionCost (f x) := by
  rw [P.weighted_source n d, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h := mem_range.mp hx
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left
    ((m x h).charge_le (s x h) hc (size x h).1 (size x h).2) (P.weight_nonneg (hd x h))

variable {ι : Type*} {J : Finset ι} {F : ι → Strip r}

/-- Sum q over the entire period, independently of any choice of strips. -/
theorem period_le_change (m : ∀ x < n, (r.vertex x).Matches (f x)) :
    ∑ x ∈ range n, (r.vertex x).q ≤ (totals f n).N :=
  sum_le_sum fun x hx => (m x (mem_range.mp hx)).q_le_N

theorem period_le (m : ∀ x < n, (r.vertex x).Matches (f x))
    (p : Prefix A C f w n) (hk : 0 ≤ K) (hc : 1 ≤ C)
    (small : 32 * C ^ 2 * (A + K) ≤ 1) (b : Crossings A K C (totals f n)) :
    ∑ x ∈ range n, (r.vertex x).q ≤ 32 * C ^ 2 * (K + A ^ 2) * A :=
  (period_le_change m).trans (unit_interactions p hk hc small b).soundChange

/-- The cost of a disjoint family is bounded by the actual total
deviation from superposition in the two sound families. -/
theorem sources_le_change (hd : ∀ x < n, DisjointAt J F x)
    (m : ∀ x < n, (r.vertex x).Matches (f x)) :
    ∑ j ∈ J, (F j).source n ≤ (totals f n).N :=
  (sum_sources_le hd).trans (period_le_change m)

/-- The finite product estimate before absorbing the interaction terms. -/
theorem sources_le_products (hd : ∀ x < n, DisjointAt J F x)
    (m : ∀ x < n, (r.vertex x).Matches (f x))
    (p : Prefix A C f w n) (hc : 0 ≤ C) :
    ∑ j ∈ J, (F j).source n ≤
      C * ((totals f n).X₁ + A ^ 2 * (totals f n).X₂ + A * (totals f n).X₃) :=
  (sources_le_change hd m).trans (p.aggregate hc).sound

/-- Lemma 3.2(iii), with the constant of UnitInteractions.unit_interactions.
The crossing estimates concern the whole period and are used only once. -/
theorem sources_le (hd : ∀ x < n, DisjointAt J F x)
    (m : ∀ x < n, (r.vertex x).Matches (f x))
    (p : Prefix A C f w n) (hk : 0 ≤ K) (hc : 1 ≤ C)
    (small : 32 * C ^ 2 * (A + K) ≤ 1) (b : Crossings A K C (totals f n)) :
    ∑ j ∈ J, (F j).source n ≤ 32 * C ^ 2 * (K + A ^ 2) * A :=
  (sum_sources_le hd).trans (period_le m p hk hc small b)

theorem tsum_sources_le (hd : ∀ J : Finset ι, ∀ x < n, DisjointAt J F x)
    (m : ∀ x < n, (r.vertex x).Matches (f x))
    (p : Prefix A C f w n) (hk : 0 ≤ K) (hc : 1 ≤ C)
    (small : 32 * C ^ 2 * (A + K) ≤ 1) (b : Crossings A K C (totals f n)) :
    Summable (fun j => (F j).source n) ∧
    ∑' j, (F j).source n ≤ 32 * C ^ 2 * (K + A ^ 2) * A := by
  have bound := fun J => sources_le (hd J) m p hk hc small b
  have hs := summable_of_sum_le (fun j => (F j).source_nonneg n) bound
  exact ⟨hs, hs.tsum_le_of_sum_le bound⟩

end Strip
end Charge
end PeriodicEuler
end
end
