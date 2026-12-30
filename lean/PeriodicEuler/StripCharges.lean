-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Charge
public import PeriodicEuler.Family

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace PeriodicEuler
namespace StripCharges

open Decay (Piece)
open FiniteStrips (Run)
open UnitInteractions (mass)

set_option autoImplicit false

/-! Lemma 3.2(i) for the observations of a single finite strip. The
stage counts processed vertices. The same stage is read for the signed
strength and the total w variation, also at a simultaneous interaction. -/

variable {r : Charge.Run} {P : Charge.Strip r} {n : ℕ}
  {R : Run} {I : Piece} {a b : ℝ} {stage : ℝ → ℕ} {w : ℕ → Multiset ℝ}

/-- The two w observables of a spatial strip at the indicated stage. -/
def Reads (R : Run) (I : Piece) (a b : ℝ) (stage : ℝ → ℕ) (w : ℕ → Multiset ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, (R.waves I t).net = (w (stage t)).sum ∧
    (R.waves I t).mass .w = mass (w (stage t))

/-- Retain the sign of each vertex change before estimating its size. -/
theorem net_eq_sum (tr : P.Trace w n) (read : Reads R I a b stage w)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : stage s ≤ stage t) (hn : stage t ≤ n) :
    (R.waves I t).net - (R.waves I s).net =
      ∑ x ∈ Ico (stage s) (stage t), (r.vertex x).change (P.cut x) := by
  rw [(read t ht).1, (read s hs).1, ← sum_Ico_sub (fun x => (w x).sum) hst]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨rest, h₁, h₂⟩ := tr x ((mem_Ico.mp hx).2.trans_le hn)
  rw [h₁, h₂, Multiset.sum_add, Multiset.sum_add, add_sub_add_right_eq_sub]
  rfl

/-- The charges field of FiniteStrips.Bounds from local replacements.
The trace may stop at the incoming stage of the terminal interaction. -/
theorem charges (tr : P.Trace w n) (read : Reads R I a b stage w)
    (mono : MonotoneOn stage (Set.Icc a b)) (last : stage b ≤ n)
    (source : P.source n ≤ R.source I) :
    ∀ s t, a ≤ s → s < t → t ≤ b →
      |(R.waves I t).net - (R.waves I s).net| ≤ R.source I ∧
      (R.waves I t).mass .w ≤ (R.waves I s).mass .w + R.source I := by
  intro s t hs hst ht
  have hs' : s ∈ Set.Icc a b := ⟨hs, hst.le.trans ht⟩
  have ht' : t ∈ Set.Icc a b := ⟨hs.trans hst.le, ht⟩
  have hb : b ∈ Set.Icc a b := ⟨hs'.1.trans hs'.2, le_rfl⟩
  obtain ⟨hn, hv⟩ := tr.bounds (mono hs' ht' hst.le) ((mono ht' hb ht).trans last)
  rw [(read t ht').1, (read s hs').1, (read t ht').2, (read s hs').2]
  exact ⟨hn.trans source, hv.trans (add_le_add le_rfl source)⟩

/-- Each occurrence has its own number and carries one signed strength
throughout its life. At a replacement even a continuing front may take
a new number. The map out x names the pieces of the outgoing fan. -/
structure Occurrences where
  live : ℕ → Finset ℕ
  σ : ℕ → ℝ
  out : ℕ → ℕ → ℕ

namespace Occurrences

variable (d : Occurrences)

def incoming (x : ℕ) := d.live x \ d.live (x+1)
def outgoing (x : ℕ) := d.live (x+1) \ d.live x

/-- The whole-period incidence data, independent of the terminal interval.
Injectivity concerns the occurrence numbers alone. -/
structure Incidence (x : ℕ) (v : Charge.Vertex) : Prop where
  arrivals : (d.incoming x).val.map d.σ = v.incoming
  departures : d.outgoing x = v.fan.image (d.out x)
  distinct : Set.InjOn (d.out x) v.fan
  strength : ∀ j ∈ v.fan, d.σ (d.out x j) = v.σ j

/-- A strip takes all arrivals together. A birth permits a separate
choice for each outgoing fan label. -/
structure Assigned (keep : ℕ → Prop) (P : Charge.Strip r) (x : ℕ) : Prop where
  arrivals : ∀ f ∈ d.incoming x, keep f ↔ none ∈ P.cut x
  departures : ∀ j ∈ (r.vertex x).fan,
    keep (d.out x j) ↔ j ∈ (r.vertex x).selected (P.cut x)

/-- The side of an occurrence is fixed until it is replaced. -/
def packet (keep : ℕ → Prop) (s : Finset ℕ) : Multiset ℝ :=
  (s.filter keep).val.map d.σ

def roster (keep : ℕ → Prop) (x : ℕ) := d.packet keep (d.live x)

variable {d} {keep : ℕ → Prop} {x : ℕ}

theorem Incidence.inputs (h : d.Incidence x (r.vertex x)) (g : d.Assigned keep P x) :
    d.packet keep (d.incoming x) = (r.vertex x).inputs (P.cut x) := by
  unfold packet Charge.Vertex.inputs
  split
  · next hn =>
      rw [filter_eq_self.mpr (fun f hf => (g.arrivals f hf).mpr hn)]
      exact h.arrivals
  · next hn =>
      rw [filter_eq_empty_iff.mpr (fun f hf hk => hn ((g.arrivals f hf).mp hk))]
      rfl

theorem Incidence.outputs (h : d.Incidence x (r.vertex x)) (g : d.Assigned keep P x) :
    d.packet keep (d.outgoing x) = (r.vertex x).outputs (P.cut x) := by
  have sub := (r.vertex x).selected_subset (P.cut x)
  have sel : (r.vertex x).fan.filter (fun j => keep (d.out x j)) =
      (r.vertex x).selected (P.cut x) := by
    ext j
    exact mem_filter.trans ⟨fun hj => (g.departures j hj.1).mp hj.2,
      fun hj => ⟨sub hj, (g.departures j (sub hj)).mpr hj⟩⟩
  rw [packet, h.departures, filter_image, sel, image_val_of_injOn (h.distinct.mono sub),
    Multiset.map_map, Charge.Vertex.outputs]
  exact Multiset.map_congr rfl fun j hj => h.strength j (sub hj)

private theorem split_packet (d : Occurrences) (keep : ℕ → Prop) (s t : Finset ℕ) :
    d.packet keep s = d.packet keep (s \ t) + d.packet keep (s ∩ t) := by
  have eq : s.val = (s \ t).val + (s ∩ t).val := by
    change s.val = ((s \ t).disjUnion (s ∩ t) (disjoint_sdiff_inter s t)).val
    rw [disjUnion_eq_union, sdiff_union_inter]
  simp only [packet, filter_val, eq, Multiset.filter_add, Multiset.map_add]

/-- The untouched labels are exactly the intersection of the two stages.
Restricting them by one side assignment gives the common remainder. -/
theorem Incidence.replace (h : d.Incidence x (r.vertex x)) (g : d.Assigned keep P x) :
    ∃ rest : Multiset ℝ,
      d.roster keep x = (r.vertex x).inputs (P.cut x) + rest ∧
      d.roster keep (x+1) = (r.vertex x).outputs (P.cut x) + rest := by
  refine ⟨d.packet keep (d.live x ∩ d.live (x+1)), ?_, ?_⟩
  · rw [← h.inputs g]
    exact d.split_packet keep _ _
  · rw [← h.outputs g, inter_comm]
    exact d.split_packet keep _ _

theorem trace (inc : ∀ x < n, d.Incidence x (r.vertex x))
    (side : ∀ x < n, d.Assigned keep P x) : P.Trace (d.roster keep) n :=
  fun x hx => (inc x hx).replace (side x hx)

/-- The actual w section, including the boundary sides and periodic
translates in FiniteStrips.Run.fronts. Only live numbers are counted. -/
def sectionAt (d : Occurrences) (R : Run) (I : Piece) (k : ℕ) (t : ℝ) :=
  (d.live k).filter fun f => f ∈ R.fronts I t

/-- Geometric membership is constant during a front's life. Both
observables are computed on exactly the same spatial section. -/
structure Observed (d : Occurrences) (keep : ℕ → Prop) (R : Run) (I : Piece)
    (a b : ℝ) (stage : ℝ → ℕ) : Prop where
  side : ∀ t ∈ Set.Icc a b, ∀ f ∈ d.live (stage t), f ∈ R.fronts I t ↔ keep f
  net : ∀ t ∈ Set.Icc a b, (R.waves I t).net = ∑ f ∈ d.sectionAt R I (stage t) t, d.σ f
  variation : ∀ t ∈ Set.Icc a b, (R.waves I t).mass .w =
    ∑ f ∈ d.sectionAt R I (stage t) t, |d.σ f|

theorem Observed.reads (h : d.Observed keep R I a b stage) :
    Reads R I a b stage (d.roster keep) := by
  intro t ht
  have eq : d.sectionAt R I (stage t) t = (d.live (stage t)).filter keep :=
    filter_congr (h.side t ht)
  rw [h.net t ht, h.variation t ht, eq, roster, packet, mass, Multiset.map_map]
  exact ⟨rfl, rfl⟩

variable (order : MonotoneOn r.time (Set.Iio n))
    (inc : ∀ x < n, r.time x ∈ Set.Ico P.start P.stop → d.Incidence x (r.vertex x))
    (side : ∀ x < n, r.time x ∈ Set.Ico P.start P.stop → d.Assigned keep P x)
    (obs : d.Observed keep R I P.start P.stop (P.index n))

include order inc side obs

/-- The event list may start earlier than the strip. Extend the first
roster constantly through that prefix, where the strip cuts are empty.
Stop before the whole group of simultaneous terminal interactions. -/
theorem trace_on :
    ∃ w, P.Trace w (P.index n P.stop) ∧ Reads R I P.start P.stop (P.index n) w := by
  let Q : Charge.Strip r := { P with stop := P.start }
  let first := Q.index n P.start
  have before (x : ℕ) (hx : x < n) : x < first ↔ r.time x < P.start :=
    (Q.before_index order hx P.start).trans ⟨And.right, fun h => ⟨h.le, h⟩⟩
  refine ⟨fun k => d.roster keep (max first k), ?_, ?_⟩
  · intro x hx
    have hn := hx.trans_le (P.index_le n P.stop)
    by_cases he : x < first
    · have early := (before x hn).mp he
      have empty : P.cut x = ∅ := by simp [Charge.Strip.cut, not_le.mpr early]
      refine ⟨d.roster keep first, ?_⟩
      simp [max_eq_left he.le, max_eq_left (Nat.succ_le_of_lt he), empty,
        Charge.Vertex.inputs, Charge.Vertex.outputs, Charge.Vertex.selected]
    · have htime : r.time x ∈ Set.Ico P.start P.stop :=
        ⟨le_of_not_gt (mt (before x hn).mpr he), ((P.before_index order hn P.stop).mp hx).2⟩
      have hle := le_of_not_gt he
      simpa only [max_eq_right hle, max_eq_right (hle.trans (Nat.le_succ x))] using
        (inc x hn htime).replace (side x hn htime)
  · intro t ht
    have hle : first ≤ P.index n t := by
      refine card_le_card fun x hx => ?_
      obtain ⟨hx, _, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, he.le.trans ht.1, he.trans_le (ht.1.trans ht.2)⟩
    simpa only [max_eq_right hle] using obs.reads t ht

/-- The signed identity and the sharper estimate charging only the
events after s through t, with the final time excluded. -/
theorem interval {s t : ℝ} (hs : P.start ≤ s) (hst : s ≤ t) (ht : t ≤ P.stop) :
    let J := (range n).filter fun x => s < r.time x ∧ r.time x ≤ t ∧ r.time x < P.stop
    (R.waves I t).net - (R.waves I s).net = ∑ x ∈ J, (r.vertex x).change (P.cut x) ∧
      |(R.waves I t).net - (R.waves I s).net| ≤ ∑ x ∈ J, P.q x ∧
      (R.waves I t).mass .w ≤ (R.waves I s).mass .w + ∑ x ∈ J, P.q x := by
  intro J
  have events : J = Ico (P.index n s) (P.index n t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hl, hu, hf⟩ := mem_filter.mp hx
      have hn := mem_range.mp hx
      exact mem_Ico.mpr ⟨le_of_not_gt fun h =>
        hl.not_ge ((P.before_index order hn s).mp h).1,
        (P.before_index order hn t).mpr ⟨hu, hf⟩⟩
    · intro hx
      obtain ⟨hl, hu⟩ := mem_Ico.mp hx
      have hn := hu.trans_le (P.index_le n t)
      have he := (P.before_index order hn t).mp hu
      exact mem_filter.mpr ⟨mem_range.mpr hn, lt_of_not_ge fun h =>
        hl.not_gt ((P.before_index order hn s).mpr ⟨h, he.2⟩), he⟩
  obtain ⟨w, tr, read⟩ := trace_on order inc side obs
  have h₁ : s ∈ Set.Icc P.start P.stop := ⟨hs, hst.trans ht⟩
  have h₂ : t ∈ Set.Icc P.start P.stop := ⟨hs.trans hst, ht⟩
  have hst' := P.index_mono n hst
  have ht' := P.index_mono n ht
  rw [events]
  refine ⟨net_eq_sum tr read h₁ h₂ hst' ht', ?_⟩
  rw [(read t h₂).1, (read s h₁).1, (read t h₂).2, (read s h₁).2, sum_Ico_eq_sub _ hst']
  exact tr.interval hst' ht'

/-- H2 in the form used by FiniteStrips.WidthMatch.bounds. At each
ordinary time the prefix includes the whole simultaneous group. -/
theorem charges (source : R.source I = P.source n) :
    ∀ s t, P.start ≤ s → s < t → t ≤ P.stop →
      |(R.waves I t).net - (R.waves I s).net| ≤ R.source I ∧
      (R.waves I t).mass .w ≤ (R.waves I s).mass .w + R.source I := by
  obtain ⟨w, tr, read⟩ := trace_on order inc side obs
  refine StripCharges.charges tr read ((P.index_mono n).monotoneOn _) le_rfl ?_
  rw [source]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (P.index_le n P.stop))
    fun x _ _ => P.q_nonneg x

end Occurrences
end StripCharges
end PeriodicEuler
end
end
