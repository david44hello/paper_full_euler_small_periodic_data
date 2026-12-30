-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripCharges
public import PeriodicEuler.StripProduct
public import PeriodicEuler.InitialFans
public import PeriodicEuler.FiniteWidth
public import PeriodicEuler.Backward

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical
namespace PeriodicEuler
namespace StripIncidence

open PrefixLink.CrossingGeometry Family Diagram
open UnitInteractions (Event front mass)
open FiniteStrips (Run Apart)
open StripCharges (Occurrences)
open Decay (Piece)

/-! Assign a separate occurrence number between successive encounters,
even for a continuing w front. Each occurrence has one side test on the
terminal coordinates, with integer shifts for the other copies. When a
front arrives, every other arrival and each outgoing piece share its
test. At a birth every outgoing piece has its own test. -/

theorem one_sign {l : Finset ℕ} {σ : ℕ → ℝ}
    (eq : (∑ i ∈ l, |σ i|) = |∑ i ∈ l, σ i|) :
    (∀ i ∈ l, 0 ≤ σ i) ∨ (∀ i ∈ l, σ i ≤ 0) := by
  rcases le_total 0 (∑ i ∈ l, σ i) with h|h
  · rw [abs_of_nonneg h] at eq
    have zero : (∑ i ∈ l, (|σ i|-σ i)) = 0 := by rw [sum_sub_distrib,eq,sub_self]
    left
    intro i hi
    have le := single_le_sum (s := l) (f := fun j => |σ j|-σ j)
      (fun j _ => sub_nonneg.mpr (le_abs_self _)) hi
    linarith only [le,zero,abs_nonneg (σ i)]
  rw [abs_of_nonpos h] at eq
  have zero : (∑ i ∈ l, (|σ i|+σ i)) = 0 := by rw [sum_add_distrib,eq,neg_add_cancel]
  right
  intro i hi
  have le := single_le_sum (s := l) (f := fun j => |σ j|+σ j)
    (fun j _ => by linarith only [neg_le_abs (σ j)]) hi
  linarith only [le,zero,abs_nonneg (σ i)]

structure Record (d : Diagram) (n : ℕ) where
  family : Family
  moving : family = fast ∨ family = slow
  ε : ℝ
  positive : 0 < ε
  labels : ∀ i < n, d.Labels i
  output : ∀ i < n,
    d.output i (d.primary i) = front (d.event i).u ∧
    d.output i (d.secondary i) = InitialFans.outgoing ε |(d.event i).z| (d.event i).v
  live : ℕ → Finset ℕ
  σ : ℕ → ℝ
  arrives : ∀ i < n, ((live i \ live (i+1)).val.map σ) = d.input i family
  leaves : ∀ i < n, ((live (i+1) \ live i).val.map σ) = d.output i family
  side : ℕ → ℝ → Prop
  mono : ∀ f, Antitone (side f)
  shared : ∀ i < n, ∀ f ∈ live i \ live (i+1),
    ∀ g ∈ (live i \ live (i+1)) ∪ (live (i+1) \ live i), side f = side g

namespace Record
variable {d : Diagram} {i n : ℕ} {a b : ℝ} (h : Record d n)

def occ : Occurrences := ⟨h.live,h.σ,fun _ j => j⟩

theorem io (hi : i < n) :
    ((h.occ.incoming i).val.map h.σ = front (d.event i).x + front (d.event i).y ∧
      (∑ j ∈ h.occ.outgoing i, h.σ j) = (d.event i).u ∧
      (∑ j ∈ h.occ.outgoing i, |h.σ j|) = |(d.event i).u|) ∨
    ((h.occ.incoming i).val.map h.σ = front (d.event i).z ∧
      (∑ j ∈ h.occ.outgoing i, h.σ j) = (d.event i).v ∧
      (∑ j ∈ h.occ.outgoing i, |h.σ j|) = |(d.event i).v|) := by
  have arrival : (h.occ.incoming i).val.map h.σ = d.input i h.family := h.arrives i hi
  have escape : (h.occ.outgoing i).val.map h.σ = d.output i h.family := h.leaves i hi
  have sum : (∑ j ∈ h.occ.outgoing i, h.σ j) = (d.output i h.family).sum :=
    congrArg Multiset.sum escape
  have total : (∑ j ∈ h.occ.outgoing i, |h.σ j|) = mass (d.output i h.family) := by
    rw [← escape,mass,Multiset.map_map]; rfl
  rw [arrival,sum,total]
  have cases' : h.family = d.primary i ∨ h.family = d.secondary i := by
    cases ht : d.primaryFast i <;> simp only [primary,secondary,ht,↓reduceIte,Bool.false_eq_true]
    · exact h.moving.symm
    exact h.moving
  rcases cases' with hp|hs
  · left
    rw [hp]
    refine ⟨(h.labels i hi).xy,?_,(h.labels i hi).u.total⟩
    rw [(h.output i hi).1,front]
    split <;> simp_all
  right
  rw [hs]
  exact ⟨(h.labels i hi).z,by rw [(h.output i hi).2]; exact
    (InitialFans.outgoing_spec h.positive _ _).2,(h.labels i hi).v.total⟩

def vertex (i : ℕ) : Charge.Vertex :=
  if hi : i < n then {
    incoming := (h.occ.incoming i).val.map h.σ
    fan := h.occ.outgoing i
    σ := h.σ
    sign := one_sign (by
      rcases h.io hi with ⟨_,hv,hm⟩|⟨_,hv,hm⟩ <;> rw [hv,hm]) }
  else ⟨0,∅,h.σ,.inl (by simp)⟩

def run (h : Record d n) (a : ℝ) : Charge.Run where
  vertex := h.vertex
  time i := a+d.time (i+1)

theorem matchesEvent (hi : i < n) : (h.vertex i).Matches (d.event i) := by
  rw [vertex,dite_eq_left hi]
  rcases h.io hi with ⟨e,s,_⟩|⟨e,s,_⟩
  · exact .inl ⟨e,s⟩
  exact .inr ⟨e,s⟩

theorem incidence (hi : i < n) : h.occ.Incidence i (h.vertex i) := by
  rw [vertex,dite_eq_left hi]
  exact ⟨rfl,by simp [occ,Occurrences.outgoing],fun _ _ _ _ eq => eq,fun _ _ => rfl⟩


/-- A crossing test in one fixed lift. The side convention at ties is
already part of the split point, and shifts of the terminal coordinates
range over all copies. -/
def crosses (I : Piece) (f : ℕ) (k : ℤ) :=
  h.side f (I.1 - k) ∧ ¬h.side f (I.2 - k)

def keep (I : Piece) (f : ℕ) := ∃ k, h.crosses I f k

theorem keep_eq {f g : ℕ} (I : Piece) (same : h.side f = h.side g) :
    h.keep I f ↔ h.keep I g := by simp only [keep,crosses,same]

theorem only_one {I J : Piece} {f : ℕ} (hap : Apart I J) (hi : h.keep I f) :
    ¬ h.keep J f := by
  obtain ⟨k,hk,hk'⟩ := hi
  rintro ⟨l,hl,hl'⟩
  have hc := hap (k-l)
  rw [Int.cast_sub] at hc
  rcases hc with c|c
  · exact hk' (h.mono f (by linarith only [c] : I.2-k ≤ J.1-l) hl)
  exact hl' (h.mono f (by linarith only [c] : J.2-l ≤ I.1-k) hk)

theorem unique {I : Piece} {f : ℕ} {k l : ℤ} (hs : FiniteStrips.Short I)
    (hk : h.crosses I f k) (hl : h.crosses I f l) : k = l := by
  rcases lt_trichotomy k l with ht|eq|ht
  · have diff : (k:ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_of_lt ht
    exact (hl.2 (h.mono f (by linarith only [diff,hs.2] : I.2-l ≤ I.1-k) hk.1)).elim
  · exact eq
  have diff : (l:ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt ht
  exact (hk.2 (h.mono f (by linarith only [diff,hs.2] : I.2-k ≤ I.1-l) hl.1)).elim

def head (i : ℕ) : ℕ :=
  if hp : (h.occ.incoming i).Nonempty then (h.occ.incoming i).min' hp else 0

theorem head_mem (hp : (h.occ.incoming i).Nonempty) : h.head i ∈ h.occ.incoming i := by
  rw [head,dite_eq_left hp]
  exact min'_mem _ _

def carrier (i : ℕ) (j : Charge.Label) := j.getD (h.head i)

def strip (a b : ℝ) (I : Piece) : Charge.Strip (h.run a) where
  start := a
  stop := b
  translate i j := if hp : h.keep I (h.carrier i j) then some hp.choose else none

theorem cut (I : Piece) (j : Charge.Label) :
    j ∈ (h.strip a b I).cut i ↔
      j ∈ (h.vertex i).labels ∧ (h.run a).time i ∈ Ico a b ∧ h.keep I (h.carrier i j) := by
  by_cases hp : h.keep I (h.carrier i j) <;>
    rw [Charge.Strip.cut, Finset.mem_filter] <;> simp [strip,run,hp,Set.mem_Ico]

theorem disjoint {I J : Piece} (hap : Apart I J) (i : ℕ) :
    Disjoint ((h.strip a b I).cut i) ((h.strip a b J).cut i) := by
  refine Finset.disjoint_left.mpr fun j hi hj => ?_
  exact h.only_one hap ((h.cut I j).mp hi).2.2 ((h.cut J j).mp hj).2.2

theorem assigned (hi : i < n) (time : (h.run a).time i ∈ Ico a b) (I : Piece) :
    h.occ.Assigned (h.keep I) (h.strip a b I) i := by
  have empty : (h.vertex i).incoming = 0 ↔ ¬(h.occ.incoming i).Nonempty := by
    simp [vertex,hi,Finset.not_nonempty_iff_eq_empty]
  have whole : none ∈ (h.strip a b I).cut i ↔
      (h.occ.incoming i).Nonempty ∧ h.keep I (h.head i) := by
    rw [h.cut I none]
    by_cases hp : (h.occ.incoming i).Nonempty
    · simp [carrier,Charge.Vertex.labels,mt empty.mp (not_not.mpr hp),time,hp]
    simp [carrier,Charge.Vertex.labels,empty.mpr hp,hp]
  constructor
  · intro f hf
    rw [whole]
    have hp : (h.occ.incoming i).Nonempty := ⟨f,hf⟩
    exact (h.keep_eq I (h.shared i hi f hf _ (Finset.mem_union_left _ (h.head_mem hp)))).trans
      ⟨fun he => ⟨hp,he⟩,And.right⟩
  intro j hj
  change j ∈ (h.vertex i).fan at hj
  change h.keep I j ↔ j ∈ (h.vertex i).selected ((h.strip a b I).cut i)
  by_cases hm : (h.vertex i).incoming = 0
  · rw [Charge.Vertex.selected,ite_eq_left hm,Finset.mem_filter,h.cut I (some j)]
    simp [Charge.Vertex.labels,hm,hj,time,carrier]
  have hp := not_not.mp (mt empty.mpr hm)
  have out : j ∈ h.occ.outgoing i := by simpa only [vertex,dite_eq_left hi] using hj
  have eq := h.keep_eq I (h.shared i hi _ (h.head_mem hp) _ (Finset.mem_union_right _ out))
  rw [Charge.Vertex.selected,ite_eq_right hm]
  by_cases hj' : h.keep I j <;> simp [whole,hp,hj,eq,hj']



theorem ordered (lay : d.Layout n) (a : ℝ) :
    MonotoneOn (h.run a).time (Set.Iio n) := by
  intro i _ j hj hij
  exact add_le_add le_rfl (lay.time_le (Nat.succ_le_succ hij) hj)

def stage (a b : ℝ) (t : ℝ) := (h.strip a b (0,0)).index n t

/-- The test for a live w front is fixed during its entire life. A
geometric record need only identify the side of one representative.
The other copies follow by applying the test at the shifted endpoint. -/
structure Read (R : Run) (a b : ℝ) (eligible : Piece → Prop) : Prop where
  side : ∀ t ∈ Set.Icc a b, ∀ j ∈ h.live (h.stage a b t), R.right t j = h.side j
  net : ∀ I, eligible I → ∀ t ∈ Set.Icc a b,
    (R.waves I t).net = ∑ f ∈ h.occ.sectionAt R I (h.stage a b t) t, h.σ f
  variation : ∀ I, eligible I → ∀ t ∈ Set.Icc a b,
    (R.waves I t).mass .w = ∑ f ∈ h.occ.sectionAt R I (h.stage a b t) t, |h.σ f|
  source : ∀ I, eligible I → R.source I = (h.strip a b I).source n

variable {h} {R : Run} {eligible : Piece → Prop} {I : Piece}

theorem Read.observed (r : h.Read R a b eligible) (hi : eligible I) :
    h.occ.Observed (h.keep I) R I a b ((h.strip a b I).index n) := by
  refine ⟨?_,r.net I hi,r.variation I hi⟩
  intro t ht f hf
  change (∃ k : ℤ, R.right t f (I.1-k) ∧ ¬ R.right t f (I.2-k)) ↔ _
  rw [r.side t ht f hf]; rfl

theorem Read.charges (r : h.Read R a b eligible) (lay : d.Layout n)
    (hi : eligible I) : R.HasCharges I a b := by
  exact StripCharges.Occurrences.charges (h.ordered lay a)
    (fun _ hx _ => h.incidence hx) (fun _ hx ht => h.assigned hx ht I)
    (r.observed hi) (r.source I hi)

end Record

/-- One actual row of both sound families. Counting the selected
occurrences on the row recovers the mass assigned to the section. -/
structure Section (R : Run) (t : ℝ) (w : Multiset ℝ) (eligible : Piece → Prop) where
  live : Finset ℕ
  σ : ℕ → ℝ
  row : live.val.map σ = w
  amount : ∀ I, eligible I → (R.waves I t).V =
    ∑ f ∈ live.filter (· ∈ R.fronts I t), |σ f|

variable {R : Run} {eligible : Piece → Prop}

def Section.trace {w : Multiset ℝ} {t : ℝ} (h : Section R t w eligible)
    (side : ∀ j, Antitone (R.right t j)) :
    Sound.Trace w eligible (fun I => (R.waves I t).V) where
  fronts := h.live
  strength := h.σ
  list := h.row
  take I := h.live.filter (· ∈ R.fronts I t)
  sub _ _ := Finset.filter_subset _ _
  value := h.amount
  apart _ _ _ _ dis := Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (FiniteStrips.Run.no_common side dis)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

namespace Record

variable {d : Diagram} {n : ℕ} {a b : ℝ} {h : Record d n} {b₀ k v : ℝ} {p : Sound.Coefficients}

def fronts (r : h.Read R a b eligible)
    (ctl : StripProduct.Control d n (2*b₀) (2*k+b₀^2) v p.solver)
    (side : ∀ t j, Antitone (R.right t j))
    (start : Section R a (d.history.sounds 0) eligible)
    (last : Section R b (d.history.sounds n) eligible) :
    Sound.Fronts p b₀ k R a b eligible := by
  let y := d.toRun n (fun _ => 0) 0
  have read : d.Reads y := d.reads_toRun _ _ _
  have cap : ∀ i ≤ y.last, y.Fits (2*b₀) (2*k+b₀^2) i := ctl.caps
  have phys := Diagram.physical ctl.layout ctl.labels read
  exact {
    history := d.history
    n := n
    prefixData := phys.unitPrefix le_rfl cap ctl.solver
    schedules := Diagram.schedules ctl.layout read (le_refl n) cap ctl.labels
      (ctl.positive.trans_le ctl.speed) (fun i hi _ => ⟨v,ctl.positive,ctl.motion i hi⟩)
    vertices := h.run a
    matchesEvent := fun _ hi => h.matchesEvent hi
    strip := h.strip a b
    source := r.source
    separate := fun _ _ _ _ hap i _ => h.disjoint hap i
    left := start.trace (side a)
    right := last.trace (side b) }


end Record
end StripIncidence
end PeriodicEuler
end
end
