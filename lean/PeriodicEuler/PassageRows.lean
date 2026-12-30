-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageBand
public import PeriodicEuler.PoolContact

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace SourceSplit
open PrefixLink.CrossingGeometry ShortChoice.Sites
open InitialBoundary (orient)
open Width.LiveTransit (site_sum)
set_option autoImplicit false
variable {ι : Type} {n : ℕ} {D : Diagram} {m : ℝ} {r : Charge.Run}
    {v : Dense.Run ι} {J : Finset ι}

/-- A disjoint family read in the original spatial diagram. Use
local time in both orientations. The vertex numbering and charges
can be any implementation of the actual physical packets. -/
structure Survey (D : Diagram) (n : ℕ) (m : ℝ) (v : Dense.Run ι) (J : Finset ι) where
  r : Charge.Run
  time : ∀ i < n, r.time i = D.time (i+1)
  edit : ∀ i < n, (r.vertex i).Matches (D.event i)
  P : ι → Charge.Strip r
  source : ∀ j ∈ J, v.S j = (P j).source n
  cuts : ∀ x < n, Charge.Strip.DisjointAt J P x
  band : ∀ j, Band m (v.D j)
  apart : ∀ t, (J : Set ι).PairwiseDisjoint fun j => (band j).interior t
  incident : ∀ j ∈ J, ∀ i < n, (P j).cut i ≠ ∅ → (D.event i).k ≠ 0 →
    (band j).Hit (r.time i) (Int.fract (D.site i))

namespace Survey
variable (s : Survey D n m v J)

def selected (p : ℝ × ℕ) (j : ι) :=
  (Finset.range n).filter fun i =>
    Int.fract (D.site i) = p.1 ∧ (D.event i).k ≠ 0 ∧ (s.P j).cut i ≠ ∅ ∧
      (s.band j).Seen (s.r.time i) (orient (s.band j).w p.1 + (s.band j).shift p.1 p.2)

theorem times (lay : D.Layout n) (p : ℝ × ℕ) (j : ι) :
    InjOn s.r.time (s.selected p j) := by
  intro i hi l hl eq
  obtain ⟨hin,site,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨hln,same,_⟩ := Finset.mem_filter.mp hl
  have a := Finset.mem_range.mp hin
  have b := Finset.mem_range.mp hln
  rw [s.time i a,s.time l b] at eq
  exact lay.distinct i a l b (Prod.ext eq (site.trans same.symm))

def sweep (lay : D.Layout n) (p : ℝ × ℕ) (j : ι) : Passage n s.r.time (s.selected p j) :=
  passage (Finset.filter_subset _ _) (s.times lay p j)

def window (lay : D.Layout n) (tag : ι) (A K C H : ℝ) : Window ι ℝ where
  n := n
  event := D.event
  sound := D.history.sounds
  r := s.r
  P := s.P
  contacts := (Finset.range n).image fun i => Int.fract (D.site i)
  k i := signed (D.stage i .contact)
  contact i := if (D.event i).k ≠ 0 then some (Int.fract (D.site i)) else none
  family := D.primaryFast
  count := 2
  lo p j := (s.sweep lay p j).lo
  hi p j := (s.sweep lay p j).hi
  tip p side j := (s.sweep lay p j).tip side
  interval _ _ i := i
  point _ := tag
  bigger _ := tag
  A := A
  K := K
  c := C
  H := H

variable (lay : D.Layout n) (tag : ι) (A K C H : ℝ)

theorem hit (i : ℕ) (hi : i < n) (x : ℝ) :
    i ∈ (s.window lay tag A K C H).hits x ↔ Int.fract (D.site i) = x ∧ (D.event i).k ≠ 0 := by
  by_cases hk : (D.event i).k = 0 <;> simp [Window.hits,window,hi,hk]

theorem selected_hit (p : ℝ × ℕ) (j : ι) {i : ℕ} (hi : i ∈ s.selected p j) :
    i ∈ (s.window lay tag A K C H).hits p.1 := by
  obtain ⟨hn,x,k,_⟩ := Finset.mem_filter.mp hi
  exact (s.hit lay tag A K C H _ (Finset.mem_range.mp hn) _).mpr ⟨x,k⟩

theorem locate {j : ι} (hj : j ∈ J) {i : ℕ} (hi : i < n)
    (cut : (s.P j).cut i ≠ ∅) (k : (D.event i).k ≠ 0) :
    let w := s.window lay tag A K C H
    ∃ p ∈ w.passages, i ∈ w.hits p.1 ∧ (w.inside p j i ∨ ∃ side, w.tip p side j = i) := by
  let x := Int.fract (D.site i)
  obtain ⟨a,ha,seen⟩ := (s.band j).indices x |>.choose_spec _ (s.incident j hj i hi cut k)
  have mem : i ∈ s.selected (x,a) j :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,rfl,k,cut,seen⟩
  exact ⟨(x,a),Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,Finset.mem_range.mpr ha⟩,
    s.selected_hit lay tag A K C H _ _ mem,(s.sweep lay (x,a) j).covers _ mem⟩

theorem span (hc : 0 < m) (p : ℝ × ℕ) (j : ι) :
    let w := s.window lay tag A K C H
    m * w.length p j ≤ v.D j ∧ ∀ t ∈ Ioo (w.lo p j) (w.hi p j), p.1 ∈ (s.band j).interior t :=
  (s.sweep lay p j).control (s.band j) hc (v.width_nonneg j)
    p.1 ((s.band j).shift p.1 p.2) (fun _ h => (Finset.mem_filter.mp h).2.2.2.2)

theorem sections (hc : 0 < m) (d : Compete.Scene (s.window lay tag A K C H))
    (contact : d.contact = id) : Nonempty (d.Sections J) := by
  refine ⟨fun j => (s.band j).left,fun j => (s.band j).right,s.apart,?_⟩
  intro p _ j _ t ht
  rw [contact]
  exact (s.span lay tag A K C H hc p j).2 t ht

theorem tips (p : ℝ × ℕ) (j : ι) (pos : 0 < (s.window lay tag A K C H).length p j) :
    let w := s.window lay tag A K C H
    ∃ i ∈ w.hits p.1, ∃ l ∈ w.hits p.1, w.r.time i = w.lo p j ∧ w.r.time l = w.hi p j := by
  have lt := sub_pos.mp ((lt_max_iff.mp pos).resolve_right (lt_irrefl _))
  obtain ⟨left,right,first,last⟩ := (s.sweep lay p j).endpoints lt
  exact ⟨_,s.selected_hit lay tag A K C H _ _ left,_,s.selected_hit lay tag A K C H _ _ right,
    first,last⟩

end Survey
end SourceSplit

end PeriodicEuler
end
end
