-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Drift
public import PeriodicEuler.CrossingGeometry

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace ContactRoster
open PrefixLink.CrossingGeometry Crossings UnitInteractions
open Family
open EntropyStep (Jump)
open scoped Classical

variable {D : Diagram} {i n j : ℕ}

/-- Sum the signed jumps of only the stationary fronts up to x.
Projecting to the half-open period puts the seam at one. -/
def read (x : ℝ) (f : Front) :=
  if periodLift (f.x : Circle) ≤ x then f.σ else 0

def partialSum (s : List Front) (x : ℝ) := (s.map (read x)).sum

theorem read_rep (x : ℝ) (f : Front) : read x f.rep = read x f := by
  have he : ((Int.fract f.x : ℝ) : Circle) = (f.x : Circle) := by
    apply QuotientAddGroup.eq.mpr
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨⌊f.x⌋,?_⟩
    simp only [Int.fract,zsmul_eq_mul,mul_one]
    ring
  simp only [read,Front.rep,he]

theorem partial_rep (s : List Front) (x : ℝ) :
    partialSum (s.map Front.rep) x = partialSum s x := by
  simp only [partialSum,List.map_map,Function.comp_def,read_rep]

theorem same {s t : List Front} (h : Same s t) (x : ℝ) : partialSum s x = partialSum t x := by
  rw [← partial_rep s,← partial_rep t]
  exact (List.Perm.map (read x) h).sum_eq

theorem packet_sum (x y k : ℝ) (l : List ℝ) (s : List Front)
    (hl : (l : Multiset ℝ) = front k) :
    partialSum (packet y l ++ s) x = (if periodLift (y : Circle) ≤ x then k else 0) +
      partialSum s x := by
  have add : l.sum = k := by
    change Multiset.sum (l : Multiset ℝ) = k
    rw [hl,front]
    split <;> simp_all
  simp only [partialSum,List.map_append,List.sum_append,packet,List.map_map,Function.comp_def]
  congr 1
  by_cases hy : periodLift (y : Circle) ≤ x
  · simpa [read,hy] using add
  simp [read,hy]

/-- Between consecutive replacements, contact tracks do not move. -/
def Fixed (D : Diagram) (n : ℕ) : Prop :=
  ∀ i < n, ∀ f ∈ D.paths i contact, f.x (D.dt i) = f.x 0

theorem step (layout : D.Layout n) (still : Fixed D n) (hi : i < n)
    (lab : D.Labels i) (x : ℝ) :
    partialSum (D.stage (i+1) contact) x - partialSum (D.stage i contact) x =
      if periodLift (D.site i : Circle) ≤ x then (D.event i).l - (D.event i).k else 0 := by
  have eq : D.start i contact = D.finish i contact := by
    apply List.map_congr_left
    intro f hf
    simp only [snapshot,still i hi f hf]
  rw [← same (layout.after hi contact),same (layout.launch i hi contact).same,eq,
    same (D.before i contact),Change.before,Change.after,
    packet_sum _ _ _ _ _ lab.l,packet_sum _ _ _ _ _ lab.k]
  split <;> ring

def contacts (p : RunInput.Row) : List Front :=
  (List.ofFn fun i => (⟨(p.front i).x, Drift.stationary (p.front i)⟩ : Front)).filter
    (fun f => decide (f.σ ≠ 0))

theorem sum_filter (l : List Front) (x : ℝ) :
    partialSum (l.filter (fun f => decide (f.σ ≠ 0))) x = partialSum l x := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    by_cases he : f.σ = 0
    · simp [partialSum] at ih
      simpa [partialSum,he,read] using ih
    · simp [partialSum] at ih
      simp [partialSum,he,ih]

theorem trace (p : RunInput.Row) (x : ℝ) :
    partialSum (contacts p) x = Jump.trace (Drift.jumps p Drift.stationary) x := by
  rw [contacts,sum_filter]
  simp only [partialSum, Jump.trace, Drift.jumps, List.map_ofFn, Function.comp_def, read]

/-- No cumulative mass or contact-change estimate is supplied.
The endpoints identify the same signed contact records up to permutation. -/
def history {p q : RunInput.Row} (layout : D.Layout n) (still : Fixed D n)
    (lab : ∀ i < n, D.Labels i) (hj : j ≤ n)
    (start : Same (D.stage 0 contact) (contacts p))
    (finish : Same (D.stage j contact) (contacts q)) :
    Drift.Contacts D.history p q j where
  y i := D.site i
  mass i := partialSum (D.stage i contact)
  start x _ := (same start x).trans (trace p x)
  finish x _ := (same finish x).trans (trace q x)
  step i hi x _ := step layout still (hi.trans_le hj) (lab i (hi.trans_le hj)) x

end ContactRoster
end PeriodicEuler
end
end
