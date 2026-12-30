-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripBudget
public import PeriodicEuler.StripMoves
public import PeriodicEuler.StripProduct

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace StripLoad
open AssignedStrips StripMoves
open EntropyStep (Factors)

variable {D : Run} {k : Factors} {σ : Segment D → ℝ} {L : List (Item D)}
  {h : Joins D} {ι ℓ : Type} {u : Dense.Run ι}

/-- The restriction by computed owners agrees with the geometric
initial cross-section, including distinct pieces of a single fan. -/
theorem first (h : Joins D) (P : Index D) (σ : Segment D → ℝ) :
    Merges.mass (firstTrace h σ P) = ∑ s ∈ initialSection D P.val, |σ s| := by
  have eq : StripMoves.restrict h P (initial D) = (initialSection D P.val).val := by
    unfold StripMoves.restrict initial initialSection initialFronts segments
    simp only [Finset.filter_val]
    have hp : (fun f : Segment D => owner h f = P) =
        (fun f => Below D f.top P.val) := funext fun f => propext (owner_iff h f P)
    simp only [hp]
    rfl
  rw [Merges.mass, firstTrace, eq, Multiset.map_map]
  rfl

/-- An event index in the period account for each point of nonzero
net change below a given terminal. The sign is irrelevant, so a
reflected diagram can use the same convention for the crossing list. -/
def points (s : Schedule σ L) (P : Index D) :=
  (s.moves.map Row.point).toFinset.erase P.val

def delta (h : Joins D) (s : Schedule σ L) (P : Index D) (X : Point) :=
  net σ X (StripMoves.restrict h P (inputs s.moves)) (StripMoves.restrict h P (outputs s.moves))

def active (h : Joins D) (s : Schedule σ L) (P : Index D) :=
  (points s P).filter fun X => delta h s P X ≠ 0

def terminal (P : Index D) : ↥(terminals D) := ⟨P.val,(Finset.mem_filter.mp P.property).1⟩

structure Match (h : Joins D) (s : Schedule σ L) (P : Index D)
    {r : Charge.Run} (q : Charge.Strip r) (n : ℕ) where
  event : Point → ℕ
  time : ∀ X ∈ active h s P, event X < n
  unique : Set.InjOn event (active h s P : Set Point)
  value : ∀ X ∈ active h s P, |delta h s P X| = q.q (event X)

theorem Match.le {s : Schedule σ L} {P : Index D} {r : Charge.Run} {q : Charge.Strip r}
    {n : ℕ} (m : Match h s P q n) (coh : Coherent σ s.moves) :
    s.total h P ≤ (∑ f ∈ initialSection D P.val, |σ f|) + q.source n := by
  rw [s.total_eq h P coh, first]
  apply add_le_add_right
  change ∑ X ∈ points s P, |delta h s P X| ≤ _
  have zero : ∑ X ∈ active h s P, |delta h s P X| = ∑ X ∈ points s P, |delta h s P X| :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro X hx hm
      simp only [active, Finset.mem_filter, hx, true_and, not_ne_iff] at hm
      exact abs_eq_zero.mpr hm)
  rw [← zero, Finset.sum_congr rfl m.value, ← Finset.sum_image m.unique]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => q.q_nonneg i)
  intro i hi
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (m.time _ hX)

/-- One incidence assignment, a chronological list of replacements,
and the motions of the partners. None of the three aggregate budget
inequalities or the ordered merger chain are hypotheses. -/
structure Family (h : Joins D) (σ : Segment D → ℝ) (L : List (Item D))
    (k : Factors) (u : Dense.Run ι) where
  labels : TerminalLabels D u
  Partner : Type
  w : SourceSplit.Window ι Partner
  J : Finset ι
  account : w.Accounting u J
  initial : (initialFronts D).val.map σ ≤ w.sound 0
  section_eq : ∀ P, u.V (labels.label P) = ∑ f ∈ initialSection D P.val, |σ f|
  source_eq : ∀ P, u.S (labels.label P) = (w.P (labels.label P)).source w.n
  incidence : labels.Incidence w
  cap : 2 * w.A ≤ k.massCap
  schedule : Schedule σ L
  coherent : Coherent σ schedule.moves
  placed : ∀ P, Match h schedule P (w.P (labels.label (terminal P))) w.n
  crossings : StripProduct.Geometry h σ L (labels.stripMass σ w) k

namespace Family
variable (f : Family h σ L k u)

theorem mass (P : Index D) :
    f.schedule.total h P ≤ f.labels.stripMass σ f.w P.val := by
  have hm := (f.placed P).le f.coherent
  rw [TerminalLabels.stripMass, dite_eq_left (show P.val ∈ terminals D from (terminal P).property)]
  exact hm

def estimates : Estimates h σ L k u.ε u.W :=
  Estimates.of_window f.labels f.account f.initial f.section_eq f.source_eq f.incidence f.cap
    (lastTrace σ) (fun P => f.schedule.history h P (f.mass P))
    (fun P => ⟨f.schedule.contact_wave h P (f.mass P), f.crossings.contacts P⟩)
    (fun P => ⟨f.schedule.opposite_wave h P (f.mass P), f.crossings.opposite P⟩)

theorem present {a : Segment D} {P : Index D} (he : P.val = a.top) :
    σ a ∈ f.estimates.last P := StripMoves.present he

end Family
end StripLoad
end PeriodicEuler
end
end
