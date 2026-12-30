-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleErrors

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Ticket

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {F : Scene ℕ} {x y : Memory} {n i : ℕ} {t : ℝ} {s : Pending}

namespace Ticket

/-- Only entries without a physical family contribute to the initial error. -/
theorem initialError_nonneg (x : Memory) (i : ℕ) : 0 ≤ initialError x i := by
  unfold initialError
  split
  · apply List.sum_nonneg
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have kind : e.kind = none := by simpa using (List.mem_filter.mp he).2
    rw [Entry.strength, kind]
    exact dist_nonneg
  · exact le_rfl

/-- Earlier crossings keep their tags because their preceding tickets are unchanged. -/
theorem visits_prefix (p : A.tracker.Prefix 1 n t x F s) (sub : y.log <+: x.log) (i : ℕ) :
    visits y i <+: visits x i := by
  have h := Clock.prefix_history p
  have short : History A t y F s :=
    ⟨fun e he => h.valid e (sub.subset he), h.order.sublist sub.sublist,
      fun e he => h.past e (sub.subset he), h.started,
      fun a ha e he => h.available a ha e (sub.subset he)⟩
  have keep : visits y i = (mixed y).filter (fun e => decide (mixedTag x e = i)) := by
    apply List.filter_congr
    intro e he
    obtain ⟨r, split⟩ := split_prior short he
    obtain ⟨l, eq⟩ := sub
    have full : x.log = prior y e ++ e :: (r ++ l) := by
      rw [← eq, split, List.append_assoc, List.cons_append]
    have same : mixedTag x e = mixedTag y e := by
      rw [mixedTag, prior_eq h full]
      rfl
    rw [same]
  rw [keep]
  exact (sub.filter (fun e => !e.physical)).filter _

private theorem peak_mono {l r : List Ticket} (sub : l <+: r) (K start : ℝ) :
    (errorPath K start l).peak ≤ (errorPath K start r).peak := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have le : k ≤ l.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have same : (errorPath K start l).size k = (errorPath K start r).size k := by
    cases k with
    | zero => rfl
    | succ k =>
      have hl : k < l.length := le
      simp only [errorPath, dite_eq_left hl, dite_eq_left (hl.trans_le sub.length_le),
        sub.getElem hl]
  rw [same]
  exact Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (le.trans sub.length_le)))

end Ticket

namespace Clock

theorem err_peak_nonneg (A : Clock m) (x : Memory) (i : ℕ) : 0 ≤ (A.err x i).peak :=
  (initialError_nonneg x i).trans
    (Finset.le_sup' (A.err x i).size (Finset.mem_range.mpr (Nat.succ_pos _)))

theorem err_nonneg (A : Clock m) (x : Memory) :
    0 ≤ ∑ i ∈ Finset.range x.size, (A.err x i).peak :=
  Finset.sum_nonneg fun i _ => A.err_peak_nonneg x i

theorem err_peak_mono (p : A.tracker.Prefix 1 n t x F s) (sub : y.log <+: x.log)
    (hi : i < y.size) : (A.err y i).peak ≤ (A.err x i).peak := by
  have steps := sub.filter Ticket.physical
  have hx : i < x.size := hi.trans_le steps.length_le
  have eq : y.atStep i hi = x.atStep i hx := steps.getElem hi
  rw [err, err, initialError, dite_eq_left hi, initialError, dite_eq_left hx, eq]
  exact Ticket.peak_mono (visits_prefix p sub i) _ _

/-- Extending a log preserves each earlier peak as a lower bound and adds
only nonnegative terms for newly recorded physical tickets. -/
theorem err_mono (p : A.tracker.Prefix 1 n t x F s) (sub : y.log <+: x.log) :
    (∑ i ∈ Finset.range y.size, (A.err y i).peak) ≤
      ∑ i ∈ Finset.range x.size, (A.err x i).peak := by
  have size : y.size ≤ x.size := (sub.filter Ticket.physical).length_le
  exact (Finset.sum_le_sum fun i hi => err_peak_mono p sub (Finset.mem_range.mp hi)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono size)
      (fun i _ _ => A.err_peak_nonneg x i))

end Clock

end Cycle
end PeriodicEuler
end
end
