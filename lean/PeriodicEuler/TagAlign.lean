-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagRows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle PeriodicEuler.Cycle.TagRows FreeFlight PrefixLink.CrossingGeometry
open Finiteness TransverseGeneration Crossings
open scoped Classical

private theorem sample_bystanders (x t : ℝ) (l : List Lane) :
    sample t (Marks.bystanders x t l) = remove x (sample t l) := by
  simp [sample, remove, Marks.bystanders, List.filter_map, Function.comp_def,
    Marks.frame, atSite, snapshot, Front.rep, Int.fract_fract]
  congr 1

private theorem forall₂_of_sample {l r : List Lane} {t : ℝ}
    {R : Lane → Lane → Prop}
    (h : sample t l = sample 0 r)
    (step : ∀ a b : Lane,
      (a.1, (snapshot t a.2).rep) = (b.1, (snapshot 0 b.2).rep) → R a b) :
    List.Forall₂ R l r := by
  unfold sample at h
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons b r => simp at h
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons (step a b h.1) (ih (r := r) h.2)

theorem Cycle.TagRows.aligned {l r : List Lane} {x T : ℝ}
    (rot : ∃ n, (remove x (sample T l)).rotate n = remove x (sample 0 r)) :
    Marks.Aligned T (Marks.bystanders x T l) (Marks.bystanders x 0 r) := by
  obtain ⟨n, hn⟩ := rot
  rw [← sample_bystanders, ← sample_bystanders] at hn
  have hrot : sample T ((Marks.bystanders x T l).rotate n) =
      sample 0 (Marks.bystanders x 0 r) := by
    simpa only [sample, List.map_rotate] using hn
  unfold Marks.Aligned
  rw [List.rotate_eq_drop_append_take_mod] at hrot
  refine ⟨_, _, (List.take_append_drop _ _).symm, forall₂_of_sample hrot ?_⟩
  intro a b hab
  simp [Marks.frame, snapshot, Front.rep] at hab ⊢
  grind

end PeriodicEuler
end
end
