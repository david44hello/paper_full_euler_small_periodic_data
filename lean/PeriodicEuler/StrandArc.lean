-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandEnd
public import PeriodicEuler.StrandRecord
public import PeriodicEuler.StrandSelect
public import PeriodicEuler.ArcEnd

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace UnitRuns.Full.EndPoint
open Localize
open PeriodicLift (canonical keep)
open Sound.SliceLink (arc project)
set_option autoImplicit false

private theorem strand_rosterAt (r : RunInput.Row) (w : Bool) :
    Cycle.Driver.End.rosterAt r (PassageWindow.family w) = r.signedFronts w := by
  cases w <;> rfl

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop)
    (clear : ∀ x, good x → p.clear w x) (I : Decay.Piece) (hi : tests good I)

include clear hi

/-- The final segments enumerate live names with multiplicity. At backward
level zero their canonical cuts agree with those of the physical fronts. -/
private theorem strandArc_sum (g : ℝ → ℝ) :
    (((h.rows n e).signedFronts w).map fun f =>
      if (f.x : Circle) ∈ arc w I then g f.σ else 0).sum =
    ∑ j ∈ ((p.strands w).live (strandCount h n e)).filter (fun j =>
      keep (canonical (p.division.slabs w) 0 ((p.strands w).anchor j)) I),
      g ((p.strands w).strength j) := by
  have avoid (i : Fin (h.rows n e).m) (x : ℝ) (hx : x ∈ ({I.1, I.2} : Set ℝ)) :
      project w x ≠ (((h.rows n e).front i).x : Circle) := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact (clear _ hi.2.1).1 n i
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (clear _ hi.2.2).1 n i
  have same := p.division.final_roster w t fans p.ordinary.flight.some
  dsimp only at same
  rw [add_sub_cancel, strand_rosterAt] at same
  refine (StrandSelect.selected_sum (p.division.slabs w) (r := h.rows n e)
    (a := w) avoid same g).symm.trans ?_
  rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finset.sum_filter, Finset.sum_eq_multiset_sum, strandCount, (p.strands w).final, Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro f hf
  have zero : f.i.val = 0 := (Multiset.mem_filter.mp hf).2
  have link := (p.division.strandLink t p.ordinary w f).same (p.division.lifted w) 0
  rw [zero, List.take_zero, Backward.elapsed] at link
  dsimp only [Function.comp_apply]
  rw [(p.strands w).strength_name, link]
  rfl

/-- The net on the terminal arc is the signed sum of selected live strands. -/
theorem strandArc_net :
    (ArcTransfer.rowWaves (h.rows n e) w I).net =
    ∑ j ∈ ((p.strands w).live (strandCount h n e)).filter (fun j =>
      keep (canonical (p.division.slabs w) 0 ((p.strands w).anchor j)) I),
      (p.strands w).strength j := by
  rw [ArcTransfer.rowWaves_net _ _ hi.1]
  exact p.strandArc_sum w good clear I hi id

/-- The principal mass on the terminal arc counts absolute strengths. -/
theorem strandArc_mass_w :
    (ArcTransfer.rowWaves (h.rows n e) w I).mass .w =
    ∑ j ∈ ((p.strands w).live (strandCount h n e)).filter (fun j =>
      keep (canonical (p.division.slabs w) 0 ((p.strands w).anchor j)) I),
      |(p.strands w).strength j| := by
  rw [ArcTransfer.rowWaves_mass_w _ _ p.front_injective hi.1]
  exact p.strandArc_sum w good clear I hi abs

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
