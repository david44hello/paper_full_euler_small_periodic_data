-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotReading
public import PeriodicEuler.StrandInside
public import PeriodicEuler.StrandSelect
public import PeriodicEuler.ArcRoster

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace UnitRuns.Full.EndPoint
open Localize Crossings
open InitialBoundary (orient)
open PeriodicLift (canonical keep)
set_option autoImplicit false

/-- Changing the representative or reversing the roster preserves the sum.
The zero weights omitted by signedFronts contribute nothing. -/
private theorem slot_roster_sum (ds : List Backward.Slab) (u : ℝ) (w : Bool)
    (I : Decay.Piece) (r : RunInput.Row) {l : List Front}
    (same : Same l (if w then r.signedFronts w else mirrorFronts (r.signedFronts w)))
    (F : ℝ → ℝ) (hF : F 0 = 0) :
    (l.map fun f => if keep (canonical ds 0 ⟨u, f.x⟩) I then F f.σ else 0).sum =
      ∑ i : Fin r.m, if keep (canonical ds 0 ⟨u, orient w (r.front i).x⟩) I
        then F (r.weight w i) else 0 := by
  have fract (x : ℝ) : canonical ds 0 ⟨u, Int.fract x⟩ = canonical ds 0 ⟨u, x⟩ := by
    simpa only [PeriodicLift.Anchor.add, Int.fract_add_floor] using
      (PeriodicLift.canonical_add ds 0 ⟨u, Int.fract x⟩ ⌊x⌋).symm
  let term (f : Front) := if keep (canonical ds 0 ⟨u, f.x⟩) I then F f.σ else 0
  have eq := (List.Perm.map term same).sum_eq
  simp only [List.map_map, Function.comp_def, term, Front.rep, fract] at eq
  let g (f : Front) := if keep (canonical ds 0 ⟨u, orient w f.x⟩) I then F f.σ else 0
  have oriented (s : List Front) :
      ((if w then s else mirrorFronts s).map term).sum = (s.map g).sum := by
    cases w
    · simp only [Bool.false_eq_true, ite_false, mirrorFronts, List.map_reverse, List.map_map]
      exact (List.reverse_perm _).sum_eq
    rfl
  refine eq.trans ((oriented _).trans ?_)
  have zero (f : Front) : (if f.σ ≠ 0 then g f else 0) = g f := by
    by_cases hf : f.σ = 0
    · simp [g, hf, hF]
    exact ite_eq_left hf
  let row := List.ofFn fun i => (⟨(r.front i).x, r.weight w i⟩ : Front)
  have sum := List.sum_map_ite (fun f : Front => f.σ ≠ 0) g (fun _ => 0) row
  simpa only [zero, List.sum_map_zero, add_zero, row, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, RunInput.Row.signedFronts] using sum.symm

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) (I : Decay.Piece) {v : ℝ}
    (i : Fin p.division.grid.size)

/-- Follow the named strand from the top of the backward slab to time v. -/
private theorem slot_canonical (hv : v-t ∈ p.division.grid.cell i)
    (f : AssignedStrips.Segment (p.division.charts w))
    (hf : f ∈ p.division.middleSegments w i) :
    canonical (p.division.slabs w) 0 ((p.strands w).anchor ((p.strands w).name f)) =
      canonical (p.division.slabs w) 0
        ⟨e-v, f.f.pos (p.division.grid.cut (i.val+1) - (v-t))⟩ := by
  have level := (p.division.mem_middleSegments w i).mp hf
  have idx := (p.division.cellIndex_eq_iff w f i).mpr level
  have mem : f.f ∈ f.chart.slab.fs := f.mem
  rw [p.division.segment_chart w f, idx, p.division.chart_slab] at mem
  have time : p.division.grid.cut (i.val+1) - (v-t) ∈ Ioo 0 (p.division.lifts i w).slab.T := by
    rw [(p.division.lifts i w).length]
    exact ⟨sub_pos.mpr hv.2, sub_lt_sub_left hv.1 _⟩
  have path := PeriodicLift.Link.interior (p.division.slabs_split w i) mem f.wave time
  have start := p.division.strandLink t p.ordinary w f
  rw [level] at start
  have link := (start.trans path.symm).same (p.division.lifted w) 0
  rw [p.division.elapsed_take_rev, show e-t - p.division.grid.cut (i.val+1) +
    (p.division.grid.cut (i.val+1) - (v-t)) = e-v by ring] at link
  exact link

/-- In an open cell the principal strand total is the sum over physical
fronts selected by the two transported cuts, with their side flags intact. -/
theorem slotPrincipal (hv : v-t ∈ p.division.grid.cell i) (F : ℝ → ℝ) (hF : F 0 = 0) :
    p.total w I ((h.run n).stage v).val F =
      ∑ j : Fin (h.rows n v).m,
        if ∃ k : ℤ, Backward.Inside
          (PeriodicLift.split (p.division.slabs w) (e-v) (AssignedStrips.lo I.1))
          (PeriodicLift.split (p.division.slabs w) (e-v) (AssignedStrips.lo I.2))
          (orient w ((h.rows n v).front j).x + k)
        then F ((h.rows n v).weight w j) else 0 := by
  have same := p.division.middle_roster w i t fans hv
  have roster (r : RunInput.Row) :
      Cycle.Driver.End.rosterAt r (PassageWindow.family w) = r.signedFronts w := by
    cases w <;> rfl
  dsimp only at same
  rw [add_sub_cancel, roster] at same
  have sum := slot_roster_sum (p.division.slabs w) (e-v) w I (h.rows n v) same F hF
  refine Eq.trans ?_ (sum.trans ?_)
  · have live := p.division.middle_live t w p.ordinary i hv
    rw [show t+(v-t) = v from add_sub_cancel _ _] at live
    rw [total, selected, Finset.sum_filter, Finset.sum_eq_multiset_sum, live, Multiset.map_map,
      Cycle.Driver.End.Division.middleRoster, List.map_map, ← Multiset.sum_coe,
      ← Multiset.map_coe, Multiset.coe_toList]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro f hf
    dsimp only [Function.comp_apply]
    rw [(p.strands w).strength_name, p.slot_canonical w i hv f hf]
  simp only [PeriodicLift.canonical_keep]
  simp only [keep, PeriodicLift.crosses_iff, sub_zero]

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
