-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TerminalTip
public import PeriodicEuler.WallCharge
public import PeriodicEuler.TerminalLedger

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
open AssignedStrips (terminals mem_terminals initialSection Below)
open Cycle.SlabMoves (incoming outgoing mem_outgoing)
open TerminalCharge (code extend_code Site)
set_option autoImplicit false

/-- Reindex the outgoing multiset before summing. A packet uses one test
for the whole vertex, while a birth tests each segment separately. -/
private theorem charge_reindex {α : Type} {v u : Charge.Vertex} {C B : Finset Charge.Label}
    {F : Multiset α} {name tag : α → ℕ}
    (arr : v.incoming = u.incoming)
    (left : v.fan.val = F.map name) (right : u.fan.val = F.map tag)
    (strength : v.σ ∘ name = u.σ ∘ tag)
    (packet : v.incoming ≠ 0 → (none ∈ C ↔ none ∈ B))
    (birth : v.incoming = 0 → ∀ f ∈ F, name f ∈ v.fan → tag f ∈ u.fan →
      (some (name f) ∈ C ↔ some (tag f) ∈ B)) :
    v.charge C = u.charge B := by
  by_cases h : v.incoming = 0
  · have hu := arr.symm.trans h
    have fan : v.outputs C = u.outputs B := by
      simp only [Charge.Vertex.outputs, Charge.Vertex.selected, h, hu, ite_true,
        Finset.filter_val, left, right, Multiset.filter_map, Multiset.map_map, strength]
      apply congrArg (Multiset.map (u.σ ∘ tag))
      apply Multiset.filter_congr
      intro f hf
      apply birth h f hf
      · rw [← Finset.mem_val, left]
        exact Multiset.mem_map_of_mem _ hf
      rw [← Finset.mem_val, right]
      exact Multiset.mem_map_of_mem _ hf
    simp only [Charge.Vertex.charge, Charge.Vertex.change, fan, Charge.Vertex.inputs, h, hu, ite_self]
  have hu : u.incoming ≠ 0 := arr ▸ h
  simp only [Charge.Vertex.charge, Charge.Vertex.change, Charge.Vertex.inputs,
    Charge.Vertex.outputs, Charge.Vertex.selected, arr, hu, ite_false, packet h]
  by_cases take : none ∈ B
  · simp only [take, ite_true, left, right, Multiset.map_map, strength]
  simp [take]

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool) (P : ↥(terminals (a.q.charts w)))

/-- Each launch name is tested on the first segment of its strand. -/
theorem point_initial :
    a.initial w (a.q.poolPoint w P.val) =
      ∑ f ∈ initialSection (a.q.charts w) P.val, |a.q.strength w f| := by
  rw [initial, record, a.q.pool_launch, initialSection]
  refine Finset.sum_congr (Finset.filter_congr ?_) (fun _ _ => rfl)
  intro f hf
  apply a.point_keep w P f
  have foot : f.foot.level = (a.q.charts w).length := (Finset.mem_filter.mp hf).2
  rw [foot, a.q.length_charts]
  obtain ⟨g, hg⟩ := (mem_terminals.mp P.property).1
  rw [← hg]
  have lt := a.q.segment_level w g
  exact a.q.date_strictAntiOn lt.le (Set.mem_Iic.mpr le_rfl) lt

local notation "D" => a.q.charts w

private theorem point_vertex (i : z.PrefixIndex a.s b) :
    ((a.run w).vertex i).incoming = (incoming D (a.q.point w (z.edit i))).map (a.q.strength w) ∧
    ((a.run w).vertex i).fan.val = (outgoing D (a.q.point w (z.edit i))).map (a.book w).name ∧
    ((a.run w).vertex i).σ ∘ (a.book w).name = a.q.strength w := by
  have sign : (a.book w).strength ∘ (a.book w).name = a.q.strength w :=
    funext (a.book w).strength_name
  simp only [run, StripIncidence.Record.vertex, dite_eq_left i.isLt]
  simp only [StripIncidence.Record.occ, StripCharges.Occurrences.incoming,
    StripCharges.Occurrences.outgoing, record, a.q.packet_live, a.q.packet_strength]
  obtain ⟨arr, dep⟩ := (a.q.strandBook a.s w a.hb).change i
  rw [arr, dep, Multiset.map_map]
  exact ⟨congrArg (fun σ => (incoming D (a.q.point w (z.edit i))).map σ) sign, rfl, sign⟩

private theorem point_event (i : z.PrefixIndex a.s b)
    (lt : (z.edit i).time < a.q.date P.val.level) :
    (a.q.poolPoint w P.val).Mem (a.mesh w) w (z.edit i).time (z.edit i).site ↔
      Below D (a.q.point w (z.edit i)) P.val := by
  have date := a.q.date_edit a.s a.hb w i
  have low : P.val.level ≤ (a.q.point w (z.edit i)).level := by
    rw [← date] at lt
    exact le_of_not_gt fun h => lt.not_ge (a.q.grid.mono (Nat.sub_le_sub_left h.le _))
  have bound := (a.q.edit_level w _ (z.edit_mem i) (z.encounter_time a.s a.hb i.isLt).1).2
  rw [a.q.length_charts] at bound
  have test := a.point_site w P _ low bound.le
  have site : Cell.site w (a.q.point w (z.edit i)).x = (z.edit i).site := by
    change Cell.site w (Cell.site w (z.edit i).site) = _
    rw [Cell.site_site]
    exact Int.fract_eq_self.mpr ((z.edit i).before.site_mem _ _)
  rwa [date, site] at test

/-- The two numberings give the same charge at each physical edit, also
for nested terminals and edits in the entire group at the stop. -/
theorem point_charge (i : z.PrefixIndex a.s b) :
    (a.strip w (a.q.poolPoint w P.val)).q i = (a.q.portion a.s a.hb w P.val).q i := by
  by_cases lt : (z.edit i).time < a.q.date P.val.level
  · have off : ¬ wall (z := z) (a.q.poolPoint w P.val) i :=
      fun h => lt_asymm h.1 h.2.1
    have before : (z.edit i).time < (a.q.poolPoint w P.val).b := lt
    have earlier : (z.edit i).time < a.q.stopTime P.val := lt
    obtain ⟨arr, fan, strength⟩ := a.point_vertex w i
    have eq : ((a.run w).vertex i).incoming = (a.q.chargeSite a.s a.hb w i).vertex.incoming := arr
    rw [Charge.Strip.q, Charge.Strip.q, a.q.vertex]
    refine charge_reindex (tag := code D) eq fan rfl ?_ ?_ ?_
    · rw [strength]
      exact funext fun f => (extend_code 0 (a.q.strength w) f).symm
    · intro h
      have hv : (a.q.chargeSite a.s a.hb w i).vertex.incoming ≠ 0 := eq ▸ h
      simp only [a.cut, a.q.cut_spec, before, earlier, off, not_false_eq_true,
        Charge.Vertex.labels, h, hv, ite_false, Finset.mem_singleton, true_and,
        sample, (a.stamp i).1, (a.stamp i).2, Site.tag]
      exact a.point_event w P i lt
    intro h f hf left right
    have hv : (a.q.chargeSite a.s a.hb w i).vertex.incoming = 0 := eq.symm.trans h
    have time : a.q.date f.foot.level < a.q.date P.val.level := by
      rw [mem_outgoing.mp hf, a.q.date_edit a.s a.hb w i]
      exact lt
    simp only [a.cut, a.q.cut_spec, before, earlier, off, not_false_eq_true,
      Charge.Vertex.labels, h, hv, ite_true, Finset.mem_image, Option.some.injEq,
      exists_eq_right, left, right, true_and, Site.tag, extend_code]
    exact a.point_keep w P f time
  have stop : a.q.date P.val.level ≤ z.drawing.time (i.val+1) :=
    (le_of_not_gt lt).trans_eq (a.stamp i).1.symm
  exact (Charge.Strip.final_zero _ stop).trans (Charge.Strip.final_zero _ stop).symm

/-- Summing over the common prefix gives the terminal source exactly. -/
theorem point_source :
    a.source w (a.q.poolPoint w P.val) = (a.q.portion a.s a.hb w P.val).source a.n := by
  unfold source Charge.Strip.source
  exact Finset.sum_congr rfl fun i hi => a.point_charge w P ⟨i, Finset.mem_range.mp hi⟩

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
