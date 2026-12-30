-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallCharge

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
open UnitInteractions (mass)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool) {E : Compete.End}

/-- Before the first tip, arrivals and their outgoing fan share the edit's
side test. At a birth each outgoing name has its own label. -/
private theorem assigned_before (valid : a.Valid w E) (i : z.PrefixIndex a.s b)
    (early : z.drawing.time (i.val+1) < E.a) :
    (a.record w).occ.Assigned (a.keep w E) (a.strip w E) i := by
  obtain ⟨clock,site⟩ := a.stamp i
  have before := clock.symm.trans_lt early
  have lt := before.trans_le valid.good.order
  have away : ¬ wall (z := z) E i := fun h => early.not_gt h.1
  let v := (a.run w).vertex i
  have inc : (a.record w).occ.Incidence i v := (a.record w).incidence i.isLt
  have packet : none ∈ (a.strip w E).cut i ↔ v.incoming ≠ 0 ∧
      E.Mem (a.mesh w) w (z.edit i).time (z.edit i).site := by
    rw [a.cut w i none E]
    change none ∈ v.labels ∧ _ ↔ _
    by_cases he : v.incoming = 0 <;>
      simp [Charge.Vertex.labels,he,lt,away,sample,clock,site]
  have nonempty : v.incoming ≠ 0 ↔ ((a.record w).occ.incoming i).Nonempty := by
    simp [← inc.arrivals]
  constructor
  · intro g hg
    rw [packet,nonempty,and_iff_right (show ((a.record w).occ.incoming i).Nonempty from ⟨g,hg⟩)]
    change g ∈ (a.q.packetBook a.s a.hb w).live i.val \
      (a.q.packetBook a.s a.hb w).live (i.val+1) at hg
    rw [a.q.packet_live] at hg
    obtain ⟨time,pos⟩ := a.q.occ_arrives a.s w a.hb i g hg
    rw [keep,clip,position,time,min_eq_right lt.le,pos]
  intro g hg
  change g ∈ v.fan at hg
  change a.keep w E g ↔ g ∈ v.selected ((a.strip w E).cut i)
  by_cases he : v.incoming = 0
  · rw [Charge.Vertex.selected,ite_eq_left he,Finset.mem_filter,a.cut w i (some g) E]
    change _ ↔ g ∈ v.fan ∧ some g ∈ v.labels ∧ _ ∧ _ ∧ a.keep w E g
    simp [Charge.Vertex.labels,he,hg,lt,away]
  have out : g ∈ (a.record w).occ.outgoing i := by
    rw [inc.departures]
    exact Finset.mem_image_of_mem _ hg
  rw [Charge.Vertex.selected,ite_eq_right he,
    a.through w valid i lt (.inl before) (nonempty.mp he) out]
  by_cases hm : none ∈ (a.strip w E).cut i
  · rw [ite_eq_left hm]
    exact iff_of_true (packet.mp hm).2 hg
  rw [ite_eq_right hm]
  exact iff_of_false (fun h => hm (packet.mpr ⟨he,h⟩)) (Finset.notMem_empty _)

/-- Every replacement strictly before the first tip preserves the untouched
part of the strip roster. -/
theorem trace (valid : a.Valid w E) {i : ℕ} (hi : i ≤ a.n)
    (earlier : ∀ k < i, z.drawing.time (k+1) < E.a) :
    (a.strip w E).Trace ((a.record w).occ.roster (a.keep w E)) i := by
  intro k hk
  have inc : (a.record w).occ.Incidence k ((a.run w).vertex k) :=
    (a.record w).incidence (hk.trans_le hi)
  exact inc.replace (a.assigned_before w valid ⟨k,hk.trans_le hi⟩ (earlier k hk))

/-- Bound the mass at a prefix by the launch mass and the full strip source. -/
theorem mass_le (valid : a.Valid w E) {i : ℕ} (hi : i ≤ a.n)
    (earlier : ∀ k < i, z.drawing.time (k+1) < E.a) :
    mass ((a.record w).occ.roster (a.keep w E) i) ≤ a.initial w E + a.source w E := by
  have bound := ((a.trace w valid hi earlier).bounds (Nat.zero_le i) le_rfl).2
  exact bound.trans (add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      fun k _ _ => (a.strip w E).q_nonneg k))

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
