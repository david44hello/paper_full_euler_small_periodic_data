-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallFollow
public import PeriodicEuler.PoolBand
public import PeriodicEuler.PointBand
public import PeriodicEuler.CutPair

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
open Backward (Cut)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool) {E : Compete.End}

/-- At the earlier end of the passage, keep both incoming cuts with their sides. -/
def tips (E : Compete.End) : Cut × Cut :=
  (E.left (a.mesh w) w E.a, E.rightTip w)

theorem tips_short (valid : a.Valid w E) :
    UnitRuns.Full.CutPair.Short (a.tips w E) := by
  have order := valid.good.ordered w E.a
  rw [Compete.End.right, ite_eq_left le_rfl, Compete.Mesh.back, sub_self,
    PeriodicLift.split_terminal] at order
  have sep : E.center w < (E.left (a.mesh w) w E.a).x + 1 := by
    linarith only [(valid.good.cone w E.a).1]
  exact ⟨order, sep.le, fun eq => (sep.ne eq).elim⟩

/-- Before the wall starts, both edges follow the same suffix of slabs. -/
theorem tips_eq (valid : a.Valid w E) {t : ℝ} (ht : t ≤ E.a) :
    E.left (a.mesh w) w t = a.q.pointSplit w (a.q.level E.a) t (a.tips w E).1 ∧
    E.right (a.mesh w) w t = a.q.pointSplit w (a.q.level E.a) t (a.tips w E).2 := by
  have back {v : ℝ} (hv : v ∈ (a.mesh w).node) (x : Cut) :
      (a.mesh w).back v t x = a.q.pointSplit w (a.q.level v) t x := by
    obtain ⟨_, date, ds⟩ := a.node w v hv
    rw [Compete.Mesh.back, Division.pointSplit, ds, date]
  obtain ⟨inside, date, _⟩ := a.node w E.a valid.good.first
  have levels : a.q.level E.b ≤ a.q.level E.a :=
    Nat.sub_le_sub_left ((a.q.asPool a.start a.hb a.small).index_mono valid.good.order) _
  have land := a.q.pool_back_nodes a.start a.hb a.small w valid.good.last
    valid.good.first valid.good.order (E.leftTip w)
  constructor
  · exact (back valid.good.last (E.leftTip w)).trans
      ((a.q.pointSplit_carry w a.start a.small levels inside.le _ (ht.trans_eq date.symm)).trans
        (congrArg (a.q.pointSplit w (a.q.level E.a) t) land.symm))
  rw [Compete.End.right, ite_eq_left ht]
  exact back valid.good.first (E.rightTip w)

private theorem left_move (valid : a.Valid w E) {t : ℝ} (ht : t ∈ Icc E.a E.b) :
    (E.left (a.mesh w) w t).x - (E.left (a.mesh w) w E.a).x ∈
      Icc (m.M⁻¹ * (t - E.a)) (m.J * (t - E.a)) := by
  let P := a.q.asPool a.start a.hb a.small
  refine valid.good.left_movement (c := m.M⁻¹) (M := m.J) ?_
    (fun _ hv => P.elapsed_ds w hv) w valid.good.start ht.1 ht.2
  intro v _ D hD
  obtain ⟨i, _, rfl⟩ := (P.mem_ds w v).mp hD
  intro x r s hr hrs hs
  exact (a.q.lifts i w).back_movement a.start x hr hrs hs

theorem gap_end (valid : a.Valid w E) :
    a.gap w E E.a ≤ m.J * (E.b - E.a) := by
  rw [gap, E.right_at_wall _ w le_rfl, ← E.left_terminal (a.mesh w) w]
  exact (a.left_move w valid (right_mem_Icc.mpr valid.good.order)).2

/-- Once the right edge stops, the advancing left edge can only narrow the strip. -/
theorem width_le (valid : a.Valid w E) {X : ℝ}
    (bound : ∀ t ∈ Icc 0 E.a, a.gap w E t ≤ X) : a.width w E ≤ X := by
  apply (a.width_sup w valid).2
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t E.a with early | late
  · exact bound t ⟨ht.1, early⟩
  have move := (a.left_move w valid ⟨late, ht.2⟩).1
  have mono := sub_nonneg.mp
    ((mul_nonneg (FanReadout.speed_floor_pos m).le (sub_nonneg.mpr late)).trans move)
  refine le_trans ?_ (bound E.a (right_mem_Icc.mpr valid.good.start))
  rw [gap, gap, E.right_at_wall _ w late, E.right_at_wall _ w le_rfl]
  exact sub_le_sub_left mono _

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
