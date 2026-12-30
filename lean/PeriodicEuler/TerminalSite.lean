-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests
public import PeriodicEuler.PoolSpeed

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open AssignedStrips
open AssignedStrips.Lift
set_option autoImplicit false

namespace TerminalCharge

variable {D : Run}

/-- At the common foot of a fan the side tests can differ. The closed
bounds still follow by tracing the two cuts flanking the labelled front. -/
private theorem foot_mem (g : AssignedStrips.Segment D) {a : Lift}
    (h : Covers D a (g.top, 0)) :
    g.start ∈ Icc (left D a g.foot.level).x (right D a g.foot.level).x := by
  have bounds := h.bounds (j := g.foot.level) (Nat.le_succ g.i.val)
  refine Icc_subset_Icc bounds.1.1 bounds.2.1 ?_
  have move (p : Backward.Cut) (hp : p.x ∈ Ico (0 : ℝ) 1) :
      carry D g.i.val p (g.i.val + 1) = g.chart.slab.back p g.chart.slab.T := by
    rw [carry_step le_rfl, carry_start, g.advance_eq, g.chart.move_unit _ hp]
  rw [left, right, pos_zero]
  change g.start ∈ Icc (carry D g.i.val (lo g.f.x) (g.i.val + 1)).x
    (carry D g.i.val (hi g.f.x) (g.i.val + 1)).x
  rw [move (lo g.f.x) g.unit, move (hi g.f.x) g.unit]
  have side (p : Backward.Cut) := (g.chart.slab.diagram.noncrossing g.mem g.wave p
    (right_mem_Icc.mpr g.chart.slab.duration.le)).1
  exact ⟨(side (lo g.f.x)).2 (inside_point _).1, (side (hi g.f.x)).1 (inside_point _).2⟩

/-- A label places the interaction in the closed strip. At a birth the
integer lift of the foot accounts for winding in the newborn segment. -/
theorem Site.mem_closed {σ : AssignedStrips.Segment D → ℝ} {X P : Point}
    (a : Site σ X) {c : Charge.Label} (hc : c ∈ a.vertex.labels)
    (h : Below D (tag D X c) P) :
    ∃ k : ℤ, X.x + k ∈ Icc (left D (P, 0) X.level).x (right D (P, 0) X.level).x := by
  obtain ⟨l, cover⟩ := h
  have hit : ∃ k : ℤ, pos (X, k) ∈
      Icc (left D (P, l) X.level).x (right D (P, l) X.level).x := by
    cases c with
    | none =>
      exact ⟨0, Backward.Cut.le_of_not_passed cover.2.1, Backward.Cut.le_of_passed cover.2.2⟩
    | some i =>
      rw [Charge.Vertex.labels] at hc
      split at hc
      · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hc
        obtain rfl := Option.some.inj he
        obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hj
        have foot := Cycle.SlabMoves.mem_outgoing.mp (Finset.mem_val.mpr hg)
        rw [tag, extend_code] at cover
        refine ⟨⌊g.start⌋, ?_⟩
        rw [← foot, g.foot_pos]
        exact foot_mem g cover
      simp at hc
  obtain ⟨k, hk⟩ := hit
  rw [show (P, l) = Lift.add (P, 0) l by simp [Lift.add], left_add, right_add] at hk
  refine ⟨k - l, ?_⟩
  simpa only [pos, AssignedStrips.shift, mem_Icc, Int.cast_sub, ← add_sub_assoc, le_sub_iff_add_le,
    sub_le_iff_le_add] using hk

end TerminalCharge

namespace Cycle.Driver.End.Division

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

/-- Every nonempty cut occurs strictly before the terminal date and
has a translate in the closed section at the edit. -/
theorem cut_site (i : z.PrefixIndex s b) (P : ↥(terminals (q.charts w)))
    (h : (q.portion s hb w P.val).cut i ≠ ∅) :
    let X := q.point w (z.edit i)
    (z.edit i).time < q.date P.val.level ∧
      ∃ k : ℤ, X.x + k ∈ Icc (left (q.charts w) (P.val, 0) X.level).x
        (right (q.charts w) (P.val, 0) X.level).x := by
  obtain ⟨c, hc⟩ := Finset.ne_empty_iff_nonempty.mp h
  obtain ⟨label, before, below⟩ := (q.cut_spec s hb w i P.val c).mp hc
  exact ⟨before, (q.chargeSite s hb w i).mem_closed label below⟩

/-- A common label would place the same tag below both terminals.
Outside the physical prefix every cut is empty. -/
theorem portion_disjoint (T : Finset ↥(terminals (q.charts w)))
    (apart : ∀ P ∈ T, ∀ Q ∈ T, ∀ k l : ℤ, (P.val, k) ≠ (Q.val, l) →
      Apart (q.charts w) (P.val, k) (Q.val, l)) (x : ℕ) :
    Charge.Strip.DisjointAt T (fun P => q.portion s hb w P.val) x := by
  intro P hP Q hQ ne
  refine Finset.disjoint_left.mpr fun c hp hq => ?_
  by_cases hx : x < ((z.physicalRun s).stage (s+b)).val
  · let i : z.PrefixIndex s b := ⟨x, hx⟩
    have sep : DisjointStrips (q.charts w) P.val Q.val :=
      fun k l => apart P hP Q hQ k l (fun e => ne (Subtype.ext (congrArg Prod.fst e)))
    exact sep.exclude ((q.cut_spec s hb w i P.val c).mp hp).2.2
      ((q.cut_spec s hb w i Q.val c).mp hq).2.2
  exact (Finset.mem_filter.mp hp).2.2.2 (by simp only [portion, dite_eq_right hx])

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
