-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotState
public import PeriodicEuler.SlotEnds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open scoped Classical
open Localize Cycle.Driver.End
open Width.GridRegular
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} {L : LineSolver G base}

private theorem slot_translate_of_fract {x y : ℝ}
    (h : Int.fract x = Int.fract y) (k : ℤ) :
    ∃ a : ℤ, x + k = y + a := by
  refine ⟨⌊x⌋ - ⌊y⌋ + k, ?_⟩
  rw [Int.cast_add, Int.cast_sub]
  unfold Int.fract at h
  linarith only [h]

namespace Cycle.Driver.End
open FreeFlight Width

private theorem slot_miss_shift {l r v x : ℝ} (c : Cell z l r)
    (s : ℝ) (fans : LineModels L) (hv : v ∈ Ioo l r)
    (miss : ∀ e : LocalFans.Lift (z.physicalRows s fans (s+v)),
      LocalFans.pos _ e 0 ≠ x) (k : ℤ) :
    ∀ e : LocalFans.Lift (z.physicalRows s fans (s+v)),
      LocalFans.pos _ e 0 ≠ x + k := by
  let labels := c.physicalGapLabels hv s fans
  intro a hit
  obtain ⟨j, hj⟩ := Cell.row_pos_coord (c := c) (t := v) labels a
  have hn : (labels.label a.1).val ∈ c.f.F.labels :=
    (labels.label a.1).property
  obtain ⟨e, _, he⟩ :=
    Cell.coord_row_pos (c := c) (t := v) labels hn (j-k)
  apply miss e
  rw [he, Int.cast_sub]
  linarith only [hj, hit]

private theorem slot_gap_kind (fans : LineModels L) (F : Scene ℕ) (f : Data)
    (i : Fin (gapRow fans.models fans.cone F f).m)
    {w : Bool} {σ : ℝ}
    (kind : (f ((gapLabels fans.models fans.cone F f).label i)).kind =
      some (PassageWindow.family w, σ))
    (positive : 0 < σ) :
    (gapRow fans.models fans.cone F f).family i = w ∧
      Subflight.readKind ((gapRow fans.models fans.cone F f).front i).kind = .rare := by
  simp only [gapLabels, gapRow] at kind ⊢
  generalize he : f (F.labels.equivFin.symm i) = e at kind ⊢
  cases e
  dsimp only at kind
  subst_vars
  cases w <;> refine ⟨rfl, ?_⟩ <;>
    simp [Entry.gapFront, PassageWindow.family, FanReadout.physical,
      Subflight.readKind, not_lt.mpr positive.le]

private theorem slot_rare_lift {l r v : ℝ} (c : Cell z l r)
    (s : ℝ) (fans : LineModels L) (hv : v ∈ Ioo l r)
    {w : Bool} {n : ℕ} (hn : n ∈ c.f.F.labels)
    (kind : (c.f.x.entries n).kind =
      some (PassageWindow.family w, c.f.F.σ n))
    (positive : 0 < c.f.F.σ n) (k : ℤ) :
    ∃ e : LocalFans.Lift (z.physicalRows s fans (s+v)),
      LocalFans.pos _ e 0 = c.coord n v + k ∧
      (z.physicalRows s fans (s+v)).family e.1 = w ∧
      Subflight.readKind ((z.physicalRows s fans (s+v)).front e.1).kind = .rare ∧
      ((z.physicalRows s fans (s+v)).front e.1).speed = c.f.v n := by
  let f := c.f.atTime (r := v) (sub_pos.mpr (c.left.trans_lt hv.1))
    (sub_lt_iff_lt_add'.mpr (hv.2.trans_le c.right))
  rw [physicalRows, f.timelineRow_eq]
  let F := (c.f.F.withSpeeds c.f.v).move (v-c.f.u)
  let labels := gapLabels fans.models fans.cone F c.f.x.entries
  obtain ⟨e, he, hp⟩ :=
    Cell.coord_row_pos (c := c) (t := v) labels hn k
  have hk : (c.f.x.entries (labels.label e.1).val).kind =
      some (PassageWindow.family w, c.f.F.σ n) := by
    rw [he]
    exact kind
  obtain ⟨hw, hr⟩ :=
    slot_gap_kind fans F c.f.x.entries e.1 hk positive
  refine ⟨e, hp, hw, hr, ?_⟩
  rw [← he]
  exact labels.speed e.1

end Cycle.Driver.End

/-- The ordinary boundary speed test in the actual row, in physical coordinates. -/
theorem Cycle.Driver.End.Division.row_end (q : z.Division 0 b) (w : Bool)
    (i : Fin q.grid.size) (s : ℝ) (fans : LineModels L) (v : ℝ) (hv : v ∈ q.grid.cell i)
    (X V : ℝ) (hX : X ∈ Icc (-m.J) (1+m.J)) (k : ℤ)
    (law : ((∀ g ∈ (q.lifts i w).slab.fs, g.pos (q.grid.cut (i.val+1)-v) ≠ X) ∧
       V = Backward.sound (q.lifts i w).slab.c (q.lifts i w).slab.fs (q.grid.cut (i.val+1)-v) X) ∨
       ∃ g ∈ (q.lifts i w).slab.fs, g.kind = .rare ∧ V = g.v ∧ g.pos (q.grid.cut (i.val+1)-v) = X) :
    RowEnd G (z.physicalRows s fans (s+v)) w ((z.physicalRun s).profile (s+v))
      (if w then X+k else -(X+k)) (if w then V else -V) := by
  let x : ℝ := if w then X else -X
  let K : ℤ := if w then k else -k
  have shift : (if w then X+k else -(X+k)) = x + K := by
    cases w <;> simp [x, K]
    ring
  rw [shift]
  rcases law with ⟨miss, hV⟩ | ⟨g, hg, rare, hV, hit⟩
  · obtain ⟨clear, sound⟩ := q.physical_gap_sound w i s fans hv hX miss
    have per : Function.Periodic ((z.physicalRun s).profile (s+v)) 1 :=
      z.timeline_periodic s z.fallback (s+v)
    have translated : (z.physicalRun s).profile (s+v) (x+K) =
        (z.physicalRun s).profile (s+v) x := by
      simpa only [zsmul_eq_mul, mul_one] using per.zsmul K x
    refine Or.inl ⟨slot_miss_shift (q.cell i) s fans hv clear K, ?_⟩
    rw [translated, hV, sound]
    cases w <;> rfl
  · obtain ⟨n, hn, _, _, kind, strength, velocity, site⟩ :=
      (q.lifts i w).rare_origin hg rare
    have hf : Int.fract x = Int.fract ((q.cell i).coord n v) := by
      change Cell.site w X = _
      rw [Cell.coord_site (q := q.cell i) hn v, ← site v, hit]
    obtain ⟨a, ha⟩ := slot_translate_of_fract hf K
    obtain ⟨e, he, hw, hr, hs⟩ :=
      slot_rare_lift (q.cell i) s fans hv hn kind strength.1 a
    refine Or.inr ⟨e, he.trans ha.symm, hw, hr, ?_⟩
    rw [hV, velocity, hs]
    cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_neg]

end PeriodicEuler
end
end
