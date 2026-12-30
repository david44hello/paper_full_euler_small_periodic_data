-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortGeometry
public import PeriodicEuler.CycleTravel

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
set_option autoImplicit false

namespace Backward

/-- Travel up to an arbitrary observation, including observations at slab joins. -/
theorem follow_travel {ds : List Slab} {M t : ℝ} (hM : 0 ≤ M)
    (speed : ∀ d ∈ ds, Bounded d.c M d.fs) (p : Cut) (ht : 0 ≤ t) :
    |(follow ds p t).x - p.x| ≤ M * t := by
  induction ds generalizing p t with
  | nil => simpa only [follow, sub_self, abs_zero] using mul_nonneg hM ht
  | cons d ds ih =>
    have hd := speed d List.mem_cons_self
    rw [follow]
    split
    · rename_i lt
      exact d.diagram.travel hd p ⟨ht, lt.le⟩
    · rename_i ge
      have head : |(d.exit p).x - p.x| ≤ M * d.T :=
        d.diagram.travel hd p (right_mem_Icc.mpr d.duration.le)
      have tail := ih (fun s hs => speed s (List.mem_cons_of_mem _ hs))
        (d.exit p) (sub_nonneg.mpr (le_of_not_gt ge))
      exact (abs_sub_le _ (d.exit p).x _).trans
        ((add_le_add tail head).trans_eq (by ring))

end Backward

namespace Cycle.Driver.End
open Backward AssignedStrips FreeFlight Localize

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b l r t x y : ℝ} {w : Bool} {n : ℕ} {L : LineSolver G base}

namespace Division
variable (q : Division z a b) (w : Bool)

include q in
theorem duration_le_one : b - a ≤ 1 := by
  have last := q.grid.last
  cases h : q.grid.size with
  | zero =>
    rw [h, q.grid.first] at last
    simp [last]
  | succ k =>
    have start : 0 ≤ q.grid.cut 0 := (q.cell ⟨0, by omega⟩).start
    have finish : q.grid.cut (k+1) ≤ 1 := (q.cell ⟨k, by omega⟩).finish
    rw [q.grid.first] at start
    rw [h] at last
    exact (sub_le_self b start).trans (last.ge.trans finish)

/-- Remove just the terminal integer, even when the trajectory crosses a seam. -/
theorem curve_eq_normalized (s t x : ℝ) :
    q.curve w s t x = q.curve w s t (Int.fract x) + ⌊x⌋ := by
  rw [← (q.lift w s t).translate, Int.fract_add_floor]

theorem normalized_eq_follow (s x : ℝ) (ht : t ≤ b) :
    q.curve w s (s+t) (Int.fract x) =
      (follow (q.slabs w) (lo (Int.fract x)) (b-t)).x := by
  have unit : (lo (Int.fract x)).x ∈ Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [curve, PeriodicLift.curve, sub_zero, zero_add, add_sub_add_left_eq_sub,
    PeriodicLift.split_unit _ _ unit, PeriodicLift.walk_x _ _ (sub_nonneg.mpr ht)]

/-- The unshifted trajectory stays in the common finite window of the cells. -/
theorem follow_mem (x : ℝ) (ht : t ∈ Icc a b) :
    (follow (q.slabs w) (lo (Int.fract x)) (b-t)).x ∈ Icc (-m.J) (1+m.J) := by
  have hJ := zero_le_one.trans m.one
  have travel := follow_travel (ds := q.slabs w) hJ
    (fun D hD => ((q.lifted w).windows D hD).speed) (lo (Int.fract x)) (sub_nonneg.mpr ht.2)
  have time := (sub_le_sub_left ht.1 b).trans q.duration_le_one
  have bound := abs_le.mp (travel.trans (mul_le_of_le_one_right hJ time))
  simp only [lo] at bound ⊢
  constructor <;> linarith only [bound.1, bound.2, Int.fract_nonneg x, Int.fract_lt_one x]

theorem normalized_mem (s x : ℝ) (ht : t ∈ Icc a b) :
    q.curve w s (s+t) (Int.fract x) ∈ Icc (-m.J) (1+m.J) := by
  rw [q.normalized_eq_follow w s x ht.2]
  exact q.follow_mem w x ht

end Division

namespace Cell

variable {c : Cell z l r} {row : RunInput.Row}

/-- Equality at the physical site selects a copy in either orientation. -/
theorem site_iff_position (hn : n ∈ c.f.F.labels) :
    site w y = (c.f.F.withSpeeds c.f.v).site n (t-c.f.u) ↔
      ∃ k : ℤ, ((c.front w n).offset k).pos (r-t) = y := by
  rw [← coord_site hn]
  constructor
  · intro eq
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.mp eq
    cases w
    · refine ⟨-k, ?_⟩
      simp only [position, Bool.false_eq_true, ite_false, Int.cast_neg] at hk ⊢
      linarith only [hk]
    · refine ⟨k, ?_⟩
      simp only [position, ite_true] at hk ⊢
      linarith only [hk]
  · rintro ⟨k, rfl⟩
    rw [position, site_copy]

variable (labels : GapRow ((c.f.F.withSpeeds c.f.v).move (t-c.f.u)) c.f.x.entries row)

/-- The actual row's lift may start at a different cut from the cell word. -/
theorem row_pos_fract (e : LocalFans.Lift row) :
    Int.fract (LocalFans.pos row e 0) = Int.fract (c.coord (labels.label e.1) t) := by
  rw [coord_site (labels.label e.1).property]
  simpa only [Scene.move_site_zero] using labels.pos_site e 0

theorem row_pos_coord (e : LocalFans.Lift row) :
    ∃ k : ℤ, LocalFans.pos row e 0 = c.coord (labels.label e.1) t + k := by
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.mp (row_pos_fract labels e)
  exact ⟨k, by linarith only [hk]⟩

/-- Each translate of the cell coordinate has an actual row lift with that label. -/
theorem coord_row_pos (hn : n ∈ c.f.F.labels) (k : ℤ) :
    ∃ e : LocalFans.Lift row, (labels.label e.1).val = n ∧
      LocalFans.pos row e 0 = c.coord n t + k := by
  apply labels.cover hn
  rw [Int.fract_add_intCast, Scene.move_site_zero, Scene.move_site_zero, coord_site hn]

/-- The same equality after orienting the whole row lift, including its integer. -/
theorem row_pos_position (w : Bool) (e : LocalFans.Lift row) :
    ∃ k : ℤ, ((c.front w (labels.label e.1)).offset k).pos (r-t) =
      (if w then LocalFans.pos row e 0 else -LocalFans.pos row e 0) := by
  apply (site_iff_position (labels.label e.1).property).mp
  rw [← coord_site (labels.label e.1).property, ← row_pos_fract labels e]
  cases w <;> simp [site]

/-- Specialize the moving scene to the actual row only inside the open cell. -/
def physicalGapLabels (c : Cell z l r) (ht : t ∈ Ioo l r) (s : ℝ) (fans : LineModels L) :
    GapRow ((c.f.F.withSpeeds c.f.v).move (t-c.f.u)) c.f.x.entries
      (z.physicalRows s fans (s+t)) := by
  let f := c.f.atTime (r := t) (sub_pos.mpr (c.left.trans_lt ht.1))
    (sub_lt_iff_lt_add'.mpr (ht.2.trans_le c.right))
  rw [physicalRows, f.timelineRow_eq]
  exact gapLabels fans.models fans.cone _ _

namespace Lift
variable (Q : c.Lift w)

/-- All live labels participate, including transverse and residual fronts. -/
theorem cover_position (ht : t ∈ Icc l r) (hn : n ∈ c.f.F.labels) (k : ℤ)
    (hy : ((c.front w n).offset k).pos (r-t) ∈ Icc (-m.J) (1+m.J)) :
    (c.front w n).offset k ∈ Q.slab.fs :=
  Q.cover n hn k t ht (Icc_subset_Icc (by linarith) (by linarith) hy)

theorem cover_site (ht : t ∈ Icc l r) (hn : n ∈ c.f.F.labels)
    (hy : y ∈ Icc (-m.J) (1+m.J))
    (eq : site w y = (c.f.F.withSpeeds c.f.v).site n (t-c.f.u)) :
    ∃ k : ℤ, (c.front w n).offset k ∈ Q.slab.fs ∧
      ((c.front w n).offset k).pos (r-t) = y := by
  obtain ⟨k, hk⟩ := (site_iff_position hn).mp eq
  exact ⟨k, Q.cover_position ht hn k (hk.symm ▸ hy), hk⟩

theorem cover_row (ht : t ∈ Icc l r) (e : LocalFans.Lift row)
    (hy : y ∈ Icc (-m.J) (1+m.J))
    (eq : y = (if w then LocalFans.pos row e 0 else -LocalFans.pos row e 0)) :
    ∃ k : ℤ, (c.front w (labels.label e.1)).offset k ∈ Q.slab.fs ∧
      ((c.front w (labels.label e.1)).offset k).pos (r-t) = y := by
  obtain ⟨k, hk⟩ := row_pos_position labels w e
  have hit := hk.trans eq.symm
  exact ⟨k, Q.cover_position ht (labels.label e.1).property k (hit.symm ▸ hy), hit⟩

include labels in
/-- A gap in the finite slab excludes all copies of the actual row, even
when the two endpoints project across the period cut. -/
theorem no_row_between (ht : t ∈ Icc l r)
    (hx : x ∈ Icc (-m.J) (1+m.J)) (hy : y ∈ Icc (-m.J) (1+m.J))
    (clear : ∀ g ∈ Q.slab.fs, g.pos (r-t) ∉ Ioo x y) (e : LocalFans.Lift row) :
    (if w then LocalFans.pos row e 0 else -LocalFans.pos row e 0) ∉ Ioo x y := by
  intro h
  obtain ⟨k, mem, eq⟩ := Q.cover_row labels ht e
    ⟨hx.1.trans h.1.le, h.2.le.trans hy.2⟩ rfl
  exact clear _ mem (eq.symm ▸ h)

include labels in
/-- Equivalently, translate the oriented physical site by an arbitrary integer. -/
theorem no_translate_between (ht : t ∈ Icc l r)
    (hx : x ∈ Icc (-m.J) (1+m.J)) (hy : y ∈ Icc (-m.J) (1+m.J))
    (clear : ∀ g ∈ Q.slab.fs, g.pos (r-t) ∉ Ioo x y) (i : Fin row.m) (k : ℤ) :
    (if w then (row.front i).x else -(row.front i).x) + k ∉ Ioo x y := by
  cases w
  · simpa [LocalFans.pos, add_comm] using Q.no_row_between labels ht hx hy clear (i,-k)
  · simpa [LocalFans.pos] using Q.no_row_between labels ht hx hy clear (i,k)

end Lift
end Cell

namespace Division
variable (q : Division z a b) (w : Bool) (i : Fin q.grid.size)

/-- Any particular copy meeting the normalized curve belongs to this slab. -/
theorem normalized_cover (s x : ℝ) (ht : t ∈ q.grid.cell i)
    (hn : n ∈ (q.cell i).f.F.labels) (k : ℤ)
    (eq : q.curve w s (s+t) (Int.fract x) =
      (if w then (q.cell i).coord n t else -(q.cell i).coord n t) + k) :
    ((q.cell i).front w n).offset k ∈ (q.lifts i w).slab.fs := by
  apply (q.lifts i w).cover_position (Ioo_subset_Icc_self ht) hn k
  rw [(q.cell i).position, ← eq]
  exact q.normalized_mem w s x (q.grid.sub i.isLt (Ioo_subset_Icc_self ht))

/-- A hit given only modulo the period still produces the correct integer copy. -/
theorem normalized_cover_site (s x : ℝ) (ht : t ∈ q.grid.cell i)
    (hn : n ∈ (q.cell i).f.F.labels)
    (eq : Cell.site w (q.curve w s (s+t) (Int.fract x)) =
      ((q.cell i).f.F.withSpeeds (q.cell i).f.v).site n (t-(q.cell i).f.u)) :
    ∃ k : ℤ, ((q.cell i).front w n).offset k ∈ (q.lifts i w).slab.fs ∧
      (((q.cell i).front w n).offset k).pos (q.grid.cut (i.val+1)-t) =
        q.curve w s (s+t) (Int.fract x) :=
  (q.lifts i w).cover_site (Ioo_subset_Icc_self ht) hn
    (q.normalized_mem w s x (q.grid.sub i.isLt (Ioo_subset_Icc_self ht))) eq

/-- Read a coincident row lift at an ordinary time, retaining its actual label. -/
theorem normalized_cover_row (s x : ℝ) (ht : t ∈ q.grid.cell i) (fans : LineModels L)
    (e : LocalFans.Lift (z.physicalRows s fans (s+t)))
    (eq : q.curve w s (s+t) (Int.fract x) =
      (if w then LocalFans.pos _ e 0 else -LocalFans.pos _ e 0)) :
    let n := (((q.cell i).physicalGapLabels ht s fans).label e.1).val
    ∃ k : ℤ, ((q.cell i).front w n).offset k ∈ (q.lifts i w).slab.fs ∧
      (((q.cell i).front w n).offset k).pos (q.grid.cut (i.val+1)-t) =
        q.curve w s (s+t) (Int.fract x) :=
  (q.lifts i w).cover_row ((q.cell i).physicalGapLabels ht s fans)
    (Ioo_subset_Icc_self ht) e
    (q.normalized_mem w s x (q.grid.sub i.isLt (Ioo_subset_Icc_self ht))) eq

/-- No choice of period cut for the gap row can put a translate inside the gap. -/
theorem no_gapRow_between (ht : t ∈ q.grid.cell i) (models : LineFans L) (R : ℝ)
    (hx : x ∈ Icc (-m.J) (1+m.J)) (hy : y ∈ Icc (-m.J) (1+m.J))
    (clear : ∀ g ∈ (q.lifts i w).slab.fs, g.pos (q.grid.cut (i.val+1)-t) ∉ Ioo x y) :
    let f := (q.cell i).f
    let row := gapRow models R ((f.F.withSpeeds f.v).move (t-f.u)) f.x.entries
    ∀ j : Fin row.m, ∀ k : ℤ, (if w then (row.front j).x else -(row.front j).x) + k ∉ Ioo x y :=
  (q.lifts i w).no_translate_between (gapLabels models R _ _)
    (Ioo_subset_Icc_self ht) hx hy clear

/-- In physical coordinates the reflected family's gap has reversed endpoints. -/
theorem no_physical_between (s : ℝ) (ht : t ∈ q.grid.cell i) (fans : LineModels L)
    (hx : x ∈ Icc (-m.J) (1+m.J)) (hy : y ∈ Icc (-m.J) (1+m.J))
    (clear : ∀ g ∈ (q.lifts i w).slab.fs, g.pos (q.grid.cut (i.val+1)-t) ∉ Ioo x y)
    (e : LocalFans.Lift (z.physicalRows s fans (s+t))) :
    LocalFans.pos _ e 0 ∉ Ioo (if w then x else -y) (if w then y else -x) := by
  have h := (q.lifts i w).no_row_between ((q.cell i).physicalGapLabels ht s fans)
    (Ioo_subset_Icc_self ht) hx hy clear e
  cases w
  · simp only [Bool.false_eq_true, ite_false, mem_Ioo] at h ⊢
    exact fun he => h ⟨by linarith only [he.2], by linarith only [he.1]⟩
  · exact h

end Division

end Cycle.Driver.End
end PeriodicEuler
end
end
