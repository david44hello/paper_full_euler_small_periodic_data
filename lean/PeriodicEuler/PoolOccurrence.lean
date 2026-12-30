-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests
public import PeriodicEuler.PoolSpeed
public import PeriodicEuler.PoolMesh

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Cycle.SlabMoves (mem_incoming mem_outgoing)
open InitialBoundary (orient)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b)
    {t : ℝ}

/-- The last incoming segment sets the upper observation time, also for
a name that survives to the ordinary terminal cut. Times are local. -/
def occTop (k : ℕ) : ℝ :=
  ((q.strandBook s w hb).label k).elim 0 (fun f => q.date f.top.level)

/-- At a cut use the incoming segment. Reflect back to the physical circle
after evaluating the front in its own slab. -/
def occPosition (k : ℕ) (t : ℝ) : ℝ :=
  if h : ∃ f, (q.strandBook s w hb).name f = k ∧
      t ∈ Ioc (q.date f.foot.level) (q.date f.top.level) then
    Cell.site w (h.choose.f.pos (q.date h.choose.top.level - t))
  else 0

theorem occTop_name (f : AssignedStrips.Segment (q.charts w)) :
    q.occTop s w hb ((q.strandBook s w hb).name f) =
      q.date ((q.strandBook s w hb).last f).top.level := by
  rw [occTop, Strands.Book.label_name]
  rfl

theorem occTop_bounds (f : AssignedStrips.Segment (q.charts w)) :
    q.occTop s w hb ((q.strandBook s w hb).name f) ∈ Icc (q.date f.top.level) b := by
  let a := q.strandBook s w hb
  have le : (a.last f).top.level ≤ f.top.level := by
    rcases a.path_bounds (a.path_last f) with eq | ⟨_, _, step⟩
    · exact (congrArg (fun g => g.top.level) eq).ge
    exact (Nat.le_succ _).trans step
  rw [q.occTop_name]
  have mem := (q.segment_level w (a.last f)).le
  exact ⟨q.date_strictAntiOn.antitoneOn mem (q.segment_level w f).le le,
    (q.date_strictAntiOn.antitoneOn (Nat.zero_le _) mem (Nat.zero_le _)).trans_eq q.date_zero⟩

theorem occ_segment_lt (f : AssignedStrips.Segment (q.charts w)) :
    q.date f.foot.level < q.date f.top.level :=
  q.date_strictAntiOn (q.segment_level w f).le (q.segment_level w f) (Nat.lt_succ_self _)

/-- Distinct segments of a single name have disjoint half-open lifetimes,
even if other points at the common level are numbered edits. -/
theorem occ_segment_unique {f g : AssignedStrips.Segment (q.charts w)}
    (same : (q.strandBook s w hb).name f = (q.strandBook s w hb).name g)
    (hf : t ∈ Ioc (q.date f.foot.level) (q.date f.top.level))
    (hg : t ∈ Ioc (q.date g.foot.level) (q.date g.top.level)) : f = g := by
  let a := q.strandBook s w hb
  have one {x y : AssignedStrips.Segment (q.charts w)} (path : StrandPath a.hit x y)
      (lt : q.date y.foot.level < q.date x.top.level) : x = y := by
    refine (a.path_bounds path).resolve_right ?_
    rintro ⟨_, _, le⟩
    exact lt.not_ge (q.date_strictAntiOn.antitoneOn (q.segment_level w y)
      (q.segment_level w x).le le)
  exact (a.name_iff.mp same).elim (fun path => one path (hg.1.trans_le hf.2))
    (fun path => (one path (hf.1.trans_le hg.2)).symm)

theorem occPosition_name (f : AssignedStrips.Segment (q.charts w))
    (ht : t ∈ Ioc (q.date f.foot.level) (q.date f.top.level)) :
    q.occPosition s w hb ((q.strandBook s w hb).name f) t =
      Cell.site w (f.f.pos (q.date f.top.level - t)) := by
  have h : ∃ g, (q.strandBook s w hb).name g = (q.strandBook s w hb).name f ∧
      t ∈ Ioc (q.date g.foot.level) (q.date g.top.level) := ⟨f, rfl, ht⟩
  rw [occPosition, dite_eq_left h, q.occ_segment_unique s w hb h.choose_spec.1 h.choose_spec.2 ht]

theorem occPosition_top (f : AssignedStrips.Segment (q.charts w)) :
    q.occPosition s w hb ((q.strandBook s w hb).name f) (q.date f.top.level) =
      Cell.site w f.top.x := by
  rw [q.occPosition_name s w hb f (right_mem_Ioc.mpr (q.occ_segment_lt w f)),
    sub_self, Backward.Front.pos, mul_zero, sub_zero]
  rfl

theorem occPosition_orient (f : AssignedStrips.Segment (q.charts w))
    (ht : t ∈ Ioc (q.date f.foot.level) (q.date f.top.level)) :
    Int.fract (orient w (q.occPosition s w hb ((q.strandBook s w hb).name f) t)) =
      Int.fract (f.f.pos (q.date f.top.level - t)) := by
  rw [q.occPosition_name s w hb f ht]
  exact Cell.site_site w _

theorem occ_segment_dates (f : AssignedStrips.Segment (q.charts w)) :
    q.date f.top.level = q.grid.cut ((q.cellIndex w f).val + 1) ∧
    q.date f.foot.level = q.grid.cut (q.cellIndex w f).val := by
  have lev : f.i.val < q.grid.size := q.segment_level w f
  change q.grid.cut (q.grid.size - f.i.val) = _ ∧
    q.grid.cut (q.grid.size - (f.i.val + 1)) = _
  simp only [cellIndex, Fin.val_rev, and_true]
  exact congrArg q.grid.cut (by omega)

/-- Recover the original physical label all the way through the upper cut,
even when several incoming labels land together. -/
theorem occPosition_cell (i : Fin q.grid.size) {f : AssignedStrips.Segment (q.charts w)}
    (hf : f ∈ q.middleSegments w i)
    (ht : t ∈ Ioc (q.grid.cut i.val) (q.grid.cut (i.val+1))) :
    q.occPosition s w hb ((q.strandBook s w hb).name f) t =
      ((q.cell i).f.F.withSpeeds (q.cell i).f.v).site (q.label w f) (t - (q.cell i).f.u) := by
  have dates := q.occ_segment_dates w f
  rw [(q.cellIndex_eq_iff w f i).mpr ((q.mem_middleSegments w i).mp hf)] at dates
  rw [q.occPosition_name s w hb f (by rw [dates.1, dates.2]; exact ht), dates.1]
  exact q.middle_site w i t hf

private theorem occ_duration (f : AssignedStrips.Segment (q.charts w)) :
    q.date f.top.level - q.date f.foot.level = f.chart.slab.T := by
  rw [(q.occ_segment_dates w f).1, (q.occ_segment_dates w f).2, q.segment_chart w f,
    chart_slab, (q.lifts _ w).length]

theorem occ_segment_speed (f : AssignedStrips.Segment (q.charts w)) : f.f.v ∈ Ioo 0 m.J := by
  have mem : f.f ∈ f.chart.slab.fs := f.mem
  rw [q.segment_chart w f, chart_slab] at mem
  exact (q.lifts _ w).wave_speed mem f.wave

/-- Lift the endpoint, keeping the starting point in its chosen copy. -/
private def Advances (J l r x y : ℝ) : Prop :=
  ∃ k : ℤ, y + k - x ∈ Ioc 0 (J * (r - l))

private theorem Advances.trans {J l r v x y a : ℝ} (h : Advances J l r x y)
    (g : Advances J r v y a) : Advances J l v x a := by
  obtain ⟨i, hi, hi'⟩ := h
  obtain ⟨k, hk, hk'⟩ := g
  refine ⟨i + k, ?_, ?_⟩ <;> rw [Int.cast_add]
  · linarith only [hi, hk]
  linarith only [hi', hk']

private theorem occ_segment_motion (f : AssignedStrips.Segment (q.charts w))
    (ht : t ∈ Ioc (q.date f.foot.level) (q.date f.top.level)) :
    Advances m.J (q.date f.foot.level) t f.foot.x
      (Int.fract (f.f.pos (q.date f.top.level - t))) := by
  let y := f.f.pos (q.date f.top.level - t)
  have diff : y - f.start = f.f.v * (t - q.date f.foot.level) := by
    unfold y AssignedStrips.Segment.start
    rw [← q.occ_duration w f, Backward.Front.pos, Backward.Front.pos]
    ring
  have shift : Int.fract y + ((⌊y⌋ - ⌊f.start⌋ : ℤ) : ℝ) - f.foot.x = y - f.start := by
    change _ - Int.fract f.start = _
    rw [Int.cast_sub]
    unfold Int.fract
    ring
  have speed := q.occ_segment_speed w f
  have pos := sub_pos.mpr ht.1
  refine ⟨⌊y⌋ - ⌊f.start⌋, ?_⟩
  rw [shift, diff]
  exact ⟨mul_pos speed.1 pos, mul_le_mul_of_nonneg_right speed.2.le pos.le⟩

/-- Concatenate the lifts at the common oriented point. At equality the
earlier path supplies the segment, including at a mixed time group. -/
private theorem occ_path {f g : AssignedStrips.Segment (q.charts w)}
    (path : StrandPath (q.strandBook s w hb).hit f g) :
    q.date f.foot.level < q.date g.top.level ∧
      ∀ t ∈ Ioc (q.date f.foot.level) (q.date g.top.level),
        ∃ h, (q.strandBook s w hb).name h = (q.strandBook s w hb).name f ∧
          t ∈ Ioc (q.date h.foot.level) (q.date h.top.level) ∧
          Advances m.J (q.date f.foot.level) t f.foot.x
            (Int.fract (h.f.pos (q.date h.top.level - t))) := by
  let a := q.strandBook s w hb
  induction path with
  | refl =>
    exact ⟨q.occ_segment_lt w f, fun _ ht => ⟨f, rfl, ht, q.occ_segment_motion w f ht⟩⟩
  | @tail x y prev step ih =>
    have join := step.1
    have left := ih.1
    rw [join] at left
    refine ⟨left.trans (q.occ_segment_lt w y), ?_⟩
    intro v hv
    rcases le_or_gt v (q.date x.top.level) with le | lt
    · exact ih.2 v ⟨hv.1, le⟩
    obtain ⟨h, same, mem, prior⟩ := ih.2 _ (right_mem_Ioc.mpr ih.1)
    have hx : h = x := q.occ_segment_unique s w hb
      (same.trans (a.name_iff.mpr (.inl prev))) mem (right_mem_Ioc.mpr (q.occ_segment_lt w x))
    subst h
    rw [sub_self, Backward.Front.pos, mul_zero, sub_zero, Int.fract_eq_self.mpr x.unit] at prior
    change Advances m.J _ (q.date x.top.level) _ x.top.x at prior
    rw [join] at prior lt
    have hy : v ∈ Ioc (q.date y.foot.level) (q.date y.top.level) := ⟨lt, hv.2⟩
    exact ⟨y, a.name_iff.mpr (.inr (.tail prev step)), hy,
      prior.trans (q.occ_segment_motion w y hy)⟩

/-- Every observation from a segment's open lower end to the end of
its name is represented by an actual segment, including the final cut. -/
theorem occ_current (f : AssignedStrips.Segment (q.charts w))
    (ht : t ∈ Ioc (q.date f.foot.level) (q.occTop s w hb ((q.strandBook s w hb).name f))) :
    ∃ g, (q.strandBook s w hb).name g = (q.strandBook s w hb).name f ∧
      t ∈ Ioc (q.date g.foot.level) (q.date g.top.level) := by
  rw [q.occTop_name] at ht
  obtain ⟨g, same, mem, _⟩ := (q.occ_path s w hb ((q.strandBook s w hb).path_last f)).2 t ht
  exact ⟨g, same, mem⟩

/-- The oriented displacement from any segment foot to a later observation
of this name is positive in a suitable lift and bounded by the solver speed. -/
theorem occ_motion (f : AssignedStrips.Segment (q.charts w)) :
    let k := (q.strandBook s w hb).name f
    q.date f.foot.level < q.occTop s w hb k ∧
      ∀ t ∈ Ioc (q.date f.foot.level) (q.occTop s w hb k), ∃ n : ℤ,
        let δ := Int.fract (orient w (q.occPosition s w hb k t)) + n - f.foot.x
        0 < δ ∧ δ ≤ m.J * (t - q.date f.foot.level) := by
  dsimp only
  rw [q.occTop_name]
  obtain ⟨lt, move⟩ := q.occ_path s w hb ((q.strandBook s w hb).path_last f)
  refine ⟨lt, ?_⟩
  intro v hv
  obtain ⟨g, same, mem, adv⟩ := move v hv
  rw [← same, q.occPosition_orient s w hb g mem]
  exact adv

/-- A retiring name ends on the actual edit, independently of the other
sites in the same time group. -/
theorem occ_arrives (i : z.PrefixIndex s b) :
    let a := q.strandBook s w hb
    ∀ k ∈ a.live i \ a.live (i.val+1),
      q.occTop s w hb k = (z.edit i).time ∧
      q.occPosition s w hb k (z.edit i).time = (z.edit i).site := by
  intro a k hk
  rw [← Finset.mem_val, (a.change i).1] at hk
  obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hk
  have top : f.top = q.point w (z.edit i) := mem_incoming.mp hf
  have hit : a.hit f.top := ⟨i, top.symm⟩
  have time : q.date f.top.level = (z.edit i).time := by
    rw [top, q.date_edit s hb w i]
  constructor
  · rw [q.occTop_name, a.last_of_hit hit, time]
  rw [← time, q.occPosition_top, top]
  change Cell.site w (Cell.site w (z.edit i).site) = _
  rw [Cell.site_site]
  exact Int.fract_eq_self.mpr ((z.edit i).before.site_mem _ _)

/-- Each new name, including each member of a fan, reaches a strictly
later upper observation and moves forward in its oriented coordinate. -/
theorem occ_departs (i : z.PrefixIndex s b) :
    let a := q.strandBook s w hb
    ∀ k ∈ a.live (i.val+1) \ a.live i,
      (z.edit i).time < q.occTop s w hb k ∧
      ∀ t ∈ Ioc (z.edit i).time (q.occTop s w hb k), ∃ n : ℤ,
        let δ := Int.fract (orient w (q.occPosition s w hb k t)) + n -
          Int.fract (orient w (z.edit i).site)
        0 < δ ∧ δ ≤ m.J * (t - (z.edit i).time) := by
  intro a k hk
  rw [← Finset.mem_val, (a.change i).2] at hk
  obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hk
  have foot : f.foot = q.point w (z.edit i) := mem_outgoing.mp hf
  have motion := q.occ_motion s w hb f
  rw [foot, q.date_edit s hb w i] at motion
  exact motion

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
