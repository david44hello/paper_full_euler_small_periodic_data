-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabList
public import PeriodicEuler.SlabJoin
public import PeriodicEuler.ShortObserved

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {l r a b : ℝ} {w : Bool} {n : ℕ}

namespace Cell

variable {c : Cell z l r} {g : Backward.Front}

/-- An oriented representative is recovered by reflecting its physical site
back into the half-open unit interval. This includes the seam. -/
theorem site_site (w : Bool) (x : ℝ) : site w (site w x) = Int.fract x := by
  have e : site w x = (if w then x else -x) + ((-⌊if w then x else -x⌋ : ℤ) : ℝ) := by
    simp only [site, Int.fract, Int.cast_neg, sub_eq_add_neg]
  rw [e, site_copy]

theorem site_coe (w : Bool) (x : ℝ) :
    (site w x : Circle) = if w then (x : Circle) else -(x : Circle) := by
  cases w <;> simp only [site, Bool.false_eq_true, ite_false, ite_true,
    AddCircle.coe_fract, AddCircle.coe_neg]

theorem copy_site (hi : n ∈ c.f.F.labels) (k : ℤ) (v : ℝ) :
    site w (((c.front w n).offset k).pos (r-v)) =
      (c.f.F.withSpeeds c.f.v).site n (v-c.f.u) := by
  rw [c.position, site_copy, coord_site hi]

/-- Compare at the open midpoint. Several incoming labels can have the same
upper endpoint, but their physical sites here are distinct. -/
theorem label_unique {n' : ℕ} (hn : n ∈ c.f.F.labels) (hn' : n' ∈ c.f.F.labels)
    {k k' : ℤ} (eq : (c.front w n).offset k = (c.front w n').offset k') : n = n' := by
  apply c.f.tune.adjustment.regular.separated.injective
    (c.f.clear _ c.f.lt _ ⟨c.f.pos, le_rfl⟩) hn hn'
  exact (copy_site (w := w) hn k ((l+r)/2)).symm.trans
    (by rw [eq]; exact copy_site hn' k' ((l+r)/2))

theorem Lift.existsUnique_label (Q : c.Lift w) (hg : g ∈ Q.slab.fs) :
    ∃! n, n ∈ c.f.F.labels ∧ ∃ k : ℤ, g = (c.front w n).offset k := by
  obtain ⟨i, hi, k, rfl⟩ := Q.origin g hg
  refine ⟨i, ⟨hi, k, rfl⟩, ?_⟩
  rintro n ⟨hn, k', eq⟩
  exact label_unique hn hi eq.symm

/-- The finite lift includes the translate whose upper end lies in [0,1). -/
theorem Lift.representative (Q : c.Lift w) (hn : n ∈ c.f.F.labels) :
    ∃ k : ℤ, (c.front w n).offset k ∈ Q.slab.fs ∧
      ((c.front w n).offset k).x ∈ Ico (0 : ℝ) 1 := by
  let x := (c.front w n).x
  let k := -⌊x⌋
  have unit : ((c.front w n).offset k).x ∈ Ico (0 : ℝ) 1 := by
    change x + (k : ℝ) ∈ Ico (0 : ℝ) 1
    rw [show x + (k : ℝ) = Int.fract x by simp [k, Int.fract, sub_eq_add_neg]]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine ⟨k, Q.cover n hn k r (right_mem_Icc.mpr c.time.le) ?_, unit⟩
  rw [sub_self, Backward.Front.pos, mul_zero, sub_zero]
  constructor <;> linarith only [m.one, unit.1, unit.2]

/-- An ordinary right cut still lies strictly before this flight's landing. -/
theorem flight_at_right (c : Cell z l r) (f : z.FlightAt b) (cut : r = b) :
    ∃ (pos : 0 < b-c.f.u) (lt : b-c.f.u < c.f.Δ), f = c.f.atTime pos lt := by
  have pos := sub_pos.mpr ((c.left.trans_lt c.time).trans_eq cut)
  have stop : b < c.f.u + c.f.Δ := by
    refine lt_of_le_of_ne (cut.ge.trans c.right) ?_
    intro eq
    exact c.f.land.not_ordinary (eq ▸ f.ordinary)
  have lt := sub_lt_iff_lt_add'.mpr stop
  exact ⟨pos, lt, f.unique (c.f.atTime pos lt)⟩

end Cell

namespace Division
variable (q : Division z a b) (w : Bool) (s : AssignedStrips.Segment (q.charts w))

/-- Forward index of the physical cell carrying this backward segment. -/
def cellIndex : Fin q.grid.size :=
  (Fin.mk s.i.val (by simpa only [length_charts] using s.i.isLt)).rev

theorem cellIndex_eq_iff (i : Fin q.grid.size) :
    q.cellIndex w s = i ↔ s.i.val = i.rev.val := by
  constructor
  · rintro rfl
    simp only [cellIndex, Fin.rev_rev]
  intro h
  rw [← Fin.rev_rev i]
  exact congrArg Fin.rev (Fin.ext h)

theorem segment_chart : s.chart = q.chart w (q.cellIndex w s) := by
  rw [AssignedStrips.Segment.chart, Fin.getElem_fin, q.getElem_charts w
    (show s.i.val < q.grid.size by simpa only [length_charts] using s.i.isLt)]
  rfl

theorem existsUnique_label :
    ∃! n, n ∈ (q.cell (q.cellIndex w s)).f.F.labels ∧
      ∃ k : ℤ, s.f = ((q.cell (q.cellIndex w s)).front w n).offset k := by
  apply (q.lifts (q.cellIndex w s) w).existsUnique_label
  have mem : s.f ∈ s.chart.slab.fs := s.mem
  rwa [q.segment_chart w s, chart_slab] at mem

def label : ℕ := (q.existsUnique_label w s).exists.choose

theorem label_spec :
    q.label w s ∈ (q.cell (q.cellIndex w s)).f.F.labels ∧
      ∃ k : ℤ, s.f = ((q.cell (q.cellIndex w s)).front w (q.label w s)).offset k :=
  (q.existsUnique_label w s).exists.choose_spec

theorem label_eq {i : Fin q.grid.size} (idx : q.cellIndex w s = i)
    (hn : n ∈ (q.cell i).f.F.labels) {k : ℤ} (eq : s.f = ((q.cell i).front w n).offset k) :
    q.label w s = n := by
  subst i
  exact (q.existsUnique_label w s).unique (q.label_spec w s) ⟨hn, k, eq⟩

/-- Reflection changes the spatial coordinate only. Both families retain
the signed strength from the live scene. -/
def strength : ℝ := (q.cell (q.cellIndex w s)).f.F.σ (q.label w s)

theorem strength_eq {i : Fin q.grid.size} (idx : q.cellIndex w s = i)
    (lab : q.label w s = n) : q.strength w s = (q.cell i).f.F.σ n := by
  rw [strength, idx, lab]

theorem label_kind :
    ((q.cell (q.cellIndex w s)).f.x.entries (q.label w s)).kind =
      some (PassageWindow.family w, q.strength w s) := by
  obtain ⟨hn, k, eq⟩ := q.label_spec w s
  have hw := s.wave
  rw [eq, Cell.wave] at hw
  obtain ⟨σ, kind⟩ := hw
  have run := (q.cell (q.cellIndex w s)).f.depart.forget
  rw [strength, (Clock.tight run (d.script.safe d.scale run)).strength _ hn,
    Entry.strength, kind]

/-- The upper position is canonical even at a multiple arrival. -/
theorem segment_top {i : Fin q.grid.size} (idx : q.cellIndex w s = i)
    (lab : q.label w s = n) :
    s.top.x = Cell.site w (((q.cell i).f.F.withSpeeds (q.cell i).f.v).site n
      (q.grid.cut (i.val+1) - (q.cell i).f.u)) := by
  subst i
  subst n
  obtain ⟨hn, k, eq⟩ := q.label_spec w s
  rw [← Cell.copy_site (w := w) hn k, ← eq, sub_self, Backward.Front.pos, mul_zero,
    sub_zero, Cell.site_site, Int.fract_eq_self.mpr s.unit]
  rfl

/-- The level and physical label determine the segment, even if other
incoming labels have exactly the same top. -/
theorem segment_ext {t : AssignedStrips.Segment (q.charts w)} (idx : s.i.val = t.i.val)
    (lab : q.label w s = q.label w t) : s = t := by
  have same : q.cellIndex w s = q.cellIndex w t :=
    (q.cellIndex_eq_iff w s _).mpr (idx.trans ((q.cellIndex_eq_iff w t _).mp rfl))
  have top : s.f.x = t.f.x :=
    (q.segment_top w s same lab).trans (q.segment_top w t rfl rfl).symm
  obtain ⟨_, k, hs⟩ := q.label_spec w s
  obtain ⟨_, k', ht⟩ := q.label_spec w t
  rw [same, lab] at hs
  rw [hs, ht] at top
  simp only [Backward.Front.offset, add_right_inj, Int.cast_inj] at top
  rw [top] at hs
  have fronts := hs.trans ht.symm
  have levels : s.i = t.i := Fin.ext idx
  cases s
  cases t
  cases levels
  cases fronts
  rfl

/-- Each live wave supplies a segment at the reversed cell index. Keep the
label as well as the strength so incoming tickets can be read by name. -/
theorem exists_segment (i : Fin q.grid.size) (hn : n ∈ (q.cell i).f.F.labels)
    (kind : ∃ σ, ((q.cell i).f.x.entries n).kind = some (PassageWindow.family w, σ)) :
    ∃ s : AssignedStrips.Segment (q.charts w), s.i.val = i.rev.val ∧ q.label w s = n ∧
      q.strength w s = (q.cell i).f.F.σ n ∧
      s.top.x = Cell.site w (((q.cell i).f.F.withSpeeds (q.cell i).f.v).site n
        (q.grid.cut (i.val+1) - (q.cell i).f.u)) := by
  obtain ⟨k, mem, unit⟩ := (q.lifts i w).representative hn
  let s : AssignedStrips.Segment (q.charts w) :=
    ⟨⟨i.rev.val, by simpa only [length_charts] using i.rev.isLt⟩,
      ((q.cell i).front w n).offset k, by
        rw [Fin.getElem_fin, q.getElem_charts_rev w i, chart_slab]
        exact mem, (Cell.wave k).mpr kind, unit⟩
  have idx : q.cellIndex w s = i := (q.cellIndex_eq_iff w s i).mpr rfl
  have lab := q.label_eq w s idx hn (k := k) rfl
  exact ⟨s, rfl, lab, q.strength_eq w s idx lab, q.segment_top w s idx lab⟩

/-- A ticket at the landing reads the incoming position on the actual
moved scene. Equal sites give equal tops at this level. -/
theorem exists_segment_at (i : Fin q.grid.size) {x : ℝ}
    (finish : (q.cell i).f.u + (q.cell i).f.Δ = q.grid.cut (i.val+1))
    (h : AtSound (((q.cell i).f.F.withSpeeds (q.cell i).f.v).move (q.cell i).f.Δ)
      (q.cell i).f.x.entries (PassageWindow.family w) x n) :
    ∃ s : AssignedStrips.Segment (q.charts w), s.i.val = i.rev.val ∧ q.label w s = n ∧
      q.strength w s = (q.cell i).f.F.σ n ∧ s.top.x = Cell.site w x := by
  obtain ⟨hn, site, kind⟩ := h
  obtain ⟨s, idx, lab, str, top⟩ := q.exists_segment w i hn kind
  rw [FreeFlight.Scene.move_site_zero] at site
  have elapsed : q.grid.cut (i.val+1) - (q.cell i).f.u = (q.cell i).f.Δ :=
    sub_eq_iff_eq_add'.mpr finish.symm
  rw [elapsed, site] at top
  exact ⟨s, idx, lab, str, top⟩

theorem uppermost (hab : a < b) :
    ∃ i : Fin q.grid.size, i.rev.val = 0 ∧ q.grid.cut (i.val+1) = b := by
  have pos : 0 < q.grid.size := Nat.pos_of_ne_zero fun e =>
    hab.ne (q.grid.first.symm.trans ((congrArg q.grid.cut e.symm).trans q.grid.last))
  refine ⟨(⟨0, pos⟩ : Fin q.grid.size).rev, by rw [Fin.rev_rev], ?_⟩
  rw [Fin.val_rev]
  exact (congrArg q.grid.cut (Nat.sub_add_cancel pos)).trans q.grid.last

/-- At an ordinary terminal cut all shocks are read from level zero, with
the reflected family using the negative of the physical circle position. -/
theorem incidence (hab : a < b) (f : z.FlightAt b) :
    Incidence f (q.charts w) (q.strength w) w := by
  obtain ⟨i, zero, cut⟩ := q.uppermost hab
  obtain ⟨pos, lt, same⟩ := (q.cell i).flight_at_right f cut
  rw [same]
  intro n hn
  obtain ⟨live, kind, _⟩ := ((q.cell i).f.atTime pos lt).mem_shockLabels.mp hn
  obtain ⟨s, idx, _, str, top⟩ := q.exists_segment w i live ⟨_, kind⟩
  refine ⟨s, idx.trans zero, str, ?_⟩
  have time := congrArg (fun t => t - (q.cell i).f.u) cut
  rw [top, Cell.site_coe, time]
  simp only [FlightAt.entropyJump, FlightAt.atTime, periodLift, AddCircle.coe_equivIoc]

end Division
end Cycle.Driver.End
end PeriodicEuler
end
end
