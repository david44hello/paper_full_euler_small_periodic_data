-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolContact
public import PeriodicEuler.PoolOccurrence

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Crossings PrefixLink.CrossingGeometry
open ShortChoice.Sites (signed signed_same)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b t : ℝ}

/-- A nonzero signed entry selects an actual path, including at the final stage. -/
private theorem wall_path {k : ℕ} (hk : k ≤ z.data.size) {x : ℝ}
    (live : signed (z.drawing.stage k .contact) x ≠ 0) :
    ∃ g ∈ z.drawing.paths k .contact, g.σ ≠ 0 ∧ Int.fract (g.x 0) = x := by
  have start : Same (z.drawing.stage k .contact) (z.drawing.start k .contact) := by
    rcases hk.eq_or_lt with rfl | lt
    · exact (z.tracks.final .contact).same
    exact (z.tracks.layout.launch k lt .contact).same
  rw [signed_same start, signed, Diagram.start, List.map_map] at live
  by_contra absent
  apply live
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
  change (if Int.fract (g.x 0) = x then g.σ else 0) = 0
  split
  · rename_i eq
    exact by_contra fun ne => absent ⟨g, hg, ne, eq⟩
  rfl

private theorem wall_label {r a T : ℝ} {g : Track} (path : z.Piecewise .contact r T g)
    (ha : a ∈ Ioo 0 T) (c : z.FlightAt t) (clock : t = r + a) :
    ∃ n ∈ c.F.labels, (c.x.entries n).kind = some (.contact, g.σ) ∧ c.v n = 0 ∧
      ∀ v : ℝ, (c.F.withSpeeds c.v).site n (v - c.u) = Int.fract (g.x 0) := by
  subst t
  obtain ⟨n, hn, kind, site⟩ := (path.label_at ha c).exists
  have zero : c.v n = 0 := c.physical_band hn kind
  refine ⟨n, hn, kind, zero, fun v => ?_⟩
  rw [path.stationary a (Ioo_subset_Icc_self ha)] at site
  simpa only [FreeFlight.Scene.site, FreeFlight.Scene.track, FreeFlight.Scene.withSpeeds,
    zero, zero_mul, add_zero] using site

variable (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

/-- An interior observation after the hit identifies a nonzero contact in
the cell's actual scene. Its affine flight stays at the edit site, including
both endpoint evaluations. -/
theorem wall_contact_in_cell (i : z.PrefixIndex s b) (hk : (z.drawing.event i).k ≠ 0)
    (a : Fin q.grid.size) (ht : t ∈ q.grid.cell a) (seen : (z.edit i).time ≤ t) :
    let c := (q.cell a).f
    ∃ n ∈ c.F.labels, ∃ σ : ℝ, σ ≠ 0 ∧ (c.x.entries n).kind = some (.contact, σ) ∧
      c.v n = 0 ∧ ∀ v : ℝ, (c.F.withSpeeds c.v).site n (v - c.u) = (z.edit i).site := by
  let k := ((z.physicalRun s).stage (s+t)).val
  have last : k ≤ z.data.size := Nat.le_of_lt_succ ((z.physicalRun s).stage (s+t)).isLt
  have hi : i.val < z.data.size := (z.toIndex i).isLt
  have point : z.drawing.point i = (z.edit i).point := (z.tracks.clock hi).1
  have time : z.drawing.time (i.val+1) = (z.edit i).time := congrArg Prod.fst point
  have site : Int.fract (z.drawing.site i) = (z.edit i).site := congrArg Prod.snd point
  have past : i.val < k :=
    (z.tracks.layout.observe s (s+t) hi).mpr (add_le_add_right (time.trans_le seen) s)
  obtain ⟨g, hg, nz, atSite⟩ := wall_path last (z.contact_at_stage hi hk past.le last)
  let c := q.cell a
  have pos : 0 < t - c.f.u := sub_pos.mpr (c.left.trans_lt ht.1)
  have lt : t - c.f.u < c.f.Δ := sub_lt_iff_lt_add'.mpr (ht.2.trans_le c.right)
  have ordinary : z.OrdinaryTime (s+t-s) := by
    rw [add_sub_cancel_left]
    exact (c.f.atTime pos lt).ordinary
  have elapsed := z.stage_inside s ordinary
  rw [add_sub_cancel_left] at elapsed
  obtain ⟨n, hn, kind, zero, fixed⟩ := wall_label (z.tracks.follow k last .contact g hg)
    elapsed (c.f.atTime pos lt) (add_sub_cancel _ _).symm
  exact ⟨n, hn, g.σ, nz, kind, zero, fun v => (fixed v).trans (atSite.trans site)⟩

/-- In the open cell the sound and the persistent contact have distinct
physical labels, hence distinct circular sites. -/
theorem occ_wall_open (i : z.PrefixIndex s b) (hk : (z.drawing.event i).k ≠ 0)
    (f : AssignedStrips.Segment (q.charts w))
    (ht : t ∈ Ioo (q.date f.foot.level) (q.date f.top.level)) (seen : (z.edit i).time ≤ t) :
    q.occPosition s w hb ((q.strandBook s w hb).name f) t ≠ (z.edit i).site := by
  let a := q.cellIndex w f
  have inside : t ∈ q.grid.cell a := by
    rw [(q.occ_segment_dates w f).1, (q.occ_segment_dates w f).2] at ht
    exact ht
  have mem : f ∈ q.middleSegments w a :=
    (q.mem_middleSegments w a).mpr ((q.cellIndex_eq_iff w f a).mp rfl)
  obtain ⟨n, hn, σ, _, kind, _, fixed⟩ := q.wall_contact_in_cell s i hk a inside seen
  rw [q.occPosition_cell s w hb a mem ⟨inside.1, inside.2.le⟩]
  intro eq
  let c := q.cell a
  have pos : 0 < t - c.f.u := sub_pos.mpr (c.left.trans_lt inside.1)
  have lt : t - c.f.u < c.f.Δ := sub_lt_iff_lt_add'.mpr (inside.2.trans_le c.right)
  have same : q.label w f = n := c.f.tune.adjustment.regular.separated.injective
    (c.f.clear _ lt _ ⟨pos, le_rfl⟩) (q.label_spec w f).1 hn (eq.trans (fixed t).symm)
  rw [← same, q.label_kind w f] at kind
  have bad : PassageWindow.family w = .contact := congrArg Prod.fst (Option.some.inj kind)
  cases w <;> cases bad

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
