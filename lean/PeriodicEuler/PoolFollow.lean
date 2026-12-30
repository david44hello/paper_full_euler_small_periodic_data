-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolOccurrence
public import PeriodicEuler.StrandPlace
public import PeriodicEuler.SlabDate

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open AssignedStrips (Point)
open Backward (elapsed)
open PeriodicLift (Link)
open Cycle.SlabMoves (incoming outgoing mem_incoming mem_outgoing)
open InitialBoundary (orient)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (w : Bool) (hb : z.OrdinaryTime b)

/-- Backward time at a retained level, measured from the new terminal cut. -/
theorem occ_elapsed_drop {l n : ℕ} (hl : l ≤ n) :
    elapsed (((q.slabs w).drop l).take (n - l)) = q.date l - q.date n := by
  have h := q.elapsed_take w (l + (n - l))
  rw [List.take_add, PeriodicLift.elapsed_append, q.elapsed_take, Nat.add_sub_of_le hl] at h
  unfold date
  linarith only [h]

private theorem occ_drop_segment (f : AssignedStrips.Segment (q.charts w)) :
    (q.slabs w).drop f.top.level = f.chart.slab :: (q.slabs w).drop f.foot.level := by
  change (q.slabs w).drop f.i.val = f.chart.slab :: (q.slabs w).drop (f.i.val + 1)
  rw [← q.map_slab_charts, ← List.map_drop, List.drop_eq_getElem_cons f.i.isLt,
    List.map_cons, List.map_drop]
  rfl

/-- Join in the suffix itself. Use the outgoing front's actual foot in
the lift and translate the incoming front there within the padded window. -/
theorem occ_anchor_join {l : ℕ} {f g : AssignedStrips.Segment (q.charts w)}
    (join : f.top = g.foot) (hl : l ≤ g.top.level) :
    Link ((q.slabs w).drop l) ⟨q.date l - q.date f.top.level, f.f.x⟩
      ⟨q.date l - q.date g.top.level, g.f.x⟩ := by
  let pre := ((q.slabs w).drop l).take (g.top.level - l)
  have run : (q.slabs w).drop l =
      pre ++ g.chart.slab :: f.chart.slab :: (q.slabs w).drop f.foot.level := by
    have split := (List.take_append_drop (g.top.level - l) ((q.slabs w).drop l)).symm
    rw [List.drop_drop, Nat.add_sub_of_le hl, q.occ_drop_segment w g, ← join,
      q.occ_drop_segment w f] at split
    exact split
  have duration : q.date g.top.level - q.date g.foot.level = g.chart.slab.T := by
    rw [(q.occ_segment_dates w g).1, (q.occ_segment_dates w g).2,
      q.segment_chart w g, chart_slab, (q.lifts _ w).length]
  have time : q.date l - q.date f.top.level = elapsed pre + g.chart.slab.T := by
    rw [join, ← duration, show elapsed pre = _ from q.occ_elapsed_drop w hl]
    ring
  obtain ⟨L, U, M, windows⟩ := q.padded w
  have wf := (windows f.chart (List.getElem_mem f.i.isLt)).1
  obtain ⟨wg, low, high⟩ := windows g.chart (List.getElem_mem g.i.isLt)
  have pos : g.start ∈ Icc (L - 1) U := by
    obtain ⟨left, right⟩ := abs_le.mp (g.travel wg.speed)
    constructor
    · linarith only [left, g.unit.1, low]
    · linarith only [right, g.unit.2, high]
  have shift : f.f.x = g.start + (-⌊g.start⌋ : ℤ) := by
    have hx : f.f.x = Int.fract g.start := congrArg Point.x join
    rw [hx, Int.fract, Int.cast_neg, sub_eq_add_neg]
  obtain ⟨a, ha, wave, ax, _⟩ :=
    AssignedStrips.copy_in_window wf f.mem f.wave pos ⟨_, shift⟩
  have rule := q.adjacent w (q.joint w) f.i g.i (congrArg Point.level join)
  have pass := Link.join run rule (g := a) (f := g.f) (x := g.start)
    ⟨ha, wave, ax⟩ ⟨g.mem, g.wave, rfl⟩
  rw [ax] at pass
  rw [time, ← q.occ_elapsed_drop w hl, shift]
  exact .trans (.symm (.copy _ (-⌊g.start⌋))) pass

/-- Any two retained segments of one occurrence are linked in the
shortened diagram, even across breaks at unrelated edit sites. -/
theorem occ_same_link {l : ℕ} {f g : AssignedStrips.Segment (q.charts w)}
    (same : (q.strandBook s w hb).name f = (q.strandBook s w hb).name g)
    (hf : l ≤ f.top.level) (hg : l ≤ g.top.level) :
    Link ((q.slabs w).drop l) ⟨q.date l - q.date f.top.level, f.f.x⟩
      ⟨q.date l - q.date g.top.level, g.f.x⟩ := by
  let a := q.strandBook s w hb
  have chain {x y : AssignedStrips.Segment (q.charts w)}
      (path : StrandPath a.hit x y) (hy : l ≤ y.top.level) :
      Link ((q.slabs w).drop l) ⟨q.date l - q.date x.top.level, x.f.x⟩
        ⟨q.date l - q.date y.top.level, y.f.x⟩ := by
    induction path with
    | refl => exact .refl _
    | @tail u v _ step ih =>
      have hu : l ≤ u.top.level := by
        rw [step.1]
        exact hy.trans (Nat.le_succ _)
      exact .trans (ih hu) (q.occ_anchor_join w step.1 hy)
  exact (a.name_iff.mp same).elim (fun path => chain path hg) (fun path => .symm (chain path hf))

private theorem occ_date_anti : Antitone q.date :=
  fun _ _ le => q.grid.mono (Nat.sub_le_sub_left le _)

/-- A segment born strictly before the terminal cut is retained in the suffix. -/
theorem occ_retained {l : ℕ} {f : AssignedStrips.Segment (q.charts w)}
    (lt : q.date f.foot.level < q.date l) : l ≤ f.top.level :=
  le_of_not_gt fun h => lt.not_ge (q.occ_date_anti (show f.foot.level ≤ l from h))

/-- The clipped sample is an upper node. The half-open lifetime convention
selects the segment arriving at the node, also when several sites share it. -/
theorem occ_clipped_top {l : ℕ} (f : AssignedStrips.Segment (q.charts w))
    (hl : l ≤ f.top.level) :
    let k := (q.strandBook s w hb).name f
    ∃ g, (q.strandBook s w hb).name g = k ∧ l ≤ g.top.level ∧
      min (q.date l) (q.occTop s w hb k) = q.date g.top.level := by
  let k := (q.strandBook s w hb).name f
  let t := min (q.date l) (q.occTop s w hb k)
  have ht : t ∈ Ioc (q.date f.foot.level) (q.occTop s w hb k) :=
    ⟨(q.occ_segment_lt w f).trans_le (le_min (q.occ_date_anti hl)
      (q.occTop_bounds s w hb f).1), min_le_right _ _⟩
  obtain ⟨g, same, mem⟩ := q.occ_current s w hb f ht
  refine ⟨g, same, q.occ_retained w (mem.1.trans_le (min_le_left _ _)), mem.2.antisymm ?_⟩
  obtain ⟨n, eq⟩ : ∃ n, t = q.date n := by
    rcases min_choice (q.date l) (q.occTop s w hb k) with left | right
    · exact ⟨l, left⟩
    exact ⟨_, right.trans (q.occTop_name s w hb f)⟩
  rw [eq] at mem ⊢
  exact q.occ_date_anti (q.occ_retained w mem.1)

/-- Follow the clipped sample back to any retained segment of its name.
This comparison needs no arriving wave at the foot of that segment. -/
theorem occ_clipped_link {l : ℕ} (f : AssignedStrips.Segment (q.charts w))
    (hl : l ≤ f.top.level) :
    let k := (q.strandBook s w hb).name f
    let t := min (q.date l) (q.occTop s w hb k)
    Link ((q.slabs w).drop l)
      ⟨q.date l - t, Int.fract (orient w (q.occPosition s w hb k t))⟩
      ⟨q.date l - q.date f.top.level, f.f.x⟩ := by
  obtain ⟨g, same, hg, time⟩ := q.occ_clipped_top s w hb f hl
  dsimp only
  rw [time, ← same, q.occPosition_orient s w hb g (right_mem_Ioc.mpr (q.occ_segment_lt w g)),
    sub_self, Backward.Front.pos, mul_zero, sub_zero, Int.fract_eq_self.mpr g.unit]
  exact q.occ_same_link s w hb same hg hl

/-- In the coordinates of the shortened list, the original front at its
new slab index links to the clipped sample, including for birth segments. -/
theorem occ_clipped_anchor {l : ℕ} (f : AssignedStrips.Segment (q.charts w))
    (hl : l ≤ f.top.level) :
    let ds := (q.slabs w).drop l
    let k := (q.strandBook s w hb).name f
    let t := min (q.date l) (q.occTop s w hb k)
    Link ds ⟨elapsed (ds.take (f.i.val - l)), f.f.x⟩
      (Compete.Scene.anchor w (q.date l) (t, q.occPosition s w hb k t)) := by
  have h := (q.occ_clipped_link s w hb f hl).symm
  rw [← q.occ_elapsed_drop w hl] at h
  exact h

/-- Point-through at an actual edit strictly before the terminal node.
Any arrival supplies the incoming lift, including at a multiple arrival. -/
theorem occ_point_link (l : ℕ) (i : z.PrefixIndex s b)
    (lt : (z.edit i).time < q.date l)
    (arr : incoming (q.charts w) (q.point w (z.edit i)) ≠ 0)
    (g : AssignedStrips.Segment (q.charts w))
    (hg : g ∈ outgoing (q.charts w) (q.point w (z.edit i))) :
    let T := q.date l
    let k := (q.strandBook s w hb).name g
    let t := min T (q.occTop s w hb k)
    Link ((q.slabs w).drop l)
      ⟨T - t, Int.fract (orient w (q.occPosition s w hb k t))⟩
      ⟨T - (z.edit i).time, Int.fract (orient w (z.edit i).site)⟩ := by
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero arr
  have top := mem_incoming.mp hf
  have foot := mem_outgoing.mp hg
  have hl : l ≤ g.top.level := q.occ_retained w (by
    rw [foot, q.date_edit s hb w i]
    exact lt)
  have back := (q.occ_anchor_join w (top.trans foot.symm) hl).symm
  change Link _ _ ⟨q.date l - q.date f.top.level, f.top.x⟩ at back
  rw [top, q.date_edit s hb w i] at back
  exact .trans (q.occ_clipped_link s w hb g hl) back

/-- The link premise of `Compete.Scene.Local.point_of_links` in the
occurrence book, with the incoming and outgoing sets of names. -/
theorem occ_point_links (l : ℕ) (i : z.PrefixIndex s b)
    (lt : (z.edit i).time < q.date l) :
    let a := q.strandBook s w hb
    (a.live i.val \ a.live (i.val + 1)).Nonempty →
      ∀ k ∈ a.live (i.val + 1) \ a.live i.val,
        let T := q.date l
        let t := min T (q.occTop s w hb k)
        Link ((q.slabs w).drop l)
          (Compete.Scene.anchor w T (t, q.occPosition s w hb k t))
          (Compete.Scene.anchor w T ((z.edit i).time, (z.edit i).site)) := by
  intro a arr k hk
  obtain ⟨r, hr⟩ := arr
  rw [← Finset.mem_val, (a.change i).1] at hr
  rw [← Finset.mem_val, (a.change i).2] at hk
  obtain ⟨f, hf, _⟩ := Multiset.mem_map.mp hr
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hk
  exact q.occ_point_link s w hb l i lt (Multiset.ne_zero_iff_exists_mem.mpr ⟨f, hf⟩) g hg

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
