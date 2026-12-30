-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolMesh
public import PeriodicEuler.PoolSpeed
public import PeriodicEuler.PoolDisplacement
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Backward (Cut elapsed)
open AssignedStrips (carry advance)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b t : ℝ} (q : z.Division 0 b)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (hb : z.OrdinaryTime b) (small : m.J * b < 1 / 2) (w : Bool)

/-- Both meshes use the division's actual cells and oriented lifts. -/
def asPool : PoolMesh z b ∅ where
  pos := hb.1.1
  bound := hb.1.2.le
  short := small
  grid := q.grid
  clear := by
    intro i hi v hv
    simpa only [Finset.union_empty] using (q.cell ⟨i,hi⟩).clear v hv
  interior := fun i hi h => Finset.mem_union_left _ (q.hit i hi h)
  cell := q.cell
  lifts := q.lifts
  forward := fun i f => (q.lifts i f).forward start

@[simp] theorem asPool_grid : (q.asPool start hb small).grid = q.grid := rfl

@[simp] theorem asPool_cell (r : Fin q.grid.size) :
    (q.asPool start hb small).cell r = q.cell r := rfl

@[simp] theorem asPool_lifts (r : Fin q.grid.size) :
    (q.asPool start hb small).lifts r w = q.lifts r w := rfl

@[simp] theorem asPool_slabs : (q.asPool start hb small).slabs w = q.slabs w := rfl

theorem date_rev (r : Fin q.grid.size) :
    q.date r.rev.val = q.grid.cut (r.val + 1) := by
  rw [date, Fin.val_rev, Nat.sub_sub_self r.isLt]

theorem date_rev_succ (r : Fin q.grid.size) :
    q.date (r.rev.val + 1) = q.grid.cut r := by
  rw [date, Fin.val_rev, show q.grid.size - (q.grid.size - (r.val + 1) + 1) = r.val by
    have := r.isLt
    omega]

theorem pool_node_iff :
    t ∈ ((q.asPool start hb small).mesh w).node ↔
      t ∈ Ioc 0 b ∧ (t = b ∨ t ∈ z.ticketTimes) := by
  rw [PoolMesh.mesh_node, PoolMesh.mem_nodes, Finset.union_empty]

theorem pool_date_mem {i : ℕ} (hi : i < q.grid.size) :
    q.date i ∈ ((q.asPool start hb small).mesh w).node := by
  let r : Fin q.grid.size := ⟨i,hi⟩
  have eq := q.date_rev r.rev
  rw [Fin.rev_rev] at eq
  exact ⟨r.rev,eq.symm⟩

theorem pool_ticket_mem (ht : t ∈ Ioc 0 b) (ticket : t ∈ z.ticketTimes) :
    t ∈ ((q.asPool start hb small).mesh w).node :=
  (q.asPool start hb small).ticket_mem ht ticket

theorem pool_edit_mem (s : ℝ) (i : z.PrefixIndex s b) :
    (z.edit i).time ∈ ((q.asPool start hb small).mesh w).node := by
  obtain ⟨ht, ticket⟩ := z.encounter_time s hb i.isLt
  exact q.pool_ticket_mem start hb small w ⟨ht.1,ht.2.le⟩ ticket

theorem pool_prefix_mem (s : ℝ) {e : ℕ} (he : e < ((z.physicalRun s).stage (s+b)).val) :
    z.drawing.time (e+1) ∈ ((q.asPool start hb small).mesh w).node := by
  let i : z.PrefixIndex s b := ⟨e,he⟩
  have eq : z.drawing.time (e+1) = (z.edit i).time :=
    congrArg Prod.fst (z.tracks.clock (z.toIndex i).isLt).1
  rw [eq]
  exact q.pool_edit_mem start hb small w s i

/-- The launch cut is allowed as well, with empty slab list. -/
theorem asPool_ds_date {i : ℕ} (hi : i ≤ q.grid.size) :
    (q.asPool start hb small).ds w (q.date i) = (q.slabs w).drop i := by
  have h := (q.asPool start hb small).ds_cut w (Nat.sub_le q.grid.size i)
  rw [asPool_grid, asPool_slabs, Nat.sub_sub_self hi] at h
  exact h

theorem pool_ds_date {i : ℕ} (hi : i < q.grid.size) :
    ((q.asPool start hb small).mesh w).ds (q.date i) = (q.slabs w).drop i :=
  q.asPool_ds_date start hb small w hi.le

theorem pool_ds_node (ht : t ∈ ((q.asPool start hb small).mesh w).node) :
    q.level t < q.grid.size ∧ q.date (q.level t) = t ∧
    ((q.asPool start hb small).mesh w).ds t = (q.slabs w).drop (q.level t) := by
  change t ∈ Set.range (fun r : Fin q.grid.size => q.grid.cut (r.val+1)) at ht
  obtain ⟨r,hr⟩ := ht
  rw [q.level_eq hr]
  have eq := (q.date_rev r).trans hr
  exact ⟨r.rev.isLt,eq,eq ▸ q.pool_ds_date start hb small w r.rev.isLt⟩

/-- Drop exactly the slabs separating the two dates. -/
theorem pool_drop_date {i k : ℕ} (hik : i ≤ k) (hk : k ≤ q.grid.size) :
    (((q.asPool start hb small).mesh w).ds (q.date i)).drop (k-i) =
      ((q.asPool start hb small).mesh w).ds (q.date k) := by
  rw [PoolMesh.mesh_ds, PoolMesh.mesh_ds, q.asPool_ds_date start hb small w (hik.trans hk),
    q.asPool_ds_date start hb small w hk, List.drop_drop, Nat.add_sub_of_le hik]

/-- Whole slabs from the date at level i to the earlier date at level k.
The same formula includes equal dates and the knot at launch. -/
theorem pool_suffix {i k : ℕ} (hik : i ≤ k) (hk : k ≤ q.grid.size) :
    let D := ((q.asPool start hb small).mesh w).ds
    D (q.date i) = ((q.slabs w).drop i).take (k-i) ++ D (q.date k) ∧
    elapsed (((q.slabs w).drop i).take (k-i)) = q.date i - q.date k := by
  dsimp only
  have split := (List.take_append_drop (k-i) ((q.slabs w).drop i)).symm
  rw [List.drop_drop, Nat.add_sub_of_le hik] at split
  have dur (n : ℕ) (hn : n ≤ q.grid.size) :
      elapsed ((q.slabs w).drop n) = q.date n := by
    rw [← q.asPool_ds_date start hb small w hn]
    exact (q.asPool start hb small).elapsed_cut w (Nat.sub_le _ _)
  have eq := dur i (hik.trans hk)
  rw [split, PeriodicLift.elapsed_append, dur k hk] at eq
  rw [PoolMesh.mesh_ds, PoolMesh.mesh_ds, q.asPool_ds_date start hb small w (hik.trans hk),
    q.asPool_ds_date start hb small w hk]
  exact ⟨split,eq_sub_of_add_eq eq⟩

/-- In forward grid order the nodes after cut a through cut c are exactly
the right endpoints of cells with index in [a,c). -/
theorem pool_nodes_between {a c : ℕ} :
    t ∈ ((q.asPool start hb small).mesh w).node ∧
      t ∈ Ioc (q.grid.cut a) (q.grid.cut c) ↔
    ∃ r : Fin q.grid.size, a ≤ r.val ∧ r.val < c ∧ q.grid.cut (r.val+1) = t := by
  change (t ∈ Set.range (fun r : Fin q.grid.size => q.grid.cut (r.val+1)) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨r,rfl⟩,hl,hu⟩
    refine ⟨r,le_of_not_gt fun h => hl.not_ge (q.grid.mono h),?_,rfl⟩
    refine lt_of_not_ge fun le => ?_
    exact ((q.cell ⟨c,le.trans_lt r.isLt⟩).time.trans_le
      (q.grid.mono (Nat.succ_le_succ le))).not_ge hu
  rintro ⟨r,ha,hr,rfl⟩
  exact ⟨⟨r,rfl⟩,(q.grid.mono ha).trans_lt (q.cell r).time,q.grid.mono hr⟩

/-- At a knot the truncation consists of k-i complete slabs, including
the last slab's exit with its flag. -/
theorem pool_back_between {i k : ℕ} (hik : i ≤ k) (hk : k ≤ q.grid.size) (x : Cut) :
    ((q.asPool start hb small).mesh w).back (q.date i) (q.date k) x =
      PeriodicLift.split (((q.slabs w).drop i).take (k-i)) (q.date i - q.date k) x := by
  obtain ⟨split,dur⟩ := q.pool_suffix start hb small w hik hk
  rw [Compete.Mesh.back, split, ← dur, PeriodicLift.split, PeriodicLift.split,
    PeriodicLift.walk_break]
  have h := PeriodicLift.walk_break (((q.slabs w).drop i).take (k-i)) []
    (⟨Int.fract x.x, x.right⟩ : Cut)
  rw [List.append_nil] at h
  rw [h]

/-- A unit terminal cut can cross the seam once to the left. On that
neighbouring copy the window shift also identifies the side flag. -/
private theorem move_eq_back (r : Fin q.grid.size) {x : Cut} (hx : x.x ∈ Ico (-1 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc 0 (q.lifts r w).slab.T) :
    (q.chart w r).move s x = (q.lifts r w).slab.back x s := by
  by_cases pos : 0 ≤ x.x
  · exact (q.chart w r).move_unit s ⟨pos,hx.2⟩
  have unit : x.next.x ∈ Ico (0:ℝ) 1 := by
    change x.x + 1 ∈ Ico (0:ℝ) 1
    exact ⟨by linarith only [hx.1],by linarith only [pos]⟩
  have le : s ≤ 1 := by
    refine hs.2.trans ?_
    rw [(q.lifts r w).length]
    exact (sub_le_self _ (q.cell r).start).trans (q.cell r).finish
  have speed := mul_le_mul_of_nonneg_left le (zero_le_one.trans m.one)
  have eq := (q.lifts r w).window.shift (p := x) hs
    (by linarith only [speed,unit.1]) (by linarith only [speed,unit.2])
  have step (y : Cut) : AssignedStrips.shift y 1 = y.next := by simp [AssignedStrips.shift, Backward.Cut.next]
  have h := (q.chart w r).move_shift s x 1
  rw [step, (q.chart w r).move_unit s unit, q.chart_slab, eq, ← step] at h
  have h' := congrArg (fun y => AssignedStrips.shift y (-1)) h
  simpa only [AssignedStrips.shift_add, add_neg_cancel, AssignedStrips.shift_zero] using h'.symm

/-- For a unit tip the mesh uses a single lifted walk. At the upper cut
of the cell its landing lies in the two copies covered by move_eq_back. -/
private theorem pool_back_step_unit (r : Fin q.grid.size) {i : ℕ} (hi : i ≤ r.rev.val)
    (ht : t ∈ Ico (q.grid.cut r) (q.grid.cut (r.val+1))) {x : Cut}
    (hx : x.x ∈ Ico (0:ℝ) 1) :
    let M := (q.asPool start hb small).mesh w
    M.back (q.date i) t x = (q.chart w r).move (q.grid.cut (r.val+1) - t)
      (M.back (q.date i) (q.date r.rev.val) x) := by
  let M := (q.asPool start hb small).mesh w
  let pre := ((q.slabs w).drop i).take (r.rev.val-i)
  have hs : q.grid.cut (r.val+1) - t ∈ Ioc 0 (q.lifts r w).slab.T := by
    rw [(q.lifts r w).length]
    exact ⟨sub_pos.mpr ht.2,sub_le_sub_left ht.1 _⟩
  obtain ⟨split,dur⟩ := q.pool_suffix start hb small w hi r.rev.isLt.le
  have top : M.back (q.date i) (q.date r.rev.val) x = Backward.land pre x := by
    rw [Compete.Mesh.back, PeriodicLift.split_unit _ _ hx, split, ← dur,
      PeriodicLift.walk_break]
  have bound := Compete.Mesh.bounds (q.pool_date_mem start hb small w (hi.trans_lt r.rev.isLt))
    (p := x) hx (q.date r.rev.val)
  rw [top] at bound
  have near : (Backward.land pre x).x ∈ Ico (-1:ℝ) 1 :=
    ⟨by linarith only [hx.1,bound.1],bound.2.1.trans_lt hx.2⟩
  have step : M.ds (q.date r.rev.val) =
      (q.lifts r w).slab :: M.ds (q.grid.cut r) := by
    rw [q.date_rev]
    exact (q.asPool start hb small).ds_step w r
  have time : q.date i - t = elapsed pre + (q.grid.cut (r.val+1) - t) := by
    rw [q.date_rev] at dur
    rw [show elapsed pre = _ from dur]
    ring
  change M.back _ _ _ = (q.chart w r).move _ (M.back _ _ _)
  rw [top, q.move_eq_back w r near (Ioc_subset_Icc_self hs), Compete.Mesh.back,
    PeriodicLift.split_unit _ _ hx, split, step, time, PeriodicLift.walk_slab _ _ _ hs]

/-- The cell is open at its top. A complete step includes the exit at
its bottom. Both statements commute with arbitrary integer translations. -/
theorem pool_back_step (r : Fin q.grid.size) {i : ℕ} (hi : i ≤ r.rev.val)
    (ht : t ∈ Ico (q.grid.cut r) (q.grid.cut (r.val+1))) (x : Cut) :
    ((q.asPool start hb small).mesh w).back (q.date i) t x =
      (q.chart w r).move (q.grid.cut (r.val+1) - t)
        (((q.asPool start hb small).mesh w).back (q.date i) (q.date r.rev.val) x) := by
  let y : Cut := ⟨Int.fract x.x,x.right⟩
  have unit : y.x ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have eq : x = AssignedStrips.shift y ⌊x.x⌋ := by
    simp [y, AssignedStrips.shift, Int.fract_add_floor]
  have h := q.pool_back_step_unit start hb small w r hi ht unit
  dsimp only [Compete.Mesh.back] at h ⊢
  rw [eq, PeriodicLift.split_shift, PeriodicLift.split_shift, AssignedStrips.Chart.move_shift, h]

/-- At knots use full advances only. This also gives the incoming flag
at the initial cut, which is not a positive mesh node. -/
theorem pool_back_date {i k : ℕ} (hik : i ≤ k) (hk : k ≤ q.grid.size) (x : Cut) :
    ((q.asPool start hb small).mesh w).back (q.date i) (q.date k) x =
      carry (q.charts w) i x k := by
  induction k, hik using Nat.le_induction with
  | base =>
    rw [AssignedStrips.carry_start, Compete.Mesh.back, sub_self, PeriodicLift.split_terminal]
  | succ k le ih =>
    let r := (⟨k,hk⟩ : Fin q.grid.size).rev
    have idx : r.rev.val = k := by simp [r]
    have bottom := q.date_rev_succ r
    rw [idx] at bottom
    have step := q.pool_back_step start hb small w r (i := i) (by rw [idx]; exact le)
      (left_mem_Ico.mpr (q.cell r).time) x
    rw [idx, ih (Nat.le_of_succ_le hk)] at step
    have mem : k < (q.charts w).length := by rw [length_charts]; exact hk
    rw [bottom, step, AssignedStrips.carry_step le, AssignedStrips.advance,
      List.getElem?_eq_getElem mem, q.getElem_charts w hk]
    change _ = (q.chart w r).move (q.chart w r).slab.T _
    rw [chart_slab, (q.lifts r w).length]

/-- At an interior time the entire cut, including the boundary flag,
is carried down to the cell and then moved within that chart. -/
theorem pool_back_cell (r : Fin q.grid.size) {i : ℕ} (ht : t ∈ q.grid.cell r)
    (above : t ≤ q.date i) (x : Cut) :
    ((q.asPool start hb small).mesh w).back (q.date i) t x =
      (q.chart w r).move (q.grid.cut (r.val+1) - t)
        (carry (q.charts w) i x r.rev.val) := by
  have hi : i ≤ r.rev.val := by
    have lt : r.val < q.grid.size - i :=
      lt_of_not_ge fun h => ht.1.not_ge (above.trans (q.grid.mono h))
    rw [Fin.val_rev]
    omega
  rw [← q.pool_back_date start hb small w hi r.rev.isLt.le x]
  exact q.pool_back_step start hb small w r hi ⟨ht.1.le,ht.2⟩ x

/-- An actual ticket or the horizon can be used directly as the tip time. -/
theorem pool_back_node_cell {v : ℝ} (hv : v ∈ ((q.asPool start hb small).mesh w).node)
    (r : Fin q.grid.size) (ht : t ∈ q.grid.cell r) (above : t ≤ v) (x : Cut) :
    ((q.asPool start hb small).mesh w).back v t x =
      (q.chart w r).move (q.grid.cut (r.val+1) - t)
        (carry (q.charts w) (q.level v) x r.rev.val) := by
  have eq := (q.pool_ds_node start hb small w hv).2.1
  have h := q.pool_back_cell start hb small w r ht (above.trans_eq eq.symm) x
  rw [eq] at h
  exact h

/-- Forward indices a ≤ c select the c-a whole slabs between the cuts. -/
theorem pool_cut_suffix {a c : ℕ} (hac : a ≤ c) (hc : c ≤ q.grid.size) :
    let D := ((q.asPool start hb small).mesh w).ds
    let pre := ((q.slabs w).drop (q.grid.size-c)).take (c-a)
    D (q.grid.cut c) = pre ++ D (q.grid.cut a) ∧
    elapsed pre = q.grid.cut c - q.grid.cut a := by
  have eq := q.pool_suffix start hb small w (Nat.sub_le_sub_left hac q.grid.size)
    (Nat.sub_le q.grid.size a)
  rw [date, date, Nat.sub_sub_self hc, Nat.sub_sub_self (hac.trans hc),
    show q.grid.size - a - (q.grid.size - c) = c - a by omega] at eq
  exact eq

theorem pool_back_cut {a c : ℕ} (hac : a ≤ c) (hc : c ≤ q.grid.size) (x : Cut) :
    ((q.asPool start hb small).mesh w).back (q.grid.cut c) (q.grid.cut a) x =
      carry (q.charts w) (q.grid.size-c) x (q.grid.size-a) := by
  have eq := q.pool_back_date start hb small w (Nat.sub_le_sub_left hac q.grid.size)
    (Nat.sub_le q.grid.size a) x
  rw [date, date, Nat.sub_sub_self hc, Nat.sub_sub_self (hac.trans hc)] at eq
  exact eq

/-- At two arbitrary nodes use their actual backward levels. Simultaneous
tickets use the same level, so there is no advance between them. -/
theorem pool_back_nodes {v : ℝ} (hv : v ∈ ((q.asPool start hb small).mesh w).node)
    (ht : t ∈ ((q.asPool start hb small).mesh w).node) (order : t ≤ v) (x : Cut) :
    ((q.asPool start hb small).mesh w).back v t x =
      carry (q.charts w) (q.level v) x (q.level t) := by
  obtain ⟨_,ev,_⟩ := q.pool_ds_node start hb small w hv
  obtain ⟨lt,et,_⟩ := q.pool_ds_node start hb small w ht
  have h : q.level v ≤ q.level t :=
    Nat.sub_le_sub_left ((q.asPool start hb small).index_mono order) _
  have eq := q.pool_back_date start hb small w h lt.le x
  rw [ev,et] at eq
  exact eq

/-- Actual prefix times supply both ends of a passage, even for one hit. -/
theorem pool_passage_good (s y : ℝ) (i k : z.PrefixIndex s b) (order : i ≤ k) :
    (⟨y,z.drawing.time (i.val+1),z.drawing.time (k.val+1)⟩ : Compete.End).Good
      ((q.asPool start hb small).mesh w) 0 :=
  (q.asPool start hb small).good w (q.pool_prefix_mem start hb small w s i.isLt)
    (q.pool_prefix_mem start hb small w s k.isLt)
    (z.tracks.layout.time_le (Nat.succ_le_succ order) (z.toIndex k).isLt)

/-- Undo the orientation to give a physical point end for a strip. -/
def poolPoint (P : AssignedStrips.Point) : Compete.End :=
  Compete.End.point (Cell.site w P.x) (q.date P.level)

@[simp] theorem poolPoint_center (P : AssignedStrips.Point) :
    (q.poolPoint w P).center w = P.x := by
  change Cell.site w (Cell.site w P.x) = P.x
  rw [Cell.site_site, Int.fract_eq_self.mpr P.unit]

include hb in
theorem poolPoint_edit (s : ℝ) (i : z.PrefixIndex s b) :
    q.poolPoint w (q.point w (z.edit i)) =
      Compete.End.point (z.edit i).site (z.edit i).time := by
  rw [poolPoint, q.date_edit s hb w i]
  change Compete.End.point (Cell.site w (Cell.site w (z.edit i).site)) _ = _
  rw [Cell.site_site, Int.fract_eq_self.mpr (show (z.edit i).site ∈ Ico (0:ℝ) 1 from
    (z.edit i).before.site_mem _ _)]

theorem pool_terminal_good {P : AssignedStrips.Point}
    (hP : P ∈ AssignedStrips.terminals (q.charts w)) :
    (q.poolPoint w P).Good ((q.asPool start hb small).mesh w) 0 := by
  obtain ⟨f,rfl⟩ := (AssignedStrips.mem_terminals.mp hP).1
  have node := q.pool_date_mem start hb small w (q.segment_level w f)
  exact (q.asPool start hb small).good w node node le_rfl

/-- The point end uses the low and high tips at the same site, in both
orientations. Its physical translates are tested on the covering line. -/
theorem poolPoint_mem (P : AssignedStrips.Point) (ht : t ≤ q.date P.level) (y : ℝ) :
    (q.poolPoint w P).Mem ((q.asPool start hb small).mesh w) w t y ↔
    ∃ k : ℤ, Backward.Inside
      (((q.asPool start hb small).mesh w).back (q.date P.level) t (AssignedStrips.lo P.x))
      (((q.asPool start hb small).mesh w).back (q.date P.level) t (AssignedStrips.hi P.x))
      (InitialBoundary.orient w (y+k)) := by
  have ha : (q.poolPoint w P).a = q.date P.level := rfl
  have he : (q.poolPoint w P).b = q.date P.level := rfl
  rw [Compete.End.mem_iff]
  simp only [Compete.End.left, Compete.End.right, Compete.End.leftTip, Compete.End.rightTip,
    ha, he, poolPoint_center, ite_eq_left ht, ne_eq, not_true_eq_false, eq_self,
    AssignedStrips.lo, AssignedStrips.hi]

theorem poolPoint_mem_cell (P : AssignedStrips.Point) (r : Fin q.grid.size)
    (ht : t ∈ q.grid.cell r) (above : t ≤ q.date P.level) (y : ℝ) :
    (q.poolPoint w P).Mem ((q.asPool start hb small).mesh w) w t y ↔
      ∃ k : ℤ, AssignedStrips.Slice (q.charts w) (P,0) r.rev.val (q.chart w r)
        (q.grid.cut (r.val+1) - t) (InitialBoundary.orient w (y+k)) := by
  rw [q.poolPoint_mem start hb small w P above y]
  simp only [AssignedStrips.Slice, AssignedStrips.Lift.left, AssignedStrips.Lift.right,
    AssignedStrips.Lift.pos_zero, q.pool_back_cell start hb small w r ht above]

theorem poolPoint_mem_date (P : AssignedStrips.Point) {l : ℕ}
    (hl : P.level ≤ l) (bound : l ≤ q.grid.size) (y : ℝ) :
    (q.poolPoint w P).Mem ((q.asPool start hb small).mesh w) w (q.date l) y ↔
      ∃ k : ℤ, Backward.Inside (AssignedStrips.Lift.left (q.charts w) (P,0) l)
        (AssignedStrips.Lift.right (q.charts w) (P,0) l) (InitialBoundary.orient w (y+k)) := by
  have above := q.date_strictAntiOn.antitoneOn (hl.trans bound) bound hl
  rw [q.poolPoint_mem start hb small w P above y]
  simp only [AssignedStrips.Lift.left, AssignedStrips.Lift.right, AssignedStrips.Lift.pos_zero,
    q.pool_back_date start hb small w hl bound]

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
