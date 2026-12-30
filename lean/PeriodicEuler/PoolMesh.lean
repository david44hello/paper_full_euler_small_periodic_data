-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotReading
public import PeriodicEuler.Compete

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open Width
open Backward (Lifted elapsed)
open AssignedStrips (lo)
open Compete (Forward)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {H a b : ℝ} {extra : Finset ℝ}

/-- One refinement in local time for the two orientations of a finite pool.
An interior cut may be an ordinary terminal inserted inside a free flight. -/
structure PoolMesh (z : d.End) (H : ℝ) (extra : Finset ℝ) where
  pos : 0 < H
  bound : H ≤ 1
  short : m.J * H < 1 / 2
  grid : Grid 0 H
  clear : ∀ i < grid.size, ∀ v ∈ grid.cell i, v ∉ z.ticketTimes ∪ extra
  interior : ∀ i < grid.size, i ≠ 0 → grid.cut i ∈ z.ticketTimes ∪ extra
  cell : ∀ i : Fin grid.size, Cell z (grid.cut i) (grid.cut (i.val+1))
  lifts : ∀ i w, (cell i).Lift w
  forward : ∀ i w, Forward (lifts i w).slab

/-- Choose the physical cells once, including both tilings of each cell.
Only the speed signs of the individual tilings are supplied separately. -/
theorem poolMesh (z : d.End) (extra : Finset ℝ)
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (pos : 0 < H) (bound : H ≤ 1) (short : m.J * H < 1 / 2)
    (forward : ∀ (l r : ℝ) (c : Cell z l r) (w : Bool) (Q : c.Lift w), Forward Q.slab) :
    Nonempty (z.PoolMesh H extra) := by
  obtain ⟨grid,strict,clear,interior⟩ :=
    Grid.refine pos (z.ticketTimes ∪ extra).finite_toSet
  let cells (i : Fin grid.size) :=
    Cell.of_clear z (grid.first.ge.trans (grid.mono (Nat.zero_le i.val)))
      (strict _ i.isLt) (((grid.mono i.isLt).trans grid.last.le).trans bound)
      (fun v hv mem => clear _ i.isLt v hv (Finset.mem_union_left _ mem))
  let lifts (i : Fin grid.size) (w : Bool) := ((cells i).tiled start w).some
  exact ⟨⟨pos,bound,short,grid,clear,interior,cells,lifts,
    fun i w => forward _ _ (cells i) w (lifts i w)⟩⟩

namespace PoolMesh
variable (q : PoolMesh z H extra)

/-- The positive cuts, indexed by the cell ending at each cut. -/
def nodes : Set ℝ := Set.range fun i : Fin q.grid.size => q.grid.cut (i.val+1)

theorem finite_nodes : q.nodes.Finite := Set.finite_range _

theorem mem_nodes :
    b ∈ q.nodes ↔ b ∈ Ioc 0 H ∧ (b = H ∨ b ∈ z.ticketTimes ∪ extra) := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    refine ⟨⟨(q.cell i).start.trans_lt (q.cell i).time,
      (q.grid.mono hi).trans q.grid.last.le⟩,?_⟩
    rcases Nat.eq_or_lt_of_le hi with last | lt
    · exact .inl ((congrArg q.grid.cut last).trans q.grid.last)
    exact .inr (q.interior _ lt (Nat.succ_ne_zero _))
  rintro ⟨hb,mem⟩
  suffices find : ∀ n ≤ q.grid.size, b ≤ q.grid.cut n → b ∈ q.nodes from
    find _ le_rfl (hb.2.trans q.grid.last.ge)
  intro n hn le
  induction n with
  | zero => exact (hb.1.not_ge (le.trans q.grid.first.le)).elim
  | succ n ih =>
    rcases lt_or_ge (q.grid.cut n) b with left | left
    · refine ⟨⟨n,hn⟩,(le.eq_or_lt.resolve_right fun lt => ?_).symm⟩
      exact q.clear n hn b ⟨left,lt⟩
        (mem.resolve_left (lt.trans_le ((q.grid.mono hn).trans q.grid.last.le)).ne)
    exact ih (Nat.le_of_succ_le hn) left

theorem horizon_mem : H ∈ q.nodes :=
  q.mem_nodes.mpr ⟨⟨q.pos,le_rfl⟩,.inl rfl⟩

theorem ticket_mem (hb : b ∈ Ioc 0 H) (ht : b ∈ z.ticketTimes) : b ∈ q.nodes :=
  q.mem_nodes.mpr ⟨hb,.inr (Finset.mem_union_left _ ht)⟩

theorem extra_mem (hb : b ∈ Ioc 0 H) (he : b ∈ extra) : b ∈ q.nodes :=
  q.mem_nodes.mpr ⟨hb,.inr (Finset.mem_union_right _ he)⟩

/-- At a node this is the number of cells from launch through that node. -/
def index (b : ℝ) : ℕ :=
  ((Finset.range q.grid.size).filter fun i => q.grid.cut i < b).card

theorem index_mono : Monotone q.index := by
  intro a b hab
  apply Finset.card_le_card
  intro i hi
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨mem,lt.trans_le hab⟩

theorem index_le (b : ℝ) : q.index b ≤ q.grid.size :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

theorem index_cut {n : ℕ} (hn : n ≤ q.grid.size) : q.index (q.grid.cut n) = n := by
  have eq : ((Finset.range q.grid.size).filter fun i => q.grid.cut i < q.grid.cut n) =
      Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · exact fun h => lt_of_not_ge fun le => h.2.not_ge (q.grid.mono le)
    intro hi
    exact ⟨hi.trans_le hn,(q.cell ⟨i,hi.trans_le hn⟩).time.trans_le (q.grid.mono hi)⟩
  rw [index,eq,Finset.card_range]

theorem cut_index (hb : b ∈ q.nodes) : q.grid.cut (q.index b) = b := by
  obtain ⟨i,rfl⟩ := hb
  rw [q.index_cut i.isLt]

/-- Reverse chronological order from the common horizon. -/
def slabs (w : Bool) : List Backward.Slab :=
  List.ofFn fun i : Fin q.grid.size => (q.lifts i.rev w).slab

@[simp] theorem length_slabs (w : Bool) : (q.slabs w).length = q.grid.size :=
  List.length_ofFn

/-- Drop the later cells from the one tiled list. -/
def ds (w : Bool) (b : ℝ) := (q.slabs w).drop (q.grid.size - q.index b)

variable (w : Bool)

theorem ds_cut {n : ℕ} (hn : n ≤ q.grid.size) :
    q.ds w (q.grid.cut n) = (q.slabs w).drop (q.grid.size - n) := by
  rw [ds,q.index_cut hn]

@[simp] theorem ds_zero : q.ds w 0 = [] := by
  rw [← q.grid.first,q.ds_cut w (Nat.zero_le _),Nat.sub_zero]
  exact List.drop_of_length_le (q.length_slabs w).le

@[simp] theorem ds_horizon : q.ds w H = q.slabs w := by
  simpa only [q.grid.last,Nat.sub_self,List.drop_zero] using q.ds_cut w (le_refl q.grid.size)

theorem ds_drop_horizon (b : ℝ) :
    q.ds w b = (q.ds w H).drop (q.grid.size - q.index b) := by
  rw [q.ds_horizon w]
  rfl

@[simp] theorem length_ds (b : ℝ) : (q.ds w b).length = q.index b := by
  rw [ds,List.length_drop,length_slabs,Nat.sub_sub_self (q.index_le b)]

/-- The very same lift is prepended when the terminal advances by one cell. -/
theorem ds_step (i : Fin q.grid.size) :
    q.ds w (q.grid.cut (i.val+1)) = (q.lifts i w).slab :: q.ds w (q.grid.cut i) := by
  rw [q.ds_cut w i.isLt,q.ds_cut w i.isLt.le,← Fin.val_rev i,
    List.drop_eq_getElem_cons (show i.rev.val < (q.slabs w).length by
      rw [length_slabs]; exact i.rev.isLt)]
  congr 1
  · simp only [slabs,List.getElem_ofFn]
    exact congrArg (fun k => (q.lifts k w).slab) (Fin.rev_rev i)
  rw [Fin.val_rev,show q.grid.size - (i.val + 1) + 1 = q.grid.size - i.val by omega]

theorem elapsed_cut {n : ℕ} (hn : n ≤ q.grid.size) :
    elapsed (q.ds w (q.grid.cut n)) = q.grid.cut n := by
  induction n with
  | zero => rw [q.grid.first,ds_zero,elapsed]
  | succ n ih =>
    rw [q.ds_step w ⟨n,hn⟩,elapsed,(q.lifts _ w).length,ih (Nat.le_of_succ_le hn),
      sub_add_cancel]

theorem elapsed_ds (hb : b ∈ q.nodes) : elapsed (q.ds w b) = b := by
  obtain ⟨i,rfl⟩ := hb
  exact q.elapsed_cut w i.isLt

/-- The number of removed cells depends only on the two times. -/
theorem drop_ds (hab : a ≤ b) :
    (q.ds w b).drop (q.index b - q.index a) = q.ds w a := by
  have h := q.index_mono hab
  have k := q.index_le b
  rw [ds,ds,List.drop_drop,show q.grid.size - q.index b + (q.index b - q.index a) =
    q.grid.size - q.index a by omega]

theorem suffix (ha : a ∈ q.nodes) (hb : b ∈ q.nodes) (hab : a ≤ b) :
    q.ds w b = (q.ds w b).take (q.index b - q.index a) ++ q.ds w a ∧
    elapsed ((q.ds w b).take (q.index b - q.index a)) = b - a := by
  have split := (List.take_append_drop (q.index b - q.index a) (q.ds w b)).symm
  rw [q.drop_ds w hab] at split
  have dur := q.elapsed_ds w hb
  rw [split,PeriodicLift.elapsed_append,q.elapsed_ds w ha] at dur
  exact ⟨split,eq_sub_of_add_eq dur⟩

/-- Precisely the lifts through the terminal cut occur in its backward list. -/
theorem mem_ds {s : Backward.Slab} (b : ℝ) :
    s ∈ q.ds w b ↔ ∃ i : Fin q.grid.size, i.val < q.index b ∧ (q.lifts i w).slab = s := by
  suffices aux : ∀ n ≤ q.grid.size, s ∈ q.ds w (q.grid.cut n) ↔
      ∃ i : Fin q.grid.size, i.val < n ∧ (q.lifts i w).slab = s by
    have h := aux _ (q.index_le b)
    rw [q.ds_cut w (q.index_le b)] at h
    exact h
  intro n hn
  induction n with
  | zero => simp [q.grid.first]
  | succ n ih =>
    rw [q.ds_step w ⟨n,hn⟩,List.mem_cons,ih (Nat.le_of_succ_le hn)]
    constructor
    · rintro (eq | ⟨i,hi,eq⟩)
      · exact ⟨⟨n,hn⟩,Nat.lt_succ_self _,eq.symm⟩
      exact ⟨i,Nat.lt_succ_of_lt hi,eq⟩
    rintro ⟨i,hi,eq⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with last | lt
    · have e : i = ⟨n,hn⟩ := Fin.ext last
      exact .inl (e ▸ eq.symm)
    exact .inr ⟨i,lt,eq⟩

theorem lifted (hb : b ∈ q.nodes) :
    Lifted (q.ds w b) (lo 0) (-m.J - 1) (m.J + 2) m.J := by
  have le := ((q.mem_nodes.mp hb).1.2).trans q.bound
  have h := mul_le_mul_of_nonneg_left le (zero_le_one.trans m.one)
  refine ⟨?_,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := (q.mem_ds w b).mp hs
    exact (q.lifts i w).window
  · rw [q.elapsed_ds w hb]
    change -m.J - 1 ≤ 0 + 1 - m.J * b
    linarith only [h]
  rw [q.elapsed_ds w hb]
  change 0 + 1 + m.J * b ≤ m.J + 2
  linarith only [h]

/-- Use this pair of meshes in a scene with time origin zero. -/
def mesh : Compete.Mesh where
  node := q.nodes
  ds := q.ds w
  L := -m.J - 1
  U := m.J + 2
  M := m.J
  nonneg := zero_le_one.trans m.one
  lift := fun _ hb => q.lifted w hb
  forward := by
    intro b _ s hs
    obtain ⟨i,_,rfl⟩ := (q.mem_ds w b).mp hs
    exact q.forward i w
  short := by
    intro b hb
    rw [q.elapsed_ds w hb]
    exact (mul_le_mul_of_nonneg_left (q.mem_nodes.mp hb).1.2
      (zero_le_one.trans m.one)).trans_lt q.short
  suffix := by
    intro a ha b hb lt
    exact ⟨_,q.suffix w ha hb lt.le⟩

@[simp] theorem mesh_node : (q.mesh w).node = q.nodes := rfl

@[simp] theorem mesh_ds (b : ℝ) : (q.mesh w).ds b = q.ds w b := rfl

theorem good {E : Compete.End} (ha : E.a ∈ q.nodes) (hb : E.b ∈ q.nodes)
    (order : E.a ≤ E.b) : E.Good (q.mesh w) 0 :=
  ⟨(q.mem_nodes.mp ha).1.1.le,order,ha,hb,by rw [mesh_ds,q.elapsed_ds w hb,sub_zero]⟩

end PoolMesh
end Cycle.Driver.End
end PeriodicEuler
end
end
