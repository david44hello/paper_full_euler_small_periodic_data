-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabCell
public import PeriodicEuler.PeriodicLift

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Backward AssignedStrips
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b : ℝ} (q : Division z a b) (w : Bool)

/-- Visit the cells from the terminal time b back to a. -/
def slabs : List Backward.Slab :=
  List.ofFn fun i : Fin q.grid.size => (q.lifts i.rev w).slab

@[simp] theorem length_slabs : (q.slabs w).length = q.grid.size :=
  List.length_ofFn

theorem getElem_slabs {n : ℕ} (hn : n < q.grid.size) :
    (q.slabs w)[n]'(by simpa using hn) = (q.lifts (Fin.mk n hn).rev w).slab := by
  simp only [slabs, List.getElem_ofFn]

theorem getElem_slabs_rev (i : Fin q.grid.size) :
    (q.slabs w)[i.rev.val]'(by simpa using i.rev.isLt) = (q.lifts i w).slab := by
  rw [q.getElem_slabs w i.rev.isLt]
  exact congrArg (fun k => (q.lifts k w).slab) (Fin.rev_rev i)

/-- The duration of a prefix is the difference of its outer cuts.
For a prefix longer than the run, subtraction in ℕ stops at cut zero. -/
theorem elapsed_take (n : ℕ) :
    elapsed ((q.slabs w).take n) = b - q.grid.cut (q.grid.size - n) := by
  induction n with
  | zero => simp [elapsed, q.grid.last]
  | succ n ih =>
    by_cases hn : n < q.grid.size
    · have h : n < (q.slabs w).length := by simpa using hn
      rw [List.take_succ_eq_append_getElem h, PeriodicLift.elapsed_append, ih,
        q.getElem_slabs w hn, elapsed, elapsed, add_zero, (q.lifts _ w).length]
      simp only [Fin.val_rev]
      rw [show q.grid.size - (n + 1) + 1 = q.grid.size - n by omega]
      ring
    · have h : (q.slabs w).length ≤ n := by rw [length_slabs]; omega
      rw [List.take_of_length_le h, Nat.sub_eq_zero_of_le (le_of_not_gt hn)] at ih
      rw [List.take_of_length_le (h.trans (Nat.le_succ _)), Nat.sub_eq_zero_of_le (by omega)]
      exact ih

/-- Backward time at the right endpoint of forward cell i. -/
theorem elapsed_take_rev (i : Fin q.grid.size) :
    elapsed ((q.slabs w).take i.rev.val) = b - q.grid.cut (i.val + 1) := by
  rw [elapsed_take, Fin.val_rev, Nat.sub_sub_self i.isLt]

theorem elapsed_slabs : elapsed (q.slabs w) = b - a := by
  have h := q.elapsed_take w q.grid.size
  rw [List.take_of_length_le (q.length_slabs w).le, Nat.sub_self, q.grid.first] at h
  exact h

private theorem margins (m : GasSolver G base) {t : ℝ} (ht : t ≤ 1) :
    -m.J - 1 ≤ 1 - m.J * t ∧ 1 + m.J * t ≤ m.J + 2 := by
  have h := mul_le_mul_of_nonneg_left ht (zero_le_one.trans m.one)
  constructor <;> linarith only [h]

/-- The first and last cells bound the whole time span. An empty grid
has coincident endpoints. -/
private theorem span_le_one (q : Division z a b) : b - a ≤ 1 := by
  rcases Nat.eq_zero_or_pos q.grid.size with h | h
  · have last := q.grid.last
    rw [h, q.grid.first] at last
    simp [last]
  have start : 0 ≤ q.grid.cut 0 := (q.cell ⟨0, h⟩).start
  have finish : q.grid.cut (q.grid.size - 1 + 1) ≤ 1 :=
    (q.cell ⟨q.grid.size - 1, by omega⟩).finish
  rw [Nat.sub_add_cancel h, q.grid.last] at finish
  rw [q.grid.first] at start
  exact (sub_le_self b start).trans finish

theorem lifted : Lifted (q.slabs w) (lo 0) (-m.J - 1) (m.J + 2) m.J := by
  have bounds := margins m q.span_le_one
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact (q.lifts i.rev w).window
  · simpa only [elapsed_slabs, Backward.Cut.next, lo, zero_add] using bounds.1
  · simpa only [elapsed_slabs, Backward.Cut.next, lo, zero_add] using bounds.2

theorem cell_margins (i : Fin q.grid.size) :
    -m.J - 1 ≤ 1 - m.J * (q.lifts i w).slab.T ∧
    1 + m.J * (q.lifts i w).slab.T ≤ m.J + 2 := by
  apply margins
  rw [(q.lifts i w).length]
  exact (sub_le_self _ (q.cell i).start).trans (q.cell i).finish

/-- The chart of a cell indexed in forward time. -/
def chart (i : Fin q.grid.size) : Chart :=
  Chart.ofWindow (q.lifts i w).window (q.cell_margins w i).1 (q.cell_margins w i).2

@[simp] theorem chart_slab (i : Fin q.grid.size) :
    (q.chart w i).slab = (q.lifts i w).slab := rfl

/-- Charts in the same backward order as the slabs. -/
def charts : AssignedStrips.Run :=
  List.ofFn fun i : Fin q.grid.size => q.chart w i.rev

@[simp] theorem length_charts : (q.charts w).length = q.grid.size :=
  List.length_ofFn

theorem getElem_charts {n : ℕ} (hn : n < q.grid.size) :
    (q.charts w)[n]'(by simpa using hn) = q.chart w (Fin.mk n hn).rev := by
  simp only [charts, List.getElem_ofFn]

theorem getElem_charts_rev (i : Fin q.grid.size) :
    (q.charts w)[i.rev.val]'(by simpa using i.rev.isLt) = q.chart w i := by
  rw [q.getElem_charts w i.rev.isLt]
  exact congrArg (q.chart w) (Fin.rev_rev i)

@[simp] theorem map_slab_charts : (q.charts w).map Chart.slab = q.slabs w := by
  rw [charts, List.map_ofFn]
  rfl

theorem padded : Padded (q.charts w) := by
  refine ⟨-m.J - 1, m.J + 2, m.J, ?_⟩
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact ⟨(q.lifts i.rev w).window, q.cell_margins w i.rev⟩

theorem adjacent (joins : ∀ i j : Fin q.grid.size, i.val = j.val + 1 →
    (q.lifts i w).slab.Joins (q.lifts j w).slab) : Adjacent (q.charts w) := by
  intro i k hik
  have hi : i.val < q.grid.size := by simpa only [length_charts] using i.isLt
  have hk : k.val < q.grid.size := by simpa only [length_charts] using k.isLt
  rw [Fin.getElem_fin, Fin.getElem_fin, q.getElem_charts w hk, q.getElem_charts w hi,
    chart_slab, chart_slab]
  apply joins
  simp only [Fin.val_rev]
  omega

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
