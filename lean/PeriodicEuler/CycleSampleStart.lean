-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleEventProfile
public import PeriodicEuler.CycleSpecial

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle
open LaunchSpeeds (Initial Front scene)

set_option autoImplicit false

variable {x : Speed} {f : Data} {a b : State} {l r : List ℕ} {y : ℝ}

/-- Scan a whole prefix, including all ties at the observation point. -/
private theorem Chain.read_prefix (path : Chain f a l b) (r : List ℕ)
    (seen : ∀ i ∈ l, x i ≤ y) :
    readThrough x f y (l ++ r) a = readThrough x f y r b := by
  induction path with
  | nil => rfl
  | @cons i s _ _ ih =>
    rw [List.cons_append, readThrough, ite_eq_left (seen i List.mem_cons_self)]
    exact ih fun j hj => seen j (List.mem_cons_of_mem _ hj)

/-- The observation separates two blocks in a lifted period. If the first
block is empty the scan starts one turn later and reads the closed word. -/
private theorem Chain.profile_split (path : Chain f a (l ++ r) a) (pre : Chain f a l b)
    (seen : ∀ i ∈ l, x i ∈ Ioc (y-1) y) (later : ∀ i ∈ r, x i ∈ Ioo y (y+1)) :
    chainProfile x (l ++ r) f a y = b := by
  cases l with
  | nil =>
    cases pre
    cases r with
    | nil => rfl
    | cons i s =>
      obtain ⟨lo, hi⟩ := later i List.mem_cons_self
      have floor : ⌊y - x i⌋ = -1 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor <;> linarith only [lo, hi]
      rw [List.nil_append, chainProfile, floor, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      simpa only [List.nil_append, List.append_nil, readThrough] using
        path.read_prefix [] (x := x) (y := y+1) (fun j hj => (later j hj).2.le)
  | cons i s =>
    obtain ⟨lo, hi⟩ := seen i List.mem_cons_self
    have floor : ⌊y - x i⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨sub_nonneg.mpr hi, by linarith only [lo]⟩
    rw [List.cons_append, chainProfile, floor, Int.cast_zero, sub_zero,
      ← List.cons_append, pre.read_prefix r (fun j hj => (seen j hj).2)]
    cases r with
    | nil => rfl
    | cons j t => rw [readThrough, ite_eq_right (later j List.mem_cons_self).1.not_ge]

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
  {plan : Sampling.Plan m.F u} {j : ℕ} {ε R : ℝ} {s : List Front}

/-- The launch word reads exactly the right-continuous sample. Splitting
after the node, even when its packet is empty, gives the next cut state. -/
theorem initial_chainProfile (h : Initial m plan j ε R s) :
    chainProfile (scene G s).x (List.range s.length) (launchData s)
      (u ((plan.grid j).grid.cut 0)) = plan.sample j := by
  let q := plan.grid j
  obtain ⟨blocks, all, packet⟩ := initial_packets h
  have firstBlocks (k : ℕ) (hk : k ≤ q.grid.n) :
      Chain (launchData s) (u (q.grid.cut 0)) ((List.range k).flatMap blocks)
        (u (q.grid.cut k)) := by
    induction k with
    | zero => exact .nil _
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (ih (Nat.le_of_succ_le hk)).append (packet k (q.grid.mem_I.mpr hk)).chain
  funext t
  obtain ⟨i, hi, k, ht⟩ := q.exists_gap t
  let y := t - k
  have hy : y ∈ Ico (q.lift i) (q.lift (i+1)) :=
    ⟨le_sub_iff_add_le.mpr ht.1, sub_lt_iff_lt_add.mpr ht.2⟩
  have shift := (chainProfile_periodic (scene G s).x (List.range s.length)
    (launchData s) (u (q.grid.cut 0))).int_mul k y
  rw [mul_one, sub_add_cancel] at shift
  rw [shift, Sampling.Plan.sample, q.sampleProfile_eq_add_int u hi k ht]
  have hn : i+1 ≤ q.grid.n := q.grid.mem_I.mp hi
  have mono := q.lift_strictMonoOn.monotoneOn
  have span : y ∈ Ico (q.lift 0) (q.lift 0 + 1) := by
    rw [← q.period]
    exact ⟨(mono (Nat.zero_le _) (Nat.le_of_succ_le hn) (Nat.zero_le _)).trans hy.1,
      hy.2.trans_le (mono hn (mem_Iic.mpr le_rfl) hn)⟩
  have bounds (v : ℕ) (hv : v < q.grid.n) : q.lift v ∈ Ioo (y-1) (y+1) := by
    have lo := mono (Nat.zero_le _) hv.le (Nat.zero_le _)
    have up := q.lift_strictMonoOn hv.le (mem_Iic.mpr le_rfl) hv
    rw [q.period] at up
    constructor <;> linarith only [lo, up, span.1, span.2]
  have split : List.range q.grid.n = List.range (i+1) ++
      (List.range (q.grid.n - (i+1))).map (fun v => i+1+v) := by
    rw [← List.range_add, Nat.add_sub_of_le hn]
  have path := initial_chain h
  rw [all, split, List.flatMap_append] at path ⊢
  apply path.profile_split (firstBlocks _ hn)
  · intro p hp
    obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hp
    have vi : v ≤ i := Nat.le_of_lt_succ (List.mem_range.mp hv)
    have vn := vi.trans_lt (q.grid.mem_I.mp hi)
    rw [(packet v (q.grid.mem_I.mpr vn)).lift p hp]
    exact ⟨(bounds v vn).1, (mono vn.le (Nat.le_of_succ_le hn) vi).trans hy.1⟩
  · intro p hp
    obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have lt := List.mem_range.mp hw
    have vn : i+1+w < q.grid.n := by omega
    rw [(packet _ (q.grid.mem_I.mpr vn)).lift p hp]
    exact ⟨hy.2.trans_le (mono hn vn.le (Nat.le_add_right _ _)), (bounds _ vn).2⟩

variable {d : Driver m plan j}

/-- The initial profile of the unit run, including the seam and the
constant launch with no labels. -/
theorem Driver.End.eventProfile_sample (z : d.End) :
    z.eventProfile d.A.scene ∅ d.A.entries = plan.sample j := by
  obtain ⟨s, h, hs, hf⟩ := d.launched
  have ord := initial_order h d.A.c
  have path := initial_chain h
  rw [← hs, ← hf] at ord
  rw [← hf] at path
  rw [z.eventProfile_start ord path, hs, hf]
  exact initial_chainProfile h

/-- Both traces at any representative of a node, including zero if
the packet is on the seam. The point value is the outgoing trace. -/
theorem Driver.End.eventProfile_sample_traces (z : d.End) {i : ℕ} {t : ℝ}
    (hi : i ∈ (plan.grid j).grid.I) (ht : (t : Circle) = (plan.grid j).node i) :
    Function.leftLim (z.eventProfile d.A.scene ∅ d.A.entries) t = u ((plan.grid j).grid.cut i) ∧
    z.eventProfile d.A.scene ∅ d.A.entries t = u ((plan.grid j).grid.cut (i+1)) ∧
    Function.rightLim (z.eventProfile d.A.scene ∅ d.A.entries) t =
      u ((plan.grid j).grid.cut (i+1)) := by
  rw [z.eventProfile_sample]
  exact (plan.grid j).sampleProfile_traces plan.exact.bv.1 hi ht

/-- An empty packet leaves the sampled state unchanged, even at the seam. -/
theorem Driver.End.eventProfile_empty_packet (z : d.End) {i : ℕ} {t : ℝ}
    (hi : i ∈ (plan.grid j).grid.I) (ht : (t : Circle) = (plan.grid j).node i)
    (nil : plan.nodeFronts j (plan.η j) ((plan.grid j).node i) = []) :
    Function.leftLim (z.eventProfile d.A.scene ∅ d.A.entries) t =
      z.eventProfile d.A.scene ∅ d.A.entries t := by
  obtain ⟨s, h, _, _⟩ := d.launched
  obtain ⟨blocks, _, packets⟩ := initial_packets h
  have path := (packets i hi).chain
  rw [(packets i hi).empty.mpr nil] at path
  obtain ⟨left, value, _⟩ := z.eventProfile_sample_traces hi ht
  rw [left, value]
  have ends {a b : State} {f : Data} (chain : Chain f a [] b) : a = b := by
    cases chain
    rfl
  exact ends path

end Cycle
end PeriodicEuler
end
end
