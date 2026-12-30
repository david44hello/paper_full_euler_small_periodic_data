-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PeriodicLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open AssignedStrips (Run Point Padded Adjacent)
open Backward
open PeriodicLift (Anchor Link)
open scoped Classical

def strandAnchor {D : Run} (f : AssignedStrips.Segment D) : Anchor :=
  ⟨elapsed ((D.map AssignedStrips.Chart.slab).take f.i.val),f.f.x⟩

private theorem strand_split (D : Run) (n : ℕ) (h : n + 1 < D.length) :
    let ds := D.map AssignedStrips.Chart.slab
    let d := (D[n]'(Nat.lt_trans (Nat.lt_succ_self n) h)).slab
    ∃ rest : List Slab, ds = ds.take n ++ d :: D[n+1].slab :: rest ∧
      ds.take (n+1) = ds.take n ++ [d] := by
  induction n generalizing D with
  | zero =>
    cases D with
    | nil => simp at h
    | cons a D =>
      cases D with
      | nil => simp at h
      | cons b D =>
        exact ⟨D.map AssignedStrips.Chart.slab, rfl, rfl⟩
  | succ n ih =>
    cases D with
    | nil => simp at h
    | cons a D =>
      have h' : n + 1 < D.length := Nat.lt_of_succ_lt_succ h
      obtain ⟨rest, hr, ht⟩ := ih D h'
      exact ⟨rest, congrArg (List.cons a.slab) hr,
        congrArg (List.cons a.slab) ht⟩

private theorem strand_out {D : Run} (pad : Padded D)
    (f : AssignedStrips.Segment D) :
    ∃ g, f.chart.slab.Out f.foot.x g ∧ g.x = f.f.x - (⌊f.start⌋ : ℝ) := by
  obtain ⟨L, U, M, windows⟩ := pad
  have hm : f.chart ∈ D := by
    exact List.mem_iff_getElem.mpr ⟨f.i.val, f.i.isLt, rfl⟩
  obtain ⟨hw, hl, hu⟩ := windows f.chart hm
  have ht := abs_le.mp (f.travel hw.speed)
  have he : f.foot.x + (⌊f.start⌋ : ℝ) = f.start := f.foot_pos
  have hx : f.f.x - (⌊f.start⌋ : ℝ) ∈ Icc (L - 1) U := by
    constructor
    · linarith only [he, ht.2, hl, f.foot.unit.1]
    · linarith only [he, ht.1, hu, f.foot.unit.2]
  obtain ⟨g, hg, hgw, hgx, k, hk⟩ :=
    AssignedStrips.copy_in_window hw (f := f.f) f.mem f.wave hx
      ⟨⌊f.start⌋, (sub_add_cancel _ _).symm⟩
  have hzero : f.f.x = g.x + (k : ℝ) := by
    simpa only [Front.pos, mul_zero, sub_zero] using hk 0
  have hT : f.start = g.pos f.chart.slab.T + (k : ℝ) :=
    hk f.chart.slab.T
  refine ⟨g, ⟨hg, hgw, ?_⟩, hgx⟩
  linarith only [hT, hzero, he, hgx]

/-- All members of a packet have compatible lifts with their actual anchors. -/
theorem strand_place {D : Run} (pad : Padded D) (adj : Adjacent D) (X : Point)
    (pos : 0 < X.level) (lt : X.level < D.length) :
    let ds := D.map AssignedStrips.Chart.slab
    ∃ (pre rest : List Slab) (d e : Slab) (x : ℝ), ds = pre ++ d :: e :: rest ∧ d.Joins e ∧
      (∀ f : AssignedStrips.Segment D, f.top = X →
        ∃ g, e.In x g ∧ Link ds (strandAnchor f) ⟨elapsed pre + d.T,g.x⟩) ∧
      (∀ f : AssignedStrips.Segment D, f.foot = X →
        ∃ g, d.Out x g ∧ Link ds (strandAnchor f) ⟨elapsed pre,g.x⟩) := by
  let n := X.level - 1
  have hn : n + 1 = X.level := Nat.sub_add_cancel pos
  have hn' : n + 1 < D.length := by
    rw [hn]
    exact lt
  let i : Fin D.length := ⟨n + 1, hn'⟩
  let j : Fin D.length := ⟨n, Nat.lt_trans (Nat.lt_succ_self n) hn'⟩
  let ds := D.map AssignedStrips.Chart.slab
  obtain ⟨rest, hr, ht⟩ := strand_split D n hn'
  have htake : ds.take (n + 1) = ds.take n ++ [D[j].slab] := ht
  have htime : elapsed (ds.take (n + 1)) =
      elapsed (ds.take n) + D[j].slab.T := by
    rw [htake, PeriodicLift.elapsed_append]
    simp only [elapsed, add_zero]
  refine ⟨ds.take n, rest, D[j].slab, D[i].slab, X.x, hr, adj i j rfl, ?_, ?_⟩
  · intro f hf
    have hi : f.i.val = n + 1 := by
      rw [hn]
      exact congrArg AssignedStrips.Point.level hf
    have hfi : f.i = i := Fin.ext hi
    have hx : f.f.x = X.x := congrArg AssignedStrips.Point.x hf
    have hm := f.mem
    rw [hfi] at hm
    refine ⟨f.f, ⟨hm, f.wave, hx⟩, ?_⟩
    change Link ds ⟨elapsed (ds.take f.i.val), f.f.x⟩
      ⟨elapsed (ds.take n) + D[j].slab.T, f.f.x⟩
    rw [hi, htime]
    exact Link.refl _
  · intro f hf
    have hlev : f.i.val + 1 = X.level :=
      congrArg AssignedStrips.Point.level hf
    have hj : f.i.val = n := Nat.succ.inj (hlev.trans hn.symm)
    have hfj : f.i = j := Fin.ext hj
    obtain ⟨g, hg, hgx⟩ := strand_out pad f
    have hslab : f.chart.slab = D[j].slab :=
      congrArg (fun k : Fin D.length => D[k].slab) hfj
    rw [hslab, hf] at hg
    refine ⟨g, hg, ?_⟩
    change Link ds ⟨elapsed (ds.take f.i.val), f.f.x⟩
      ⟨elapsed (ds.take n), g.x⟩
    rw [hj, hgx, sub_eq_add_neg, ← Int.cast_neg]
    exact Link.copy _ (-⌊f.start⌋)

end PeriodicEuler
end
end
