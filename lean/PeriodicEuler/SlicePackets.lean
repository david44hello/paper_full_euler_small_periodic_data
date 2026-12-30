-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleSlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle FreeFlight PrefixLink.CrossingGeometry
open scoped Classical

theorem Cycle.site_packets {F : Scene ℕ} {f g : Data} {p : ℕ × ℕ}
    {new : List ℕ} {G : Gas} {b : State} {c ε : ℝ}
    (h : Packet G b c ε F f p g new) (hit : F.Incoming p)
    {l r : List ℕ} (ul : l.Nodup) (ur : r.Nodup)
    (lo : l.toFinset = F.labels) (ro : r.toFinset = (result G c F p g new).labels) :
    ((l.filter fun i => decide (F.site i 0 = F.site p.1 0)).Perm [p.1,p.2]) ∧
    ((r.filter fun i => decide ((result G c F p g new).site i 0 = F.site p.1 0)).Perm new) := by
  have ne : p.1 ≠ p.2 := by
    intro he
    have hf := hit.faster
    rw [he] at hf
    exact lt_irrefl _ hf
  have incident (i : ℕ) :
      i ∈ F.labels ∧ F.site i 0 = F.site p.1 0 ↔ i = p.1 ∨ i = p.2 := by
    have ho := hit.only
    cases hit
    grind
  have site (i : ℕ) :
      (result G c F p g new).site i 0 =
        F.site (if i ∈ new then p.1 else i) 0 := by
    by_cases hi : i ∈ new <;>
      simp [Scene.site, Scene.track, result, Cycle.replace, hi]
  constructor
  · have nd : [p.1,p.2].Nodup := by simp [ne]
    refine (List.perm_ext_iff_of_nodup (ul.filter _) nd).2 ?_
    intro i
    rw [List.mem_filter, decide_eq_true_eq, ← List.mem_toFinset, lo, incident i]
    simp
  · refine (List.perm_ext_iff_of_nodup (ur.filter _) h.unique).2 ?_
    intro i
    rw [List.mem_filter, decide_eq_true_eq, ← List.mem_toFinset, ro, site i]
    simp only [result, Cycle.replace, Finset.mem_union, Finset.mem_erase,
      List.mem_toFinset]
    by_cases hi : i ∈ new
    · simp [hi]
    · rw [ite_eq_right hi]
      have hs := incident i
      grind

end PeriodicEuler
end
end
