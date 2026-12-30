-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabMiddle
public import PeriodicEuler.SlabInitialNet

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Cycle.Driver.End LaunchSpeeds PassageWindow
open scoped Classical

private theorem strand_atLaunch {G : Gas} {base : State} {m : GasSolver G base}
    {u : Profile} {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {l r : ℝ} (c : z.Cell l r) (e : l = 0) :
    (Division.atLaunch c e).f.F = c.f.F ∧
      (Division.atLaunch c e).f.x.entries = c.f.x.entries := by
  subst l
  exact ⟨rfl, rfl⟩

private theorem strand_family (w : Bool) :
    PassageWindow.family w = StripSampling.family w := by
  cases w <;> rfl

/-- Principal launch occurrences correspond to all the initial segments
with the exact original signed strengths and lifts. -/
theorem Cycle.Driver.End.Division.strand_start {G : Gas} {base : State} {m : GasSolver G base}
    {u : Profile} {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} (q : Division z 0 b) (w : Bool) (hb : 0 < b)
    (row : List LaunchSpeeds.Front) (h : (q.initialCell hb).InitialRow row) :
    ∃ e : {i : Fin row.length // (row.get i).wave.1 = family w} ≃
        {f : AssignedStrips.Segment (q.charts w) // f ∈ StripMoves.initial (q.charts w)},
      ∀ i, q.label w (e i).val = i.val.val ∧ q.strength w (e i).val = (row.get i.val).wave.2 ∧
        PeriodicLift.Link (q.slabs w) (q.initialNetAnchor hb w row i.val)
          ⟨Backward.elapsed ((q.slabs w).take (e i).val.i.val),(e i).val.f.x⟩ := by
  let a := q.initialIndex hb
  obtain ⟨hF, hE⟩ :
      (q.initialCell hb).f.F = (q.cell a).f.F ∧
      (q.initialCell hb).f.x.entries = (q.cell a).f.x.entries :=
    strand_atLaunch (q.cell a) q.grid.first
  have hrev : a.rev.val + 1 = q.grid.size := by
    have ha : a.val = 0 := rfl
    have hn : 0 < q.grid.size := a.isLt
    simp only [Fin.rev, ha]
    omega
  have hlen : (q.charts w).length = a.rev.val + 1 :=
    (q.length_charts w).trans hrev.symm
  have hlevel (s : AssignedStrips.Segment (q.charts w)) :
      s ∈ StripMoves.initial (q.charts w) ↔ s.i.val = a.rev.val := by
    simp only [StripMoves.initial, Multiset.mem_filter, StripMoves.mem_segments, true_and]
    change s.i.val + 1 = (q.charts w).length ↔ s.i.val = a.rev.val
    constructor
    · intro hs
      exact Nat.succ.inj (hs.trans hlen)
    · intro hs
      exact (congrArg Nat.succ hs).trans hlen.symm
  let A := {i : Fin row.length // (row.get i).wave.1 = family w}
  let B := {f : AssignedStrips.Segment (q.charts w) //
    f ∈ StripMoves.initial (q.charts w)}
  have hidx (s : B) : q.cellIndex w s.val = a :=
    (q.cellIndex_eq_iff w s.val a).mpr ((hlevel s.val).mp s.property)
  have hread (s : B) (i : Fin row.length) (lab : q.label w s.val = i.val) :
      (row.get i).wave = (family w, q.strength w s.val) := by
    have hk := q.label_kind w s.val
    rw [hidx s, lab, ← hE, h.entry_eq i] at hk
    exact Option.some.inj hk
  have hex (i : A) : ∃ s : B, q.label w s.val = i.val.val := by
    have hi := (h.occurrence i.val).1
    rw [hF] at hi
    have hk : ∃ σ, ((q.cell a).f.x.entries i.val.val).kind =
        some (family w, σ) := by
      refine ⟨(row.get i.val).wave.2, ?_⟩
      rw [← hE, h.entry_eq i.val]
      change some (row.get i.val).wave =
        some (family w, (row.get i.val).wave.2)
      exact congrArg some (Prod.ext i.property rfl)
    obtain ⟨s, lev, lab, _⟩ := q.exists_segment w a hi hk
    exact ⟨⟨s, (hlevel s).mpr lev⟩, lab⟩
  let f : A → B := fun i => (hex i).choose
  have hf (i : A) : q.label w (f i).val = i.val.val :=
    (hex i).choose_spec
  have hinj : Function.Injective f := by
    intro i k eq
    apply Subtype.ext
    apply Fin.ext
    rw [← hf i, ← hf k, eq]
  have hsurj : Function.Surjective f := by
    intro s
    have hm := (q.label_spec w s.val).1
    rw [hidx s, ← hF, h.labels, Finset.mem_range] at hm
    let i : Fin row.length := ⟨q.label w s.val, hm⟩
    let t : A := ⟨i, congrArg Prod.fst (hread s i rfl)⟩
    refine ⟨t, Subtype.ext ?_⟩
    exact q.segment_ext w (f t).val (t := s.val)
      (((hlevel (f t).val).mp (f t).property).trans
        ((hlevel s.val).mp s.property).symm)
      (hf t)
  let e : A ≃ B := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he (i : A) : q.label w (e i).val = i.val.val := hf i
  refine ⟨e, ?_⟩
  intro i
  refine ⟨he i, (congrArg Prod.snd (hread (e i) i.val (he i))).symm, ?_⟩
  have hoff := (q.label_spec w (e i).val).2
  rw [hidx (e i), he i] at hoff
  obtain ⟨k, hk⟩ := hoff
  rw [(hlevel (e i).val).mp (e i).property]
  exact q.initialNetAnchor_link hb w h i.val
    (i.property.trans (strand_family w)) hk

end PeriodicEuler
end
end
