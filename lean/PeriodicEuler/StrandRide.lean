-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandMotion
public import PeriodicEuler.StrandSeparation

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Localize Crossings
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b v : ℝ} {L : LineSolver G base}
    (q : z.Division 0 b) (w : Bool) (i : Fin q.grid.size)

/-- The path clock starts at t₀. The segment clock runs backwards from the upper cut. -/
def MiddleRide (t₀ : ℝ) (f : Track) (s : AssignedStrips.Segment (q.charts w)) : Prop :=
  s ∈ q.middleSegments w i ∧ q.strength w s = f.σ ∧
    ∀ t ∈ Icc (q.grid.cut i.val) (q.grid.cut (i.val+1)),
      Int.fract (f.x (t - t₀)) = Int.fract (s.f.pos (q.grid.cut (i.val+1) - t))

/-- A continuous fast path follows a unique segment on the entire closed cell.
Only the interior observations are used to distinguish segments. -/
theorem middle_ride (origin C : ℝ) (fans : LineModels L) (hv : v ∈ q.grid.cell i) :
    let k := ((z.physicalRun origin).stage (origin+v)).val
    let D := z.slabDiagram origin b w C
    ∀ f ∈ D.paths k .fast,
      ContinuousOn (fun t => f.x (t - D.time k)) (Icc (q.grid.cut i.val) (q.grid.cut (i.val+1))) →
      ∃! s, q.MiddleRide w i (D.time k) f s := by
  intro k D f hf cont
  let A := {s // s ∈ q.middleSegments w i}
  let g (s : A) (t : ℝ) := s.val.f.pos (q.grid.cut (i.val+1) - t)
  have hits (t : ℝ) (ht : t ∈ q.grid.cell i) :
      ∃ s : A, q.strength w s.val = f.σ ∧ Int.fract (f.x (t - D.time k)) = Int.fract (g s t) := by
    have same := q.middle_slabDiagram_at w i origin C fans hv ht
    simp only [Same, middleRoster, List.map_map] at same
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp (same.symm.subset (List.mem_map_of_mem hf))
    exact ⟨⟨s, Multiset.mem_toList.mp hs⟩, congrArg Front.σ eq, (congrArg Front.x eq).symm⟩
  have cg (s : A) : ContinuousOn (g s) (Icc (q.grid.cut i.val) (q.grid.cut (i.val+1))) := by
    unfold g Backward.Front.pos
    fun_prop
  obtain ⟨s, strength, pos⟩ := strand_motion _ _ (hv.1.trans hv.2) _ cont g cg
    (fun _ ht s r eq => Subtype.ext (q.middle_pos_inj w i ht s.property r.property eq))
    (fun s => q.strength w s.val = f.σ) hits
  refine ⟨s.val, ⟨s.property, strength, pos⟩, ?_⟩
  intro r hr
  have closed : v ∈ Icc (q.grid.cut i.val) (q.grid.cut (i.val+1)) := ⟨hv.1.le, hv.2.le⟩
  exact q.middle_pos_inj w i hv hr.1 s.property ((hr.2.2 v closed).symm.trans (pos v closed))

/-- Any assignment of matching segments preserves their multiplicities.
At the chosen interior time, the circular positions already recover the segments. -/
theorem middle_ride_map (origin C : ℝ) (fans : LineModels L) (hv : v ∈ q.grid.cell i) :
    let k := ((z.physicalRun origin).stage (origin+v)).val
    let D := z.slabDiagram origin b w C
    let paths := D.paths k .fast
    ∀ assign : {f // f ∈ paths} → AssignedStrips.Segment (q.charts w),
      (∀ f, q.MiddleRide w i (D.time k) f.val (assign f)) →
      (paths.attach.map assign : Multiset _) = q.middleSegments w i := by
  intro k D paths assign ride
  let S := q.middleSegments w i
  let pos (s : AssignedStrips.Segment (q.charts w)) :=
    Int.fract (s.f.pos (q.grid.cut (i.val+1) - v))
  let pathPos (f : Track) := Int.fract (f.x (v - D.time k))
  have perm : (S.toList.map pos).Perm (paths.map pathPos) := by
    have same := q.middle_slabDiagram_at w i origin C fans hv hv
    have h := List.Perm.map Front.x same
    simp only [middleRoster, List.map_map] at h
    exact h
  let lift : {f // f ∈ paths} → {s // s ∈ S} := fun f => ⟨assign f, (ride f).1⟩
  let read (s : {s // s ∈ S}) := pos s.val
  have inj : Function.Injective read := fun s r eq =>
    Subtype.ext (q.middle_pos_inj w i hv s.property r.property eq)
  have eq : (paths.attach.map lift : Multiset _) = S.attach := by
    apply Multiset.map_injective inj
    have agree : read ∘ lift = fun f => pathPos f.val := by
      funext f
      exact ((ride f).2.2 v ⟨hv.1.le, hv.2.le⟩).symm
    rw [Multiset.map_coe, List.map_map, agree, List.attach_map_val]
    change (paths.map pathPos : Multiset ℝ) = S.attach.map (fun s => pos s.val)
    rw [Multiset.attach_map_val']
    exact (Multiset.coe_eq_coe.mpr perm.symm).trans (by
      rw [← Multiset.map_coe, Multiset.coe_toList])
  have val := congrArg (Multiset.map Subtype.val) eq
  rw [Multiset.map_coe, List.map_map, Multiset.attach_map_val] at val
  exact val

/-- When all paths are continuous the assignment exists, including for the empty roster. -/
theorem middle_rides (origin C : ℝ) (fans : LineModels L) (hv : v ∈ q.grid.cell i) :
    let k := ((z.physicalRun origin).stage (origin+v)).val
    let D := z.slabDiagram origin b w C
    let paths := D.paths k .fast
    (∀ f ∈ paths,
      ContinuousOn (fun t => f.x (t - D.time k)) (Icc (q.grid.cut i.val) (q.grid.cut (i.val+1)))) →
    ∃ assign : {f // f ∈ paths} → AssignedStrips.Segment (q.charts w),
      (∀ f, q.MiddleRide w i (D.time k) f.val (assign f)) ∧
      (paths.attach.map assign : Multiset _) = q.middleSegments w i := by
  intro k D paths cont
  choose assign ride using fun f : {f // f ∈ paths} =>
    (q.middle_ride w i origin C fans hv f.val f.property (cont f.val f.property)).exists
  exact ⟨assign, ride, q.middle_ride_map w i origin C fans hv assign ride⟩

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
