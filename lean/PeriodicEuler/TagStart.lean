-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagInitial
public import PeriodicEuler.TagFill
public import PeriodicEuler.TagPast
public import PeriodicEuler.TagUpper

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.TagRows.Scheme
open FreeFlight PrefixLink.CrossingGeometry Crossings
open Finiteness TransverseGeneration BornTags.History

private theorem display_roster (F : Scene ℕ) (f : Data) (l : List ℕ) (k : Family) :
    roster (display F f l k) = ↑(Physical.family f l k) := by
  apply congrArg (fun xs : List ℝ => (↑xs : Multiset ℝ))
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hi : (f i).kind with
    | none => simpa [display, Physical.family, Physical.waves, hi] using ih
    | some a =>
      by_cases hk : a.1 = k <;>
        simpa [display, Physical.family, Physical.waves, hi, hk] using ih

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {plan : Sampling.Plan m.F u} {j : ℕ} {A : Clock m} {z : Memory}

/-- Assign the first roster to the launch occurrences in spatial order.
Every other cut reads a rotation of the same marked row. -/
theorem initial (g : TagRows.Scheme A z) (init : g.init = plan.initialStage j A.ε)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε A.D.radius l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l) :
    Nonempty (g.StateAt A.tracker.data A.scene ∅ 0) := by
  obtain ⟨l, h, scene, entries⟩ := launch
  let ids := List.range l.length
  have ord : Order A.scene (nominal G A.c A.entries) ∅ A.scene.x ids := by
    rw [scene, entries]
    exact initial_order h A.c
  have stage (k : Family) : g.d.stage 0 k = display A.scene A.entries ids k := by
    change g.init k = _
    rw [init, scene, entries]
    exact (Cycle.initial_display h k).symm
  obtain ⟨fam, values⟩ := initial_family g.d
  obtain ⟨label, loc, signed⟩ := TagRows.assign (f := A.entries) ord.unique
    (firstRow g.d) fam (fun k => by rw [values k, stage k, display_roster])
  have mem (i : ℕ) (hi : i ∈ A.scene.labels) : i ∈ ids := by
    rwa [← List.mem_toFinset, ord.labels]
  have below (i : ℕ) (hi : i ∈ ids) {a : Family × ℝ}
      (kind : (A.entries i).kind = some a) : label i < g.count 0 := by
    have used := id_mem (id := label) hi kind
    rw [signed] at used
    exact Finset.le_sup (f := Nat.succ) used
  let q : Marking := ⟨fun _ => Static (showRow A.scene A.entries ids label),
    fam, fun _ => (0, 0), fun _ => 0⟩
  have sample_eq (t : ℝ) : sample t (q.row 0) = showRow A.scene A.entries ids label :=
    Static.sample_eq _ _ _ _ t
  refine ⟨⟨q, label, ?_, fun i hi => loc i (mem i hi), ?_, ?_⟩⟩
  · refine ⟨by rw [sample_eq, TagRows.read, signed], ?_, ?_,
      fun i _ hi => (Nat.not_lt_zero i hi).elim,
      fun i hi => (Nat.not_lt_zero i hi).elim,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      change Bound g.band fam (g.count 0) (TurnCount.span g.d 0 0 0) (q.row 0)
      rw [TurnCount.span, ite_eq_left rfl, show g.d.time 0 = 0 from rfl, sub_zero]
      apply Static.bound
      rintro ⟨n, w⟩ hw
      obtain ⟨i, hi, k, kind, rfl, _⟩ := show_mem.mp hw
      exact below i hi kind
    · intro i hi k
      obtain rfl := Nat.eq_zero_of_le_zero hi
      change List.IsRotated ((g.d.stage 0 k).map Front.rep) (project (sample 0 (q.row 0)) fam k)
      rw [sample_eq, read_project loc, stage]
  · intro i hi present
    obtain ⟨a, kind⟩ := Option.isSome_iff_exists.mp present
    exact below i (mem i hi) kind
  · intro y r order
    change Rot (sample (0 - g.d.time 0) (q.row 0)) (showRow A.scene A.entries r label)
    rw [sample_eq]
    exact TagRows.rotated (ord.rotation order ⟨by simp, by simp⟩)

end Cycle.TagRows.Scheme
end PeriodicEuler
end
end
