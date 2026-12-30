-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleInitial
public import PeriodicEuler.Backward

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle PrefixLink.CrossingGeometry
open scoped Classical

/-- The Lax tests on adjusted physical speeds give the backward speed
alternatives, also for the reflected family and residual fronts. -/
theorem Cycle.Entry.backward_speeds {G : Gas} {e : Entry} {c v : ℝ}
    (h : e.Fits G c v) (hl : G.soundSpeed e.left ∈ Ioo 0 c)
    (hr : G.soundSpeed e.right ∈ Ioo 0 c) (w : Bool) (x : ℝ) :
    (Backward.Front.mk (if w then x else -x) (if w then v else -v)
      (G.soundSpeed (if w then e.left else e.right)) (G.soundSpeed (if w then e.right else e.left))
      (match e.kind with
        | none => .transverse
        | some a => if a.1 = (if w then Family.fast else Family.slow) then
                      (if a.2 < 0 then .shock else .rare)
                    else .transverse)).Speeds := by
  obtain ⟨hl₀, hlc⟩ := hl
  obtain ⟨hr₀, hrc⟩ := hr
  cases hk : e.kind with
  | none =>
    simp [Entry.Fits, hk] at h
    cases w <;> simp [Backward.Front.Speeds, lt_min_iff, max_lt_iff]
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  | some a =>
    obtain ⟨f, s⟩ := a
    cases f <;> cases w <;> by_cases hs : s < 0 <;>
      simp [Entry.Fits, hk, LaunchSpeeds.Front.Fits,
        LaunchSpeeds.Front.interval, LaunchSpeeds.characteristic,
        hs, Backward.Front.Speeds, lt_min_iff, max_lt_iff] at h ⊢
    all_goals
      try apply Or.inl
      constructor <;> linarith

end PeriodicEuler
end
end
