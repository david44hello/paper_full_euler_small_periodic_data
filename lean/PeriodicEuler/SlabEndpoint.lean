-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleEventProfile
public import PeriodicEuler.CycleTimeline

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace Cycle
open PrefixLink.CrossingGeometry

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {initial : Profile}
    {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {t : ℝ}

/-- The physical ceiling is strictly below the speed of residual fronts. -/
theorem Driver.sound_bounds (d : Driver m plan j) {y : State} (hy : y ∈ closedBall base d.R) :
    G.soundSpeed y ∈ Ioo 0 d.A.c ∧ G.soundSpeed y ≤ m.J := by
  have sub : d.R ≤ d.A.D.radius := d.script.limit.trans (min_le_left _ _)
  obtain ⟨pos,le⟩ := d.A.D.launch_bounds.sound y (closedBall_subset_closedBall sub hy)
  exact ⟨⟨pos,le.trans_lt ((lt_add_of_pos_right _ d.margin.pos).trans_le d.margin.speed)⟩,le⟩

namespace Driver.End.FlightAt
variable (f : z.FlightAt t) {i : ℕ} {a : Family × ℝ}

/-- Both traces of every live label, including traces hidden by a tie. -/
theorem live_ball : Inside (closedBall base d.R) f.F f.x.entries := by
  have safe := ((d.script.conclusion d.scale).prefixes f.depart.forget).2.1
  obtain ⟨_,_,_,_,_,cur⟩ := d.script.project f.depart.forget safe
  have sub := closedBall_subset_closedBall (x := base) safe.1
  exact fun i hi => ⟨sub (cur.states i hi).1,sub (cur.states i hi).2⟩

theorem live_sound :
    Inside {y | G.soundSpeed y ∈ Ioo 0 d.A.c ∧ G.soundSpeed y ≤ m.J} f.F f.x.entries :=
  fun i hi => ⟨d.sound_bounds (f.live_ball i hi).1,d.sound_bounds (f.live_ball i hi).2⟩

/-- The band applies to the adjusted velocity used for motion. -/
theorem physical_band (hi : i ∈ f.F.labels) (kind : (f.x.entries i).kind = some a) :
    LaunchSpeeds.Band m.J a.1 (f.v i) := by
  have fits := f.tune.fits i hi
  rw [Entry.Fits,kind] at fits
  have box := Clock.within (d.script.safe d.scale f.depart.forget) i hi
  exact fits.band d.A.D.bounds box.1 box.2

theorem physical_speed_lt (hi : i ∈ f.F.labels) (kind : (f.x.entries i).kind = some a) :
    |f.v i| < m.J := by
  have band := f.physical_band hi kind
  cases ha : a.1 <;> rw [ha] at band
  case fast =>
    rw [abs_of_pos band.1]
    exact band.2
  case contact =>
    rw [show f.v i = 0 from band,abs_zero]
    exact zero_lt_one.trans_le m.one
  case slow =>
    rw [abs_of_neg band.2]
    exact neg_lt.mp band.1

/-- Residual fronts move at the ceiling itself. -/
theorem live_speed (hi : i ∈ f.F.labels) : |f.v i| ≤ d.A.c := by
  cases kind : (f.x.entries i).kind with
  | none =>
    have fits := f.tune.fits i hi
    rw [Entry.Fits,kind] at fits
    rw [show f.v i = d.A.c from fits,abs_of_nonneg ((zero_le_one.trans m.one).trans d.A.upper)]
  | some a => exact (f.physical_speed_lt hi kind).le.trans d.A.upper

variable (cut : d.A.Endpoint (initial ((plan.grid j).grid.cut 0)) f.x f.F ∅)

/-- A nonempty word begins with the cut state. After total annihilation the
empty word retains the exterior trace recorded by the last edit. -/
theorem cut_ball (start : initial ((plan.grid j).grid.cut 0) ∈ closedBall base d.R) :
    cut.cut ∈ closedBall base d.R := by
  cases word : cut.word with
  | nil =>
    have empty : f.F.labels = ∅ := by rw [← cut.order.labels,word]; rfl
    rw [cut.empty word,← z.fallback_prefix f.depart f.land.prefix empty]
    exact z.fallback_ball start
  | cons i rest =>
    have path := cut.chain
    rw [word] at path
    rw [path.head_eq]
    exact (f.live_ball i (by rw [← cut.order.labels,word]; simp)).1

theorem cut_sound (start : initial ((plan.grid j).grid.cut 0) ∈ closedBall base d.R) :
    G.soundSpeed cut.cut ∈ Ioo 0 d.A.c ∧ G.soundSpeed cut.cut ≤ m.J :=
  d.sound_bounds (f.cut_ball cut start)

/-- Bounds in forward word order for the chosen departure cut. -/
theorem endpoint_crude (start : initial ((plan.grid j).grid.cut 0) ∈ closedBall base d.R) :
    let e := f.depart.endpoint (initial ((plan.grid j).grid.cut 0))
    let good := {y ∈ closedBall base d.R | G.soundSpeed y ∈ Ioo 0 d.A.c ∧ G.soundSpeed y ≤ m.J}
    e.cut ∈ good ∧ ∀ i ∈ e.word,
      (f.x.entries i).left ∈ good ∧ (f.x.entries i).right ∈ good ∧ |f.v i| ≤ d.A.c ∧
      ∀ a, (f.x.entries i).kind = some a → |f.v i| < m.J := by
  intro e good
  refine ⟨⟨f.cut_ball e start,f.cut_sound e start⟩,?_⟩
  intro i hi
  have mem : i ∈ f.F.labels := e.order.labels ▸ List.mem_toFinset.mpr hi
  exact ⟨⟨(f.live_ball i mem).1,(f.live_sound i mem).1⟩,
    ⟨(f.live_ball i mem).2,(f.live_sound i mem).2⟩,f.live_speed mem,
    fun _ kind => f.physical_speed_lt mem kind⟩

/-- On a positive subinterval both ends retain the forward circular order.
Strict separation at the midpoint rules out persistent ties, also across the seam. -/
theorem subflight_pairs {l r : ℝ} (hl : 0 ≤ l) (lt : l < r) (hr : r ≤ f.Δ) :
    let X := fun i s => cut.lift i + f.v i * s
    cut.word.Pairwise (fun i k =>
      X i l ≤ X k l ∧ X k l ≤ X i l + 1 ∧ X i r ≤ X k r ∧ X k r ≤ X i r + 1 ∧
      (X i l ≠ X k l ∨ X i r ≠ X k r) ∧
      (X k l ≠ X i l + 1 ∨ X k r ≠ X i r + 1)) := by
  have adj := f.tune.adjustment
  have left := (cut.order.fly_clear adj hl (f.clear l (lt.trans_le hr))).pairs
  have right := cut.order.flight_pairs adj (hl.trans_lt lt) fun s hs =>
    f.clear s (hs.2.trans_le hr) s ⟨hs.1,le_rfl⟩
  have mid : (l+r)/2 ∈ Ioo l r := ⟨by linarith only [lt],by linarith only [lt]⟩
  have strict := (cut.order.clear_strict adj (hl.trans_lt mid.1)
    (f.clear _ (mid.2.trans_le hr))).1
  refine ((left.and right).and strict).imp ?_
  rintro i k ⟨⟨p,q⟩,inside⟩
  refine ⟨p.left,p.right,q.left,q.right,?_,?_⟩
  · by_contra! eq
    linarith only [inside.1,eq.1,eq.2]
  · by_contra! eq
    linarith only [inside.2,eq.1,eq.2]

end Driver.End.FlightAt
end Cycle
end PeriodicEuler
end
end
