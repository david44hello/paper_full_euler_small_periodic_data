-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortComparison
public import PeriodicEuler.ShortTerminals

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PeriodicEuler
open Localize JointChoice
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ}

/-- The source tests and assignments have the same initial sections,
labels and competitors. The observation time is chosen after this run. -/
def UnitRuns.Full.terminal_trace (h : UnitRuns.Full s U t b k)
    (ready : (plan s).ShortReady B b k) (n : ℕ) : h.Trace ready n :=
  let a := UnitRuns.Full.ShortLabel.data h ready n
  ⟨a.ι, ℝ, a.run, a.same, a.tests, h.terminal_assignments ready n⟩

/-- Terminal observations use one dense run per mesh. No interval
targets or long-window controls are required of the caller. -/
theorem UnitRuns.Full.terminal_histories (h : UnitRuns.Full s U t b k)
    (ready : (plan s).ShortReady B b k) :
    Nonempty (Histories (plan s) fans U t ready) :=
  h.histories ready (fun n => ⟨(h.terminal_trace ready n).read⟩)

namespace JointChoice

/-- Pass from terminal histories to the entropy estimate using only
the short scale. The sampled concentrations are at twice B, and the
limit uses the exact wave measure at the starting time. -/
def Histories.shortRuns {ready : (plan s).ShortReady B b k}
    (d : Histories (plan s) fans U t ready) (start : Launch s U t)
    (err : Sound.Formula L.toLineSolver) :
    ShortRuns U (m.F.W U) t ((plan s).θ B) B (plan s).H := by
  have sub : Icc t (t + (plan s).θ B) ⊆ Icc t (t+1) :=
    Icc_subset_Icc le_rfl (add_le_add_right ((plan s).time ready.threshold).2.1 _)
  have small : Small base (U t) L.smallRadius := start.small.mono (min_le_right _ _)
  have eq : m.F.W U t = (m.F.sounds (U t)).waves := by
    rw [start.profile.W_eq, start.profile.sounds_eq]
    rfl
  have size (n : ℕ) : (d.run n).ε = d.seq.runs.mesh.η n :=
    congrArg Dense.Scale.ε (d.same n).choose_spec
  refine ShortRuns.ofStrips (D := d.seq.runs.mesh.W) (μ := m.F.sounds)
    (V := d.seq.V) (u := d.run) (ℓ := d.labels) (plan s).hd (plan s).cost
    (fun _ hr => (start.valid _ (sub hr)).1)
    (fun _ hr => d.seq.continuous err.law err.nonneg small start.patch
      ⟨hr.1,(sub (Ioc_subset_Icc_self hr)).2⟩)
    (fun _ hr => d.seq.periodic (sub hr))
    (fun _ hr => d.seq.convergence err.law err.nonneg small start.patch (sub hr))
    (d.seq.runs.mesh.vanish.congr fun n => (size n).symm)
    ?_ eq d.seq.runs.mesh.nonneg (Eventually.of_forall fun n => by
      rw [size n]
      exact d.seq.runs.sampled n) (StripHistory.runs ?_)
  · filter_upwards [d.tests] with n hn
    obtain ⟨w⟩ := hn
    let windows := ready.windows (d.same n).choose_spec w.window w.account w.place w.bounds w.pool
    exact ⟨congrArg Dense.Scale.B (d.same n).choose_spec,⟨windows.short w.sections⟩⟩
  filter_upwards [d.history] with v hv
  intro hi
  exact (hv hi).mono fun n hn => hn.map StripHistory.Observed.data

/-- Reserve one positive common allowance for sound and contacts.
This works even for data with zero sound, and its size is independent
of the density threshold. -/
theorem short_allowance (s : SoundChoice m fans) :
    ∃ d > (0 : ℝ), Physical s d d ∧ ∀ B ≥ (1 : ℝ), (plan s).ShortReady B d d := by
  obtain ⟨u,hu,ok⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (plan s).eventually_small
  change 0 < u at hu
  let d := min 1 (min (s.ρ / 5) (u / 4))
  have pos : 0 < d := lt_min zero_lt_one
    (lt_min (div_pos s.radius (by norm_num)) (by positivity))
  have sqd : d^2 ≤ d := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left
      (show d ≤ 1 from min_le_left _ _) pos.le
  have mass : 2*d + (2*d+d^2) ≤ s.ρ := by
    have le : d ≤ s.ρ / 5 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [sqd,le]
  have dense : (plan s).Small (d+d^2) := by
    have le : d ≤ u / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ok (show d+d^2 ∈ Ico 0 u from ⟨by positivity,by linarith only [sqd,le,hu]⟩)
  obtain ⟨scale,grid,_,chart⟩ := s.caps pos pos.le mass
  exact ⟨d,pos,⟨scale,mass,grid,chart⟩,fun B hb =>
    ⟨hb,pos.le,pos.le,dense,mass.trans (min_le_left _ _)⟩⟩

/-- At a launched slice the unit drawings are fixed before B. Both the
time scale and the constant multiplying the initial cluster functional
come from the same physical plan. -/
theorem Launch.short_step (m : GasSolver G base) (fans : LineModels L.toLineSolver)
    (err : Sound.Formula L.toLineSolver) :
    let s := (SoundChoice.choose m fans).boost
    ∃ d > (0:ℝ), ∀ (U : Flow) (t : ℝ), Launch s U t →
      WaveBounds (soundMass (m.F.W U)) (m.F.K U) d d t →
      ∀ B ≥ (1:ℝ), ∀ r ∈ Icc t (t + (plan s).c₀ / B),
        VarLe (field U entropy r - field U entropy t)
          ((plan s).H * clusterSize (m.F.W U) B t) := by
  intro s
  obtain ⟨d,hd,phys,ready⟩ := short_allowance s
  refine ⟨d,hd,?_⟩
  intro U t start bounds
  obtain ⟨h⟩ := UnitRuns.Full.exists_full s (SoundChoice.choose m fans).scale.boost_cost
    (SoundChoice.choose_margin m fans) start.small.1
    (fun z => mem_closedBall.mpr ((start.small.2.1 z).trans (min_le_left _ _))) phys bounds
  intro B hB
  obtain ⟨history⟩ := h.terminal_histories (ready B hB)
  exact (history.shortRuns start err).step

end JointChoice
end PeriodicEuler
end
end
