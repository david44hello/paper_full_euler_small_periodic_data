-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortConstruction

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open scoped Topology
set_option autoImplicit false

/-- Discard finitely many tolerances before launching a run. Each new
sample has precisely the grid, states and strengths of its old index. -/
def Sampling.Plan.tail {F : RiemannSolver} {u : Profile} (p : Sampling.Plan F u) (N : ℕ) :
    Sampling.Plan F u := {p with
  η := fun n => p.η (n+N)
  vanish := p.vanish.comp (tendsto_add_atTop_nat N)
  grid := fun n => p.grid (n+N) }

namespace UnitRuns

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {models : LineModels L.toLineSolver} {s : SoundChoice m models}
    {U : Flow} {t b k : ℝ} {p : Sampling.Plan m.F (U t)} {n : ℕ}

/-- Conditions for a drawing at *every* retained index. These concern
the original sample and the numerical scale, before any flight choices. -/
structure Fine (s : SoundChoice m models) (p : Sampling.Plan m.F (U t)) (b k : ℝ)
    (n : ℕ) : Prop where
  mesh : p.η n ≤ 1
  accuracy : error m p n ≤ b^2 / 2
  tiny : p.η n ≤ s.scale.γ / 2
  speed : s.scale.c + m.J + p.η n ≤ s.scale.C
  line : s.scale.C * (2*b) + (2*k+b^2) + p.η n ≤ L.smallRadius
  threshold : ∃ θ > (0:ℝ), PrefixBook.Scale (p.initialRoster n (p.η n))
    (TurnCount.planLimits p s.scale.Δ s.scale.H (p.η n)) s.scale.H s.scale.R s.scale.Δ (p.η n) θ

theorem fine_tail (s : SoundChoice m models) (p : Sampling.Plan m.F (U t))
    (strict : s.scale.c + m.J < s.scale.C) (size : JointChoice.Physical s b k) :
    ∃ N : ℕ, ∀ n, Fine (U := U) (t := t) s (p.tail N) b k n := by
  have hb := size.scale.pos
  have good : ∀ᶠ n in atTop, Fine (U := U) (t := t) s p b k n := by
    filter_upwards [p.vanish.eventually_lt_const zero_lt_one,
      (vanish p).eventually_lt_const (by positivity : 0 < b^2 / 2),
      p.vanish.eventually_lt_const (half_pos s.scale.gap),
      p.vanish.eventually_lt_const (sub_pos.mpr strict),
      line_cap s p size.scale.nonneg size.grid,
      PrefixBook.eventual_threshold p s.scale.small s.scale.room.1 s.scale.state]
      with n small acc tiny speed line cutoff
    obtain ⟨θ,hθ,cut⟩ := cutoff
    exact ⟨small.le,acc.le,tiny.le,by linarith only [speed],line,θ,hθ,cut θ hθ le_rfl⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 good
  refine ⟨N,fun n => ?_⟩
  obtain ⟨mesh,acc,tiny,speed,line,θ,hθ,threshold⟩ := hN (n+N) (Nat.le_add_left _ _)
  exact ⟨mesh,acc,tiny,speed,line,θ,hθ,threshold⟩

theorem Fine.driver (h : Fine (U := U) (t := t) s p b k n)
    (cost : (s.scale.c+2) * max m.J m.K ≤ s.scale.H)
    (close : ∀ x, U t x ∈ closedBall base s.scale.launchBall)
    (size : JointChoice.Physical s b k)
    (cap : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t) :
    ∃ d : Cycle.Driver m p n, Chosen s d := by
  obtain ⟨θ,ht,sc⟩ := h.threshold
  obtain ⟨a,init,_⟩ := s.scale.D.of_profile.choose_spec.2 (U := U t)
    (fun x => closedBall_subset_closedBall (min_le_left _ _) (close x)) p n _
    (p.grid n).grid.positive
  let w := s.scale.allowance init ht size.scale s.constants.gain cap.1 cap.2
    ((envelope p n).1.trans h.accuracy) size.grid
  have room := s.scale.room_of_anchor cost init w h.mesh
    (closedBall_subset_closedBall (min_le_right _ _) (close _))
  let A := Cycle.launch s.scale.D s.scale.B p n init s.scale.upper ht
  have margin : A.Margin s.scale.γ := ⟨s.scale.gap,s.scale.floor,s.scale.excess⟩
  have small : s.scale.γ ≤ m.J :=
    s.scale.floor.trans ((FanReadout.sound_floor m (mem_closedBall_self m.positive.le)).trans
      (s.scale.D.bounds.sound base (mem_closedBall_self s.scale.D.positive.le)).2)
  have build : w.Available s.scale.R := w.available room margin h.tiny small h.speed
  let d := build.driver room rfl margin sc
  exact ⟨d,rfl,rfl,rfl,rfl,build.prefixErrors room rfl margin sc d.endState⟩

end UnitRuns

end PeriodicEuler
end
end
