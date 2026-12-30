-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.UnitRuns
public import PeriodicEuler.CycleContact
public import PeriodicEuler.CommonTrajectory

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineSolver G base}
    {models : LineModels L} {s : SoundChoice m models}
    {U : Flow} {t b k : ℝ} {p : Sampling.Plan m.F (U t)}

namespace UnitRuns

/-- The three measured sequences use the same motions and include
every crossing of an integer translate, even between mixed edits.
Contact changes are read from the very same group clock. -/
def restart (h : UnitRuns s U t b k p) :
    RestartRun L models m.frozenBox.chart U t b k s.c₁ where
  R := h.R
  row := h.row
  err := error m p
  Ω := closedBall base s.scale.D.p.d
  δ := 2*s.scale.D.p.d
  chart := s.scale.D.p.L
  C := s.scale.C
  drawing := h.drawing
  fits := s.size
  pressure_room := s.pressure
  room := s.coarse
  physical := h.physical
  flights := h.flights
  startContacts := by
    filter_upwards [h.selected] with n hn
    obtain ⟨d,hd⟩ := hn
    rw [hd.scene,hd.rows]
    exact d.endState.initialContacts t models
  contacts _ := by
    filter_upwards [h.ordinary] with τ hτ
    intro ht
    filter_upwards [hτ ht] with n hn
    obtain ⟨d,hd,ord⟩ := hn
    rw [hd.scene,hd.rows,hd.run]
    exact d.endState.contacts t models ord

end UnitRuns

namespace JointChoice

variable {line : LineInput G base} {fans : LineModels line.toLineSolver}
    {r c d A H : ℝ} {q : Scheme line d A H}

/-- Realize the full restart on the chosen chart, independently of
the later selection of endpoint subsequences or characteristic strips. -/
theorem restart (m : GasSolver G base) (fans : LineModels line.toLineSolver)
    {F : RiemannSolver} {Ω : Set State} (hr : r ≤ m.frozenBox.radius)
    (eq : F = m.F) (dom : Ω = closedBall base r) (hc : c = m.c)
    (small : ∀ x, U t x ∈ closedBall base (SoundChoice.choose m fans).boost.scale.launchBall)
    (bv : PeriodBV (U t)) (hb : 0 < b) (hk : 0 ≤ k)
    (size : 2*b+(2*k+b^2) ≤ (SoundChoice.choose m fans).boost.scale.Δ)
    (cap : WaveBounds (soundMass (F.W U)) (F.K U) b k t) :
    Nonempty (RestartRun line.toLineSolver fans (m.working hr eq dom hc).pressure U t b k
      (SoundChoice.choose m fans).boost.c₁) := by
  subst F Ω c
  obtain ⟨_,_,_,⟨runs⟩⟩ := UnitRuns.chosen (U := U) (t := t) m fans bv small hb hk size cap
  exact ⟨runs.restart⟩

def draw (m : GasSolver G base) (fans : LineModels line.toLineSolver)
    (hr : r ≤ m.frozenBox.radius) (eq : q.solver = m.F)
    (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c)
    (gain : q.p.c₁ = (SoundChoice.choose m fans).boost.c₁)
    (small : q.p.R ≤ min (radius (L := line) (SoundChoice.choose m fans).boost)
      (SoundChoice.choose m fans).boost.ρ) (U : Flow) :
    Sound.Draw q U (m.working hr eq dom hc) fans := by
  intro t _ close valid b k scale room cap
  have inside := small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have grid := small.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have bound : 2*b+(2*k+b^2) ≤ q.p.R := by
    linarith only [scale.pos,scale.nonneg,room,sq_nonneg b]
  rw [gain]
  exact (restart m fans hr eq dom hc (fun x => mem_closedBall.mpr ((close x).trans inside))
    (valid t ⟨le_rfl,by linarith⟩).1 scale.pos scale.nonneg (bound.trans grid) cap).some

end JointChoice

end PeriodicEuler
end
end
