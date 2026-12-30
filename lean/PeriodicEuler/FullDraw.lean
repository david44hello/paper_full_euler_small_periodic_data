-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortGeometry
public import PeriodicEuler.ShiftLaunch

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
set_option autoImplicit false

namespace JointChoice

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k r c C d A H : ℝ}
    {F : RiemannSolver} {Ω : Set State} {q : Scheme L d A H}

/-- A retained unit approximation is read back directly from the
restart, including the rows on the exceptional slices. -/
structure Retained (s : SoundChoice m fans) (U : Flow) (t b k : ℝ)
    (R : ℕ → OneStep.Run) (rows : ℕ → ℝ → RunInput.Row) (C : ℝ) where
  full : UnitRuns.Full s U t b k
  run : R = full.run
  row : rows = full.rows
  cost : C = s.scale.C

/-- Select the driver and the restart together. Choosing only an
inhabitant of the weaker restart type would lose the equalities. -/
theorem select (m : GasSolver G base) (fans : LineModels L.toLineSolver)
    (hr : r ≤ m.frozenBox.radius) (eq : F = m.F)
    (dom : Ω = closedBall base r) (hc : c = m.c)
    (gain : C = (SoundChoice.choose m fans).boost.c₁)
    (close : ∀ x, U t x ∈ closedBall base (SoundChoice.choose m fans).boost.scale.launchBall)
    (bv : PeriodBV (U t)) (size : Physical (SoundChoice.choose m fans).boost b k)
    (cap : WaveBounds (soundMass (F.W U)) (F.K U) b k t) :
    ∃ a : RestartRun L.toLineSolver fans (m.working hr eq dom hc).pressure U t b k C,
      Nonempty (Retained (SoundChoice.choose m fans).boost U t b k a.R a.row a.C) := by
  subst F Ω c C
  obtain ⟨v⟩ := UnitRuns.Full.exists_full (U := U) (t := t) (SoundChoice.choose m fans).boost
    (SoundChoice.choose m fans).scale.boost_cost (SoundChoice.choose_margin m fans)
    bv close size cap
  exact ⟨v.unit.restart,⟨⟨v,rfl,rfl,rfl⟩⟩⟩

structure SelectedDraw (s : SoundChoice m fans) (q : Scheme L d A H) (U : Flow)
    (w : Working G base q.solver q.p.domain q.p.c) where
  draw : Sound.Draw q U w fans
  retain : ∀ {t b k}, ∀ h : Sound.Ready q U w b k t, ∀ f : Sound.Formula L.toLineSolver,
    let a := h.runs f draw
    Nonempty (Retained s U t b k a.R a.row a.C)

theorem draw_full (m : GasSolver G base) (fans : LineModels L.toLineSolver)
    (hr : r ≤ m.frozenBox.radius) (eq : q.solver = m.F)
    (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c)
    (gain : q.p.c₁ = (SoundChoice.choose m fans).boost.c₁)
    (small : q.p.R ≤ min (radius (L := L) (SoundChoice.choose m fans).boost)
      (SoundChoice.choose m fans).boost.ρ) (U : Flow) :
    Nonempty (SelectedDraw (SoundChoice.choose m fans).boost q U (m.working hr eq dom hc)) := by
  let s := (SoundChoice.choose m fans).boost
  let w := m.working hr eq dom hc
  have supply (t : ℝ) (_ : 0 ≤ t) (close : ∀ x, dist (U t x) base ≤ q.p.R)
      (valid : ∀ v ∈ Icc t (t+1), RegularTime G U v)
      (b k : ℝ) (scale : OneStep.Scale b k q.p.c₁)
      (room : 3*b+(3*k+2*b^2) ≤ q.p.R)
      (cap : WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) b k t) :
      ∃ a : RestartRun L.toLineSolver fans w.pressure U t b k q.p.c₁,
        Nonempty (Retained s U t b k a.R a.row a.C) := by
    have bound : 2*b+(2*k+b^2) ≤ q.p.R := by
      linarith only [scale.pos,scale.nonneg,room,sq_nonneg b]
    have inside := small.trans ((min_le_left _ _).trans (min_le_left _ _))
    have mass : 2*b+(2*k+b^2) ≤ s.ρ := bound.trans (small.trans (min_le_right _ _))
    obtain ⟨sc,grid,_,state⟩ := s.caps scale.pos scale.nonneg mass
    exact select m fans hr eq dom hc gain (fun x => mem_closedBall.mpr ((close x).trans inside))
      (valid t (left_mem_Icc.mpr (lt_add_one _).le)).1 ⟨sc,mass,grid,state⟩ cap
  choose draw keep using supply
  exact ⟨⟨draw,fun h _ => keep _ h.nonneg h.close h.valid _ _ h.scale h.small h.cap⟩⟩

/-- On shifted windows the initial profile need only fit the launch
ball. There is no lower bound on a scheme's smaller radius. -/
theorem shift_full (m : GasSolver G base) (fans : LineModels L.toLineSolver)
    (formula : Sound.Formula L.toLineSolver) :
    let s := (SoundChoice.choose m fans).boost
    ShiftReady s U t r → Physical s b k →
    WaveBounds (soundMass (m.F.W U)) (m.F.K U) b k t →
    ∃ a : ShiftLaunch s U t b k r, Nonempty (Retained s U t b k a.input.R a.input.row a.input.C) := by
  intro s ready size cap
  obtain ⟨v⟩ := UnitRuns.Full.exists_full (U := U) (t := t) s
    (SoundChoice.choose m fans).scale.boost_cost (SoundChoice.choose_margin m fans)
    ready.small.1 (fun y => mem_closedBall.mpr ((ready.small.2.1 y).trans (min_le_left _ _)))
    size cap
  let a : ShiftLaunch s U t b k r := ⟨ready,formula,v.mesh,v.coeff,fun n => (v.fine n).mesh,v.unit⟩
  exact ⟨a,⟨⟨v,rfl,rfl,rfl⟩⟩⟩

end JointChoice

end PeriodicEuler
end
end
