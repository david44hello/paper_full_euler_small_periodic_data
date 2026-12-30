-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalFans
public import PeriodicEuler.FlightHistory

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace PeriodicEuler
open OneStep Localize FrontConvergence

/-- The isolated line fans are fixed once for the line solver.
Each use of a front reads the very same two-state fan function. -/
structure LineFans {G : Gas} {base : State} (L : LineSolver G base) where
  fan : State → State → Profile
  isolated : LocalFans.Isolated L fan

/-- A finite collection of flights and the local description off the
interaction times. A fan always refers to the isolated line problem
with the same left and right states. -/
structure ResolvedPath {G : Gas} {base : State} (L : LineSolver G base)
    (models : LineFans L) (r : Run) (p : ℝ → RunInput.Row) (s C ε : ℝ) where
  rows : ∀ t ∈ Icc s (s+1), (p t).Represents r t (start L) C ε
  small : ∀ τ ∈ Icc (0:ℝ) 1, Small base (r.profile (s+τ)) L.smallRadius
  history : FlightHistory.History r p C s (s+1)
  events : Finset ℝ
  physical : ∀ t ∈ Ioo s (s+1), t ∉ events →
    LocalFans.Ordinary (p t) (fun h => r.profile (t+h)) ∧
      ∀ i, let f := (p t).front i; f.fan = models.fan f.left f.right

theorem ResolvedPath.path {G : Gas} {base : State} {L : LineSolver G base}
    {r : Run} {p : ℝ → RunInput.Row} {s C ε : ℝ}
    {models : LineFans L} (d : ResolvedPath L models r p s C ε) : RunInput.Path L r p s C ε :=
  LocalFans.path models.isolated d.rows d.small (d.history.affine.path_timeLip d.small)
    d.events.countable_toSet d.physical

end PeriodicEuler
end
end
