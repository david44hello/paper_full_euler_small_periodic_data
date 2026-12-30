-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleCriterion
public import PeriodicEuler.CycleTracks

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry

variable {G : Gas} {base : State} {m : GasSolver G base}
  {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ}
  {A : Clock m} {x y : Memory} {F : Scene ℕ} {n i : ℕ}
  {D Δ R t γ : ℝ} {s : Pending} {l : Finiteness.Limits}

namespace Allowance
variable {w : Allowance A plan j D Δ}

theorem Available.book (h : w.Available R) (z : Room A plan j D R Δ) :
    Clock.Book A w.view plan j D R Δ where
  ledger := h.ledger z
  limit := z.domain
  project p safe := h.current z.launch p safe

/-- From the signed marking on controlled prefixes, with the launch
and the numerical scales fixed first, obtain one complete execution.
No counts, budgets for cuts, terminal rows or error paths are supplied. -/
def Available.driver (h : w.Available R) (z : Room A plan j D R Δ)
    (mesh : A.ε = plan.η j) (margin : A.Margin γ)
    (scale : PrefixBook.Scale (plan.initialRoster j A.ε) l D R Δ A.ε A.θ) :
    Driver m plan j where
  A := A
  launched := by
    obtain ⟨row,init,scene,entries⟩ := z.launch
    rw [mesh] at init
    exact ⟨row,init,scene,entries⟩
  mesh := mesh
  γ := γ
  margin := margin
  D := D
  R := R
  Δ := Δ
  l := l
  read := w.view
  script := h.book z
  scale := scale

theorem Available.prefixErrors (h : w.Available R) (z : Room A plan j D R Δ)
    (mesh : A.ε = plan.η j) (margin : A.Margin γ)
    (scale : PrefixBook.Scale (plan.initialRoster j A.ε) l D R Δ A.ε A.θ)
    (e : (h.driver z mesh margin scale).End) : e.PrefixErrors := by
  intro n t x F p _
  have ok := (h.ledger z).safe scale p.forget
  exact errors p.forget z.init z.domain ok

theorem Available.complete (h : w.Available R) (z : Room A plan j D R Δ)
    (mesh : A.ε = plan.η j) (margin : A.Margin γ)
    (scale : PrefixBook.Scale (plan.initialRoster j A.ε) l D R Δ A.ε A.θ) :
    ∃ d : Driver m plan j, d.A = A ∧ d.read = w.view ∧
      d.endState.PrefixErrors ∧
      d.endState.tracks.diagram.Layout d.endState.data.size ∧
      d.endState.data.log.length ≤ l.allEvents (Finiteness.frontBound l D Δ A.θ) := by
  let d := h.driver z mesh margin scale
  exact ⟨d,rfl,rfl,h.prefixErrors z mesh margin scale _,d.endState.tracks.layout,
    (Clock.invariant d.endState.history.forget).1.trans_le d.endState.count⟩

end Allowance
end Cycle

end PeriodicEuler
end
end
