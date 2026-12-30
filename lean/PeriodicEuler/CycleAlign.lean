-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleMass
public import PeriodicEuler.CycleTransit

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Localize

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {x y : Memory} {i n : ℕ} {F H : Scene ℕ} {s t a Δ : ℝ} {v : Speed}

namespace Reel

/-- Keep the cuts of the longer history, including their choices of cyclic order. -/
def restrict (r : Reel A y) (sub : x.log <+: y.log) : Reel A x where
  tape := ⟨fun e he => r.tape.valid e (sub.subset he), r.tape.order.sublist sub.sublist⟩
  cut i hi :=
    let steps := sub.filter Ticket.physical
    have eq : x.atStep i hi = y.atStep i (hi.trans_le steps.length_le) := steps.getElem hi
    eq.symm ▸ r.cut i (hi.trans_le steps.length_le)

private theorem outputs_cast {e f : Ticket} (eq : e = f) (c : Ticket.Cut A f) :
    c.outputs = (eq.symm ▸ c : Ticket.Cut A e).outputs := by
  subst f
  rfl

/-- All stages through the end of the prefix agree, including the initial sample. -/
theorem restrict_stages (r : Reel A y) (sub : x.log <+: y.log)
    (init : Family → List Crossings.Front) (hi : i ≤ x.size) :
    r.stages init i = (r.restrict sub).stages init i := by
  cases i with
  | zero => rfl
  | succ i =>
    have hx : i < x.size := hi
    have hy : i < y.size := hx.trans_le (sub.filter Ticket.physical).length_le
    rw [stages, dite_eq_left hy, stages, dite_eq_left hx]
    exact outputs_cast ((sub.filter Ticket.physical).getElem hx) (r.cut i hy)

end Reel

variable {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}
    {z : d.End}

namespace Driver.End

theorem Lands.prefix (land : z.Lands x H t) : x.log <+: z.data.log := by
  rcases land with ⟨e, l, split, _⟩ | ⟨eq, _⟩
  · exact ⟨e :: l, split.symm⟩
  · rw [eq]

/-- A landing bounds even the next physical ticket after a mixed crossing. -/
theorem Lands.time_le (land : z.Lands x H t) (hi : i < z.data.size) (le : x.size ≤ i) :
    t ≤ (z.data.atStep i hi).time := by
  rcases land with ⟨e, l, split, time, _⟩ | ⟨eq, _⟩
  · have ord := z.history.history.order
    rw [split, List.pairwise_append, List.pairwise_cons] at ord
    have future (f : Ticket) (hf : f ∈ (e :: l).filter Ticket.physical) : t ≤ f.time := by
      rw [← time]
      rcases List.mem_cons.mp (List.mem_filter.mp hf).1 with rfl | mem
      · exact le_rfl
      exact (ord.2.1.1 f mem).1
    have steps : Ticket.steps z.data = Ticket.steps x ++ (e :: l).filter Ticket.physical := by
      rw [Ticket.steps, split, List.filter_append]
      rfl
    simp only [Memory.atStep, List.get_eq_getElem, steps, List.getElem_append_right le]
    exact future _ (List.getElem_mem _)
  · rw [eq] at hi
    exact (not_lt_of_ge le hi).elim

namespace Tracks
variable (h : z.Tracks)

theorem stage_prefix (sub : x.log <+: z.data.log) :
    h.diagram.stage x.size =
      (z.reel.restrict sub).stages (plan.initialStage j (plan.η j)) x.size := by
  change z.reel.stages (plan.initialStage j d.A.ε) x.size = _
  rw [d.mesh]
  exact z.reel.restrict_stages sub _ le_rfl

private theorem observed_iff (hi : i < z.data.size) :
    i < (h.diagram.observe z.data.size s (s + (t+a))).val ↔
      (z.data.atStep i hi).time ≤ t+a := by
  have time : h.diagram.time (i+1) = (z.data.atStep i hi).time := z.reel.tape.time hi
  rw [h.layout.observe _ _ hi, time, add_le_add_iff_left]

private theorem le_observe (p : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log)
    (ha : 0 ≤ a) (s : ℝ) :
    x.size ≤ (h.diagram.observe z.data.size s (s + (t+a))).val := by
  apply le_of_not_gt
  intro lt
  have steps := sub.filter Ticket.physical
  have past := p.history.past _ (List.mem_filter.mp (List.getElem_mem lt)).1
  have seen := (h.observed_iff (s := s) (t := t) (a := a) (lt.trans_le steps.length_le)).2
  refine lt_irrefl _ (seen ?_)
  exact (congrArg Ticket.time (steps.getElem lt)).symm.trans_le (past.trans (le_add_of_nonneg_right ha))

/-- The observer counts exactly the physical edits in the departing prefix. -/
theorem observe_flight (p : d.A.Chosen d.γ n t x F ∅) (land : z.Lands x H (t+Δ))
    (pos : 0 < a) (lt : a < Δ) (s : ℝ) :
    (h.diagram.observe z.data.size s (s + (t+a))).val = x.size := by
  refine le_antisymm (le_of_not_gt fun more => ?_) (h.le_observe p land.prefix pos.le s)
  have hi := more.trans_le (Nat.le_of_lt_succ (h.diagram.observe z.data.size s (s + (t+a))).isLt)
  have seen := (h.observed_iff hi).mp more
  exact (add_lt_add_right lt t).not_ge ((land.time_le hi le_rfl).trans seen)

/-- The final clear flight may be observed at its right endpoint as well. -/
theorem observe_terminal (ha : 0 ≤ a) (s : ℝ) :
    (h.diagram.observe z.data.size s (s + (z.stop+a))).val = z.data.size :=
  le_antisymm (Nat.le_of_lt_succ (Fin.isLt _)) (h.le_observe z.history List.prefix_rfl ha s)

variable {L : LineSolver G base} {U : Flow} {b : State}

/-- Read the moving row directly against the completed diagram. -/
theorem gapData (p : d.A.Chosen d.γ n t x F ∅)
    (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
    (pos : 0 < a) (lt : a < Δ) (clear : (F.withSpeeds v).Clear a)
    (land : z.Lands x ((F.withSpeeds v).move Δ) (t+Δ))
    (errors : ErrorMap F x.entries (d.read.book x))
    (profile : U (s + (t+a)) = gapFlow (F.withSpeeds v) x.entries b a)
    (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (h.diagram.runAt z.data.size s U)
      (s + (t+a)) (gapRow models R ((F.withSpeeds v).move a) x.entries) :=
  d.gapData p.forget (z.reel.restrict land.prefix) (h.observe_flight p land pos lt s)
    (h.stage_prefix land.prefix) errors tune pos clear profile models R

theorem gapData_terminal
    (tune : SafeAdjustment G d.A.c d.γ d.A.ε z.last z.data.entries v)
    (pos : 0 < a) (clear : (z.last.withSpeeds v).Clear a)
    (errors : ErrorMap z.last z.data.entries (d.read.book z.data))
    (profile : U (s + (z.stop+a)) = gapFlow (z.last.withSpeeds v) z.data.entries b a)
    (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (h.diagram.runAt z.data.size s U)
      (s + (z.stop+a)) (gapRow models R ((z.last.withSpeeds v).move a) z.data.entries) :=
  d.gapData z.history.forget z.reel (h.observe_terminal pos.le s)
    (by change z.reel.stages (plan.initialStage j d.A.ε) z.data.size = _; rw [d.mesh])
    errors tune pos clear profile models R

end Tracks
end Driver.End
end Cycle
end PeriodicEuler
end
end
