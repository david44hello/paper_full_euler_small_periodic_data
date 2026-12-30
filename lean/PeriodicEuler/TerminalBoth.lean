-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TerminalSurvey
public import PeriodicEuler.PoolReflect
public import PeriodicEuler.PoolSuffix

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open AssignedStrips (terminals mem_terminals TerminalApart initialSection)
open UnitRuns.Full.EndPoint (columnPiece columnPiece_apart columnPiece_short columnPiece_length)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (w : Bool)

/-- A terminal is determined by the time and oriented center of its pool point. -/
theorem terminal_embedding :
    Function.Injective (fun P : ↥(terminals (q.charts w)) => q.poolPoint w P.val) := by
  have bound (P : ↥(terminals (q.charts w))) : P.val.level ≤ q.grid.size := by
    obtain ⟨f, hf⟩ := (mem_terminals.mp P.property).1
    rw [← hf]
    exact (q.segment_level w f).le
  intro P Q h
  apply Subtype.ext
  refine AssignedStrips.Point.ext (q.date_strictAntiOn.injOn (bound P) (bound Q) ?_) ?_
  · exact congrArg Compete.End.a h
  · exact (q.poolPoint_center w P.val).symm.trans
      ((congrArg (fun E : Compete.End => E.center w) h).trans (q.poolPoint_center w Q.val))

/-- Reflect the launch cuts and their joint allocation together, keeping
the family, widths and individual initial readings fixed. -/
theorem terminalBoth
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (short : m.J * b < 1 / 2) {ι : Type} (v : Dense.Run ι) (J : Finset ι)
    (label : ι → ↥(terminals (q.charts w))) (inj : InjOn label (J : Set ι))
    (apart : TerminalApart (J.image label))
    (width : ∀ i ∈ J, v.D i = q.pointWidth w (label i).val)
    (initial : ∀ i ∈ J, v.V i =
      ∑ f ∈ initialSection (q.charts w) (label i).val, |q.strength w f|)
    (eq : v.ε = p.η j) (flip : Bool) :
    Nonempty (LongBudget.Sections v
      (eq.symm ▸ WindowAssembly.sample flip p (p.meshFans j) : LongBudget.Sample v.ε) J) := by
  let g := q.terminalSections w start short v J label inj apart width initial eq
  cases flip
  · exact ⟨g⟩
  have reflect {ε : ℝ} (h : ε = p.η j) :
      (h.symm ▸ WindowAssembly.sample true p (p.meshFans j) : LongBudget.Sample ε) =
      (h.symm ▸ WindowAssembly.sample false p (p.meshFans j) : LongBudget.Sample ε).reflected := by
    subst ε
    rfl
  rw [reflect eq]
  have hs (i : ι) : FiniteStrips.Short (g.cut i) :=
    q.terminalSections_short w start short v J label inj apart width initial eq i
  obtain ⟨a, ha⟩ := LongBudget.Initial.reflect_all
    (eq.symm ▸ WindowAssembly.sample false p (p.meshFans j) : LongBudget.Sample v.ε)
    g.f g.initial (fun i _ => hs i)
  refine ⟨⟨g.f, fun i => columnPiece false true (g.cut i), ?_, a, ?_,
    fun i hi => (g.read i hi).trans (ha i).symm⟩⟩
  · intro i hi k hk ne
    exact columnPiece_apart false true (g.apart hi hk ne)
  intro i hi
  refine le_trans ?_ (g.width i hi)
  rw [LongBudget.arc_length, LongBudget.right_eq (columnPiece_short false true (hs i)),
    columnPiece_length, LongBudget.arc_length, LongBudget.right_eq (hs i)]

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
