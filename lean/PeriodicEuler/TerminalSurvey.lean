-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PointBand
public import PeriodicEuler.TerminalSections
public import PeriodicEuler.IntervalSurvey

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
set_option autoImplicit false

/-- Change the width index while keeping both edge functions and the clock. -/
def SourceSplit.Band.withWidth {c D E : ℝ} (B : SourceSplit.Band c D) (h : E = D) :
    SourceSplit.Band c E where
  w := B.w
  stop := B.stop
  L := B.L
  R := B.R
  advance := B.advance
  width t ht := (B.width t ht).trans_eq h.symm
  limits := B.limits

namespace Cycle.Driver.End.Division
open AssignedStrips (terminals TerminalApart initialSection initialPiece initialNodePiece)
open SourceSplit (Band Survey)

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (r : ℝ) (hb : z.OrdinaryTime b) (w : Bool)
    {L : Localize.LineSolver G base} {fans : LineModels L} {s : SoundChoice m fans}
    (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (short : m.J * b < 1 / 2) (chosen : UnitRuns.Chosen s d)
    {ι : Type} (v : Dense.Run ι) (J : Finset ι)
    (label : ι → ↥(terminals (q.charts w))) (inj : InjOn label (J : Set ι))
    (apart : TerminalApart (J.image label))
    (width : ∀ i ∈ J, v.D i = q.pointWidth w (label i).val)
    (source : ∀ i ∈ J, v.S i =
      (q.portion r hb w (label i).val).source ((z.physicalRun r).stage (r+b)).val)

/-- A terminal family on the physical prefix. The labels only have to be
distinct on the selected indices, and only those bands are active. -/
def terminalSurvey : Survey z.drawing ((z.physicalRun r).stage (r+b)).val s.chart.cMin v J where
  r := q.charges r hb w
  time _ _ := rfl
  edit i hi := q.charge_matches r hb w ⟨i, hi⟩
  P i := q.portion r hb w (label i).val
  source := source
  cuts x _ := by
    intro i hi k hk ne
    exact q.portion_disjoint r hb w (J.image label) apart x
      (Finset.mem_image_of_mem label hi) (Finset.mem_image_of_mem label hk)
      (fun eq => ne (inj hi hk eq))
  band i := if hi : i ∈ J then
      (q.pointBand w start short chosen (label i).val).withWidth (width i hi)
    else Band.inactive w s.chart.cMin (v.D i)
  apart t := by
    intro i hi k hk ne
    change i ∈ J at hi
    change k ∈ J at hk
    simp only [Function.onFun, dite_eq_left hi, dite_eq_left hk]
    exact q.pointBand_disjoint w start short chosen (P := label i) (Q := label k)
      (apart.disjoint (Finset.mem_image_of_mem label hi) (Finset.mem_image_of_mem label hk)
        (fun eq => ne (inj hi hk eq))) t
  incident i hi x hx cut _ := by
    rw [dite_eq_left hi]
    exact q.pointBand_incident w start short chosen r hb (label i) x hx cut

theorem terminalSurvey_portion (i : ι) :
    (q.terminalSurvey r hb w start short chosen v J label inj apart width source).P i =
      q.portion r hb w (label i).val := rfl

theorem terminalSurvey_band {i : ι} (hi : i ∈ J) :
    (q.terminalSurvey r hb w start short chosen v J label inj apart width source).band i =
      (q.pointBand w start short chosen (label i).val).withWidth (width i hi) :=
  dite_eq_left hi

theorem terminalSurvey_inactive {i : ι} (hi : i ∉ J) :
    (q.terminalSurvey r hb w start short chosen v J label inj apart width source).band i =
      Band.inactive w s.chart.cMin (v.D i) :=
  dite_eq_right hi

/-- The empty family needs no map into the set of terminals. -/
def emptyTerminalSurvey (c : ℝ) :
    Survey z.drawing ((z.physicalRun r).stage (r+b)).val c v ∅ where
  r := q.charges r hb w
  time _ _ := rfl
  edit i hi := q.charge_matches r hb w ⟨i, hi⟩
  P _ := ⟨0, 0, fun _ _ => none⟩
  source i hi := (Finset.notMem_empty i hi).elim
  cuts _ _ := by intro i hi; exact (Finset.notMem_empty i hi).elim
  band i := Band.inactive w c (v.D i)
  apart _ := by intro i hi; exact (Finset.notMem_empty i hi).elim
  incident i hi := (Finset.notMem_empty i hi).elim

include start short in
/-- The bottom chart is at physical time zero. Reflection of the initial
piece preserves its length, including when its two cuts coincide. -/
theorem terminalInitial_length (P : ↥(terminals (q.charts w))) :
    (LongBudget.interiorArc (initialNodePiece w P)).length = q.pointGap w P.val 0 := by
  have lev : P.val.level ≤ q.grid.size := by
    obtain ⟨f, hf⟩ := (AssignedStrips.mem_terminals.mp P.property).1
    rw [← hf]
    exact (q.segment_level w f).le
  have zero : q.date q.grid.size = 0 := by rw [date, Nat.sub_self, q.grid.first]
  rw [AssignedStrips.initialNodePiece_length]
  simp only [initialPiece, AssignedStrips.Lift.left, AssignedStrips.Lift.right,
    AssignedStrips.Lift.pos_zero, q.length_charts, pointGap, pointSplit,
    ← zero, q.split_drop_carry w start short lev le_rfl]

/-- Pull back one joint allocation at all mesh nodes. Injectivity on the
selected set suffices for equality of the sums at each node. -/
def terminalAllocation {ε : ℝ} (eq : ε = p.η j) :
    LongBudget.Initial
      ((eq.symm ▸ WindowAssembly.sample false p (p.meshFans j) : LongBudget.Sample ε).packets w)
      J (fun i => initialNodePiece w (label i)) := by
  subst ε
  let a := q.terminalInitial w apart
  refine ⟨fun i => a.take (label i), ?_, ?_⟩
  · intro x hx
    have alloc := a.allocated x hx
    rw [Finset.sum_image inj] at alloc
    exact alloc
  intro i hi
  exact a.location (label i) (Finset.mem_image_of_mem label hi)

theorem terminalAllocation_strength {ε : ℝ} (eq : ε = p.η j) (i : ι) :
    (q.terminalAllocation w J label inj apart eq).strength i =
      ∑ f ∈ initialSection (q.charts w) (label i).val, |q.strength w f| := by
  subst ε
  exact q.terminalInitial_strength w apart (label i)

variable (initial : ∀ i ∈ J, v.V i =
    ∑ f ∈ initialSection (q.charts w) (label i).val, |q.strength w f|)
    (eq : v.ε = p.η j)

/-- The physical launch sections use the widths and initial amounts of
the selected columns. No source reading or eligibility test is needed. -/
def terminalSections : LongBudget.Sections v
    (eq.symm ▸ WindowAssembly.sample false p (p.meshFans j)) J where
  f := w
  cut i := initialNodePiece w (label i)
  apart := by
    intro i hi k hk ne
    exact apart.nodePairwise w (Finset.mem_image_of_mem label hi)
      (Finset.mem_image_of_mem label hk) (fun e => ne (inj hi hk e))
  initial := q.terminalAllocation w J label inj apart eq
  width i hi := by
    rw [width i hi, q.terminalInitial_length w start short]
    exact q.pointGap_le w _ (left_mem_Icc.mpr (q.point_date_mem _).1)
  read i hi := (initial i hi).trans (q.terminalAllocation_strength w J label inj apart eq i).symm

include start short inj apart width initial in
theorem terminalSections_nonempty :
    Nonempty (LongBudget.Sections v (eq.symm ▸ WindowAssembly.sample false p (p.meshFans j)) J) :=
  ⟨q.terminalSections w start short v J label inj apart width initial eq⟩

theorem terminalSections_short (i : ι) :
    FiniteStrips.Short
      ((q.terminalSections w start short v J label inj apart width initial eq).cut i) :=
  AssignedStrips.initialNodePiece_short w (label i)

end Cycle.Driver.End.Division

/-- No choice of a terminal is needed to allocate the empty set. -/
def LongBudget.Sections.empty {ι : Type} (v : Dense.Run ι) (sample : LongBudget.Sample v.ε)
    (w : Bool) : LongBudget.Sections v sample ∅ where
  f := w
  cut _ := (0, 0)
  apart := by intro i hi; exact (Finset.notMem_empty i hi).elim
  initial := {
    take _ _ := 0
    allocated := by simp
    location i hi := (Finset.notMem_empty i hi).elim }
  width i hi := (Finset.notMem_empty i hi).elim
  read i hi := (Finset.notMem_empty i hi).elim

end PeriodicEuler
end
end
