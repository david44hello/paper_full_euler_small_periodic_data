-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleErrors
public import PeriodicEuler.CycleQueue
public import PeriodicEuler.CycleMarked

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Ticket

variable {G : Gas} {base : State} {m : GasSolver G base}
  {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ}
  {A : Clock m} {x y : Memory} {F : Scene ℕ} {n i : ℕ}
  {D Δ R t : ℝ} {s : Pending}

namespace Allowance
variable (w : Allowance A plan j D Δ)

/-- One marking of the physical paths ending with the given log. -/
structure Marked (x : Memory) where
  n : ℕ
  t : ℝ
  F : Scene ℕ
  s : Pending
  run : A.tracker.Prefix 1 n t x F s
  paths : Marking
  reel : Reel A x
  reading : paths.Reads reel w t

/-- At the first possibly uncontrolled step only these four entries of
the account are read: the two counts, the new product and the error
histories. They can be read directly on the raw physical and mixed
subsequences, even without any admissible path marking. -/
def provisional (A : Clock m) (x : Memory) : Finiteness.Book where
  n := x.size
  m := (mixed x).length
  event i := if hi : i < x.size then
      let e := x.atStep i hi
      ⟨0,0,false,|(e.trace e.pair.1).strength|,|(e.trace e.pair.2).strength|,0,0,0⟩
    else ⟨0,0,false,0,0,0,0,0⟩
  gen _ := 1
  live _ := 0
  spawn _ := 0
  mixed _ := (0,0)
  error := A.err x
  rare := ∅
  fan _ := ⟨0,fun _ => 0,fun _ => 0⟩

def book (x : Memory) : Finiteness.Book :=
  if h : Nonempty (Marked w x) then h.some.reading.book (A.err x) else provisional A x

def view := A.extrema w.book

theorem count (x : Memory) : (w.book x).n = x.size := by unfold book; split <;> rfl

theorem paths (x : Memory) : (w.book x).error = A.err x := by unfold book; split <;> rfl

theorem total (x : Memory) : (w.book x).n + (w.book x).m = x.log.length := by
  unfold book
  split <;> exact Ticket.counts x

theorem raw_error (x : Memory) :
    (w.view.book x).nonphysical = ∑ i ∈ Finset.range x.size, (A.err x i).peak := by
  change (w.book x).nonphysical = _
  rw [Finiteness.Book.nonphysical,w.count,w.paths]

theorem product (hi : i < x.size) (a : FirstStep.Pair A.D A.ε)
    (read : PairRead A (x.atStep i hi) a) : ((w.book x).event i).product = a.product := by
  unfold book
  split
  · rename_i h
    have pair := h.some.reel.tape.pair hi
    have eq : h.some.reading.physical.d.event i = a.choose A.θ :=
      (h.some.reel.tape.event hi).trans (congrArg (fun q : FirstStep.Pair A.D A.ε =>
        q.choose A.θ) (pair.unique read))
    exact Clock.book_product (h := h.some.reading.physical.history)
      (z := h.some.paths.extra x (A.err x)) (n := x.size) eq
  simp only [provisional,dite_eq_left hi,Finiteness.Pair.product,read.left,read.right,
    Entry.strength,BinaryChoice.Meeting.product,abs_mul]

theorem step_count (p : PrefixBook.Replaces A.tracker n x y) :
    (w.view.book y).n + (w.view.book y).m =
      (w.view.book x).n + (w.view.book x).m + 1 := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,rfl,rfl⟩,_⟩ := p
  simp only [view,Clock.extrema,w.total,Memory.append,List.length_append,List.length_singleton]

/-- The sole geometric input needed for reading all prefix books.
It is checked on the actual list of physical and mixed tickets. -/
def Available (R : ℝ) : Prop :=
  ∀ {n t x F s} (p : A.tracker.Prefix 1 n t x F s), A.radius x ≤ R →
    (∑ i ∈ Finset.range x.size, (A.err x i).peak) ≤ 4*A.ε →
      ∃ q : Marking, q.Reads (Clock.record p) w t

namespace Available
variable {w} (h : Available w R)
include h

theorem marking (p : A.tracker.Prefix 1 n t x F s) (safe : w.view.Safe R A.ε x) :
    Nonempty (Marked w x) := by
  have errs := safe.2
  rw [w.raw_error] at errs
  obtain ⟨q,hq⟩ := h p safe.1 errs
  exact ⟨⟨_,_,_,_,p,q,Clock.record p,hq⟩⟩

omit h in
theorem book_eq (r : Nonempty (Marked w x)) :
    w.view.book x = r.some.reading.book (A.err x) :=
  dite_eq_left r

theorem evidence (p : A.tracker.Prefix 1 n t x F s)
    (safe : w.view.Safe R A.ε x) (init : A.NoResidual)
    (domain : R ≤ Mixed.radius A.D A.B) (hd : Δ ≤ 1) :
    PrefixBook.Evidence (plan.initialRoster j A.ε) (w.view.book x) D Δ A.ε A.θ := by
  have stamped := h.marking p safe
  obtain ⟨tr,err⟩ := Clock.safe_errors stamped.some.run init
    (book := w.book) safe domain
  rw [book_eq stamped]
  exact stamped.some.reading.evidence _ stamped.some.run init tr err hd

variable {δ : ℝ}
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
include launch

theorem current (p : A.tracker.Prefix 1 n t x F s) (safe : w.view.Safe R A.ε x) :
    ∃ (a : PathLedger.Physical plan j A.D.p D Δ) (extra : BornTags.Extras),
      a.book extra = w.view.book x ∧ a.log.θ = A.θ ∧ a.log.ε = A.ε ∧
      Clock.Current A w.view x F a := by
  have stamped := h.marking p safe
  let r := stamped.some
  refine ⟨r.reading.physical,r.paths.extra x (A.err x),?_,rfl,rfl,?_⟩
  · rw [book_eq stamped]; rfl
  exact r.reel.current p launch rfl (Clock.inside_radius p)

theorem edit (p : PrefixBook.Replaces A.tracker n x y) (safe : w.view.Safe R A.ε x)
    (init : A.NoResidual) (domain : R ≤ Mixed.radius A.D A.B)
    (coeff : 2 * max m.J m.K ≤ D) :
    PathLedger.LocalState base (w.view.book x) D A.ε (A.radius x) (A.radius y) ∧
    PathLedger.Edit A.D.p (w.view.book x) (w.view.book y) D A.ε A.θ := by
  refine ⟨?_,Clock.edit_step init domain w.birth w.count (fun z _ _ => congrFun (w.paths z) _)
    p safe w.product⟩
  have prev' := p
  obtain ⟨_,_,_,_,_,prev,_⟩ := prev'
  have stamped := h.marking prev safe
  rw [book_eq stamped]
  exact Clock.localState_of_physical stamped.some.reading.physical
    (stamped.some.paths.extra x (A.err x)) p coeff launch rfl rfl stamped.some.reading.events

end Available
end Allowance
end Cycle

end PeriodicEuler
end
end
