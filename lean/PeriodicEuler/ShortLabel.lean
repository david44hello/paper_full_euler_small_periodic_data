-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolWidth
public import PeriodicEuler.PoolBatch
public import PeriodicEuler.PoolMass
public import PeriodicEuler.ColumnBare
public import PeriodicEuler.TerminalSurvey
public import PeriodicEuler.WallSurvey
public import PeriodicEuler.WallSections

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice SelectedFrames
set_option autoImplicit false
namespace UnitRuns.Full
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ}
    {h : Full s U t b k} {ready : (plan s).ShortReady B b k}

/-- Intervals are indexed on the whole line so that their labelling is
injective even on the empty interval. A point or passage remembers the
physical division on which it is observed. -/
inductive ShortLabel (h : Full s U t b k) (ready : (plan s).ShortReady B b k) (n : ℕ) where
  | interval (o : h.Observation ready n) (w : Bool) (I : Decay.Piece)
  | competitor (o : h.Observation ready n) (w : Bool) (E : Compete.End) (valid : o.frame.Valid w E)

namespace ShortLabel
open Cycle.Driver.End
variable (h : Full s U t b k) (ready : (plan s).ShortReady B b k) (n : ℕ)

local notation "T" => h.ShortLabel ready n

def scale := (plan s).scale ready.threshold ready.dense (h.accuracy n)

structure Entry (r : Dense.Scale) where
  d : ℝ
  D : ℝ
  V : ℝ
  S : ℝ
  nonneg : 0 ≤ D
  bound : D ≤ r.L * (d + r.c₀ / r.B * (V + S + r.ε))

/-- Unused interval indices are assigned zero data. They do not occur
among the observation labels or as competing ends. -/
def unused (r : Dense.Scale) : Entry r :=
  ⟨0,0,0,0,le_rfl,by
    have := r.hL
    have := r.hc
    have := r.hB
    have := r.he
    positivity⟩

def entry (i : T) : Entry (scale h ready n) := by
  cases i with
  | interval o w I =>
    exact if hi : FiniteStrips.Short I ∧ FiniteStrips.Ends (h.offFronts o.e w) I then
        let test := o.p.column_short_width w hi.1 hi.2 ready o.near
        ⟨I.2-I.1, o.p.stripWidth w I, o.p.initialAmount w I, o.p.stripSource w I, test.1, test.2⟩
      else unused _
  | competitor o w E ok =>
      exact ⟨E.b-E.a, o.frame.width w E, o.frame.initial w E, o.frame.source w E,
        o.frame.width_nonneg w ok, o.short w ok⟩

/-- First fix every reading and prove each individual width estimate.
The disjointness and the linear mass bound are supplied below. -/
def readings : Dense.Run T := Dense.Run.temporary (scale h ready n)
  (fun i => (entry h ready n i).d) (fun i => (entry h ready n i).D)
  (fun i => (entry h ready n i).V) (fun i => (entry h ready n i).S)
  (fun i => (entry h ready n i).nonneg) (fun i => (entry h ready n i).bound)

local notation "V" => readings h ready n

/-- All comparisons read a single physical prefix. The initial packets
of the same family can be read on either signed mesh. -/
def Joint (J : Finset T) : Prop :=
  (∃ o : h.Observation ready n, Nonempty (SourceSplit.Survey (h.scene n) o.frame.n
    s.chart.cMin V J)) ∧
  ∀ flip, Nonempty (LongBudget.Sections V (launchSample h n flip rfl) J)

theorem observed : Nonempty (h.Observation ready n) := by
  have span := (plan s).time ready.threshold
  let z := (h.driver n).endState
  have inf := Ioo_infinite (lt_add_of_pos_right t span.1)
  obtain ⟨e,near,away⟩ := (inf.frequently_cofinite.and_eventually
    (show ∀ᶠ x in cofinite, x ∉ z.ticketTimes.image (t+·) from
      eventually_cofinite.mpr (by simp only [not_not]; exact (z.ticketTimes.image (t+·)).finite_toSet))).exists
  have ord : z.OrdinaryTime (e-t) := by
    refine ⟨⟨sub_pos.mpr near.1,sub_lt_iff_lt_add'.mpr
      (near.2.trans_le (add_le_add_right span.2.1 t))⟩,?_⟩
    exact fun ht => away (Finset.mem_image.mpr ⟨_,ht,add_sub_cancel _ _⟩)
  exact ⟨e,⟨ord,h.division n (Ioo_subset_Ioc_self ord.1)⟩,near⟩

theorem empty : Joint h ready n ∅ := by
  obtain ⟨o⟩ := observed h ready n
  exact ⟨⟨o,⟨o.p.division.emptyTerminalSurvey t o.p.ordinary true (V) s.chart.cMin⟩⟩,
    fun flip => ⟨LongBudget.Sections.empty _ _ flip⟩⟩

theorem linear : ∃ A : ℝ, ∀ J, Joint h ready n J →
    ∑ j ∈ J, ((V).V j + (V).S j) ≤ A := by
  obtain ⟨A,cap⟩ := h.pool_mass_cap n (V) rfl
  refine ⟨A,?_⟩
  rintro J ⟨⟨o,survey⟩,sections⟩
  exact cap J (sections false)
    ⟨o.frame.n,o.count.le.trans (Nat.le_of_lt_succ ((h.run n).stage o.e).isLt),survey⟩

def run : Dense.Run T :=
  (V).redistribute (Joint h ready n) (empty h ready n) (linear h ready n)

theorem allocate (flip : Bool) : h.Allocated n (run h ready n) rfl flip := by
  intro I hi
  have joint : Joint h ready n I := hi.1
  obtain ⟨g⟩ := joint.2 flip
  exact (g.reuse (Joint h ready n) (empty h ready n) (linear h ready n)).restrict
    (Finset.filter_subset _ _)

end ShortLabel
end UnitRuns.Full

end PeriodicEuler
end
end
