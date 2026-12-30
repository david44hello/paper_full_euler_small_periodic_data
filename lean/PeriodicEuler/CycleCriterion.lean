-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleAverage
public import PeriodicEuler.CycleSupply
public import PeriodicEuler.CycleErrorMono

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
  {D Δ R t δ : ℝ} {s : Pending}

namespace Allowance
variable {w : Allowance A plan j D Δ}

theorem earlier (p : A.tracker.Prefix 1 n t x F s) (sub : y.log <+: x.log)
    (safe : w.view.Safe R A.ε x) :
    w.view.Safe R A.ε y ∧ (w.book y).nonphysical ≤ (w.book x).nonphysical := by
  have le : (w.view.book y).nonphysical ≤ (w.view.book x).nonphysical := by
    rw [raw_error,raw_error]
    exact Clock.err_mono p sub
  exact ⟨⟨(Clock.radius_mono sub.subset).trans safe.1,le.trans safe.2⟩,le⟩

theorem errors (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (domain : R ≤ Mixed.radius A.D A.B) (safe : w.view.Safe R A.ε x) :
    Nonempty (ErrorMap F x.entries (w.view.book x)) := by
  obtain ⟨r,paths⟩ := Clock.safe_errors (book := w.book) p init safe domain
  exact ⟨r.errorMap p init _ (w.count x) (fun k hk => (congrFun (w.paths x) k).trans
    (paths k hk))⟩

/-- The enlarged chart coefficient absorbs one unit of mean drift and
the full variation on a time slice. The mesh may be as large as one. -/
structure Room (A : Clock m) (plan : Sampling.Plan m.F u) (j : ℕ) (D R Δ : ℝ) : Prop where
  launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε A.D.radius l ∧
    A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l
  initial : A.radius A.tracker.data ≤ R/4
  domain : R ≤ Mixed.radius A.D A.B
  small : Finiteness.Smallness D Δ
  mesh : A.ε ≤ 1
  cost : (A.c+2) * max m.J m.K ≤ D

namespace Room
variable (z : Room A plan j D R Δ)
include z

theorem init : A.NoResidual := by
  obtain ⟨_,_,_,entries⟩ := z.launch
  exact Clock.noResidual entries

theorem twice : 2 * max m.J m.K ≤ D :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    ((zero_le_one.trans m.one).trans A.upper))
      ((zero_le_one.trans m.one).trans (le_max_left m.J m.K))).trans z.cost

theorem cap : A.c + A.ε + 1 ≤ D := by
  have h := m.one.trans (le_max_left m.J m.K)
  have nn := m.one.trans A.upper
  exact (show A.c + A.ε + 1 ≤ A.c + 2 by linarith only [z.mesh]).trans
    ((le_mul_of_one_le_right (by linarith only [nn]) h).trans z.cost)

end Room

namespace Available

variable (h : w.Available R) (z : Room A plan j D R Δ)
include h z

theorem mass (p : A.tracker.Prefix 1 n t x F s) (safe : w.view.Safe R A.ε x) :
    UnitInteractions.mass (signedRoster F x.entries) ≤ Δ := by
  let q := (h.marking p safe).some
  let a := q.reading.physical
  rw [← (Clock.prefix_signed_path p).last,← Clock.average_rows a p z.launch rfl rfl
    q.reading.events (Ticket.steps x).length le_rfl]
  exact a.mass le_rfl

theorem line (p : A.tracker.Prefix 1 n t x F s) (safe : w.view.Safe R A.ε x) :
    A.radius x ≤ A.radius A.tracker.data + D * Δ + D * (w.view.book x).nonphysical := by
  let q := (h.marking p safe).some
  have cost : (A.c+A.ε+1) * max m.J m.K ≤ D :=
    (mul_le_mul_of_nonneg_right (by linarith only [z.mesh] : A.c+A.ε+1 ≤ A.c+2)
      ((zero_le_one.trans m.one).trans (le_max_left m.J m.K))).trans z.cost
  exact Clock.radius_of_average q.reading.physical p safe.1 z.domain cost z.launch
    rfl rfl q.reading.events (w.book x) (w.count x) (w.paths x)

theorem change (p : PrefixBook.Replaces A.tracker n x y)
    (safe : w.view.Safe R A.ε x) :
    A.radius y ≤ A.radius x + D*(Δ+A.ε) ∧
      PrefixBook.ErrorEdit (w.book x) (w.book y) D A.θ := by
  obtain ⟨inc,edit⟩ := h.edit z.launch p safe z.init z.domain z.twice
  refine ⟨?_,edit.error⟩
  obtain ⟨_,_,_,_,_,prev,_⟩ := p
  have stamped := h.marking prev safe
  let a := stamped.some.reading.physical
  have total := a.total (stamped.some.paths.extra x (A.err x)) (i := a.n) le_rfl
  have nn := zero_le_one.trans z.small.one
  have step := mul_nonneg nn (add_nonneg z.small.nonneg A.pos.le)
  by_contra! lt
  rcases inc _ lt with old | ⟨U,W,b,hu,hw,sub,jump⟩
  · linarith only [old,step]
  rw [book_eq stamped] at sub
  obtain ⟨rest,eq⟩ := Multiset.le_iff_exists_add.mp sub
  change (stamped.some.reading.book (A.err x)).live
    (stamped.some.reading.book (A.err x)).n = b + rest at eq
  change UnitInteractions.mass (Finiteness.Roster.values
    ((stamped.some.reading.book (A.err x)).live (stamped.some.reading.book (A.err x)).n)) ≤ Δ at total
  rw [eq,LocalGeneration.values_add,UnitInteractions.mass_add] at total
  have cap := (le_add_of_nonneg_right (UnitInteractions.mass_nonneg _)).trans total
  have le := jump.trans (mul_le_mul_of_nonneg_left (add_le_add cap le_rfl) nn)
  rw [dist_comm U W] at le
  linarith only [hu,hw,le,dist_triangle W U base]

theorem ledger :
    PrefixBook.Ledger A.tracker w.view (plan.initialRoster j A.ε) D R Δ A.ε A.θ where
  empty := w.total A.tracker.data
  initial := z.initial
  prefixData p safe := ⟨h.evidence p safe z.init z.domain z.small.le_one,h.line z p safe⟩
  step step := ⟨w.step_count step,h.change z step⟩

end Available
end Allowance
end Cycle

end PeriodicEuler
end
end
