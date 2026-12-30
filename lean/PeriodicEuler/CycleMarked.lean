-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleStamps
public import PeriodicEuler.CycleExtra
public import PeriodicEuler.CycleExtrema

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry TransverseGeneration Ticket
open BornTags.History

variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {x : Memory} {F : Scene ℕ} {n i j : ℕ} {t D Δ : ℝ} {s : Pending}
    {u : Profile} {plan : Sampling.Plan m.F u}

/-- Fixed before any of the prefix histories. -/
structure Allowance (A : Clock m) (plan : Sampling.Plan m.F u) (j : ℕ) (D Δ : ℝ) where
  C : ℝ
  α : ℝ
  κ : ℝ
  γ : ℝ
  scale : OneStep.Scale α κ γ
  solver : 44 * A.D.p.L ^ 2 ≤ C
  gain : 64 * C ^ 2 ≤ γ
  sound : (m.F.measurements u).1.total ≤ α
  contacts : (m.F.measurements u).2 ≤ κ
  accuracy : PrefixLink.samplingError plan.W plan.coeff (plan.η j) ≤ α^2 / 2
  size : 2 * α + (2 * κ + α^2) ≤ Δ
  coefficient : 4 * C ^ 2 ≤ D
  speed : C ≤ D
  birth : A.D.u.K ≤ D
  transport : A.B.K * MixedLoad.coeff C ≤ D

/-- The marked paths are the only path array. Different generations
are read by filtering it at the same spacetime site. -/
structure Marking where
  row : ℕ → List (ℕ × Crossings.Track)
  family : ℕ → Family
  parents : ℕ → ℕ × ℕ
  partner : ℕ → ℕ

namespace Marking
variable (q : Marking)

def paths (i : ℕ) (k : Family) :=
  ((q.row i).filter (fun z => decide (q.family z.1 = k))).map Prod.snd

def diagram (r : Reel A x) (plan : Sampling.Plan m.F u) (j : ℕ) :=
  r.d (plan.initialStage j A.ε) q.paths

def extra (x : Memory) (error : ℕ → Finiteness.Path) : BornTags.Extras where
  m := (mixed x).length
  mixed i := (if hi : i < (mixed x).length then mixedTag x (mixed x)[i] else 0, q.partner i)
  error := error
  rare := ∅
  fan _ := ⟨0,fun _ => 0,fun _ => 0⟩

variable (r : Reel A x) (w : Allowance A plan j D Δ)

/-- Only incidences at the true cuts, and individual motions, are
required. In particular there is no choice of a separate event list,
output roster, solver log or book of mixed visits. -/
structure Reads (t : ℝ) : Prop where
  fits : r.Fits (plan.initialStage j A.ε) q.paths
  first : signedRow (q.row 0) = firstRow (q.diagram r plan j)
  sites : (sequential (q.diagram r plan j) A.ε (fun i => signedRow (q.row i))
    q.parents).Sites q.row x.size
  move : ∀ i < x.size, 0 < (q.diagram r plan j).dt i →
    ∃ v > 0, (q.diagram r plan j).Motion v w.C i
  speed : ∃ v > 0, ∀ i ≤ x.size, ∀ z ∈ q.row i,
    Crossings.Relative v w.C (TurnCount.span (q.diagram r plan j) x.size t i)
      (fun a => z.2.x a - A.c * a)
  mixedRow : ∀ i, ∀ hi : i < (mixed x).length,
    let e := (mixed x)[i]
    let p := stamp x (q.diagram r plan j) i
    ∃ f, (q.partner i,f) ∈ q.row p.row ∧
      e.before.site e.pair.2 0 = Int.fract (f.x p.offset) ∧
      (e.trace e.pair.2).kind = some (q.family (q.partner i), f.σ)

namespace Reads

variable {q r w} (h : q.Reads r w t)

def physical : PathLedger.Physical plan j A.D.p D Δ where
  d := q.diagram r plan j
  n := x.size
  log := h.fits.log
  layout := h.fits.layout
  start := rfl
  row := q.row
  parents := q.parents
  family := q.family
  first := h.first
  sites := h.sites
  paths _ _ _ := rfl
  C := w.C
  α := w.α
  κ := w.κ
  γ := w.γ
  scale := w.scale
  solver := w.solver
  gain := w.gain
  sound := w.sound
  contacts := w.contacts
  accuracy := w.accuracy
  size := w.size
  coefficient := w.coefficient
  move := h.move

variable (error : ℕ → Finiteness.Path)
def book := h.physical.book (q.extra x error)

theorem tags (hi : i < (mixed x).length) :
    ((h.book error).mixed i).1 = mixedTag x (mixed x)[i] :=
  dite_eq_left hi

theorem events (i : ℕ) (hi : i < (steps x).length) :
    ∃ pair, Ticket.PairRead A (steps x)[i] pair ∧ h.physical.d.event i = pair.choose A.θ :=
  ⟨_,r.tape.pair hi,r.tape.event hi⟩

variable (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (tr : ExtraTraces A x F) (err : ∀ i < x.size, error i = tr.error i)

local notation "M" => h.physical.marks (q.extra x error)
local notation "b" => h.book error

theorem partner (i : ℕ) (hi : i < (mixed x).length) :
    let e := (mixed x)[i]
    let a := stamp x h.physical.d i
    ∃ f, (((b).mixed i).2,f) ∈ (M).row a.row ∧
      e.before.site e.pair.2 0 = Int.fract (f.x a.offset) ∧
      (e.trace e.pair.2).kind = some ((M).family ((b).mixed i).2, f.σ) := by
  rw [PathLedger.Physical.marks_row,PathLedger.Physical.marks_family]
  exact h.mixedRow i hi

include p init err in
theorem read : Nonempty (PathLedger.MixedRead h.physical (q.extra x error)) := by
  obtain ⟨v,hv,motion⟩ := h.speed
  have marks := h.physical.marks_row (q.extra x error)
  have tags := fun i (hi : i < (mixed x).length) => h.tags error hi
  have mix : TurnCount.Mixed h.physical.d b M (stamp x h.physical.d) t A.c v w.C := by
    refine Clock.mixed_stamps (st := r.stages (plan.initialStage j A.ε)) (tr := q.paths)
      p init rfl tags rfl ?_ ?_
    · intro i hi
      obtain ⟨f,mem,pos,_⟩ := h.partner error i hi
      exact ⟨f,mem,pos⟩
    rw [marks]
    exact motion
  refine ⟨⟨A.B,stamp x h.physical.d,t,A.c,v,w.C,mix,hv,by linarith [w.solver,sq_nonneg A.D.p.L],
    w.speed,Clock.mixed_horizon (st := r.stages (plan.initialStage j A.ε)) (tr := q.paths)
      p (i := x.size) le_rfl,w.birth,w.transport,fun i _ => tr.trace i,?_,err,
    tr.left p,tr.right p⟩⟩
  intro i hi
  have hi' : i < x.size := hi
  refine Clock.mixedVisits (st := r.stages (plan.initialStage j A.ε)) (tr := q.paths)
    p init rfl tags (tr.index i) (tr.valid hi') ?_ ?_ (tr.once hi')
  · intro k hk
    exact (h.tags error (tr.valid hi' k hk)).trans (tr.birth hi' k hk)
  intro k hk
  let a := tr.index i k
  have ha : a < (mixed x).length := tr.valid hi' k hk
  obtain ⟨f,hf,_,wave⟩ := h.partner error a ha
  have nodup : (((M).row (stamp x h.physical.d a).row).map Prod.fst).Nodup := by
    have bound := mix.row a ha
    rw [marks]
    have unique := h.physical.updates.nodup bound
    simpa only [PathLedger.Physical.history,sequential,signedRow,Multiset.map_coe,
      List.map_map,Multiset.coe_nodup,Function.comp_def] using unique
  have ex : ∃ f, (((b).mixed a).2,f) ∈ (M).row (stamp x h.physical.d a).row := ⟨f,hf⟩
  have eq : TurnCount.track M ((b).mixed a).2 (stamp x h.physical.d a).row = f := by
    rw [TurnCount.track,dite_eq_left ex]
    exact congrArg Prod.snd (List.inj_on_of_nodup_map nodup ex.choose_spec hf rfl)
  have waveEq := Option.some.inj ((tr.wave hi' k hk).symm.trans wave)
  exact waveEq.trans (congrArg (fun u : Crossings.Track => ((M).family ((b).mixed a).2,u.σ)) eq.symm)

include p init err in
theorem evidence (hd : Δ ≤ 1) :
    PrefixBook.Evidence (plan.initialRoster j A.ε) b D Δ A.ε A.θ := by
  obtain ⟨mread⟩ := h.read error p init tr err
  exact mread.evidence hd (by simp [PathLedger.Physical.Fans,extra])

end Reads
end Marking
end Cycle

end PeriodicEuler
end
end
