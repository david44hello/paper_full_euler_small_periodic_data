-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleLiftTrace
public import PeriodicEuler.CycleAlign

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Localize RunInput AffineRows FrontConvergence

set_option autoImplicit false

variable {F : Scene ℕ} {w v y : Speed} {p : Pending} {f : Data}
    {l : List ℕ} {a : State}

/-- Count a jump in (0,x] relative to the anchor at zero. The representative
of a seam jump is 1, so both endpoints obey the same formula. -/
private theorem level_at_cut {u q x : ℝ} (site : Int.fract u = Int.fract q)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    level u x = level u 0 + if periodLift (q : Circle) ≤ x then 1 else 0 := by
  let b := periodLift (q : Circle)
  have hb : b ∈ Ioc (0 : ℝ) 1 := periodLift_mem _
  have coe : (b : Circle) = (q : Circle) := AddCircle.coe_equivIoc (a := 0)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at coe
  obtain ⟨n, hn⟩ := coe
  have same : Int.fract b = Int.fract q :=
    Int.fract_eq_fract.mpr ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.mp (same.trans site.symm)
  have below (z : ℝ) (lo : 0 ≤ z) (lt : z < b) : ⌊z-u⌋ = k-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith only [hk, hb.2, lo, lt]
  unfold level
  rw [below 0 le_rfl hb.1]
  split
  next le =>
    have eq : ⌊x-u⌋ = k := Int.floor_eq_iff.mpr (by
      constructor <;> linarith only [hk, hb.1, hx.2, show b ≤ x from le])
    rw [eq, Int.cast_sub, Int.cast_one]
    ring
  next h => rw [below x hx.1 (lt_of_not_ge h), add_zero]

/-- Pointwise zero-time form of `Order.liftTrace_of_motion`. The ordered scan
includes every tied front at x, even if the packet straddles the cut. -/
theorem Order.chainTrace {q : Row} (ord : Order F w p y l) (path : Chain f a l a)
    (r : GapRow F f q) (g : State → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    g (chainProfile y l f a x) = g (chainProfile y l f a 0) +
      EntropyStep.Jump.trace (q.jumps g) x := by
  have pairs := ord.pairs.imp fun e => And.intro e.left e.right
  rw [path.level_sum ord.unique pairs g x, path.level_sum ord.unique pairs g 0,
    ord.labels, r.trace_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have mem : i ∈ l := by rw [← List.mem_toFinset, ord.labels]; exact hi
  have site := ord.site i mem
  rw [Scene.site_zero] at site
  rw [level_at_cut site hx, add_mul]
  split <;> simp

/-- The speeds attached to a row at a single time do not affect its sites. -/
theorem Order.withSpeeds (ord : Order F w p y l) (v : Speed) :
    Order (F.withSpeeds v) w p y l := by
  refine ⟨ord.unique, ord.labels, ?_, ord.pairs⟩
  intro i hi
  simpa only [Scene.site_zero, Scene.withSpeeds] using ord.site i hi

variable {G : Gas} {base : State} {L : LineSolver G base} {c ε : ℝ}

/-- A closed word supplies the entire trace field with no separation
hypothesis on the sites. Speeds can be chosen afresh for this row. -/
theorem StateRow.chainData {run : OneStep.Run} {τ : ℝ} {Ω : Set State}
    (row : StateRow G base c ε F p f) (ord : Order F w p y l) (path : Chain f a l a)
    (models : LineFans L) (R : ℝ) (inside : Inside Ω F f)
    (fit : ∀ i ∈ F.labels, (f i).Fits G c (v i))
    (small : ∀ i ∈ F.labels, |v i - nominal G c f i| ≤ ε)
    (profile : run.profile τ = chainProfile y l f a)
    (sound : ∑ i, ((gapRow models R (F.withSpeeds v) f).front i).sound = run.sound τ)
    (contacts : ∑ i, contact ((gapRow models R (F.withSpeeds v) f).front i) = run.contacts τ)
    (extra : ∑ i, ((gapRow models R (F.withSpeeds v) f).front i).extra ≤ ε) :
    FanReadout.RowData models Ω R c ε run τ (gapRow models R (F.withSpeeds v) f) := by
  refine ⟨?_, ?_, gapRow_lifts models R _ f, sound, contacts, extra, ?_⟩
  · intro i
    let k := F.labels.equivFin.symm i
    exact (f k).gapSource models R (gapLift L (F.x k)) (v k)
      (row.legal _ k.property) (fit _ k.property) (small _ k.property)
  · exact fun i => inside _ (F.labels.equivFin.symm i).property
  · rw [profile]
    exact (ord.withSpeeds v).chainTrace path (gapLabels models R _ f)

variable {m : GasSolver G base} {u : Profile} {plan : Sampling.Plan m.F u} {j n : ℕ}
    {x : Memory} {t s τ : ℝ} {U : Flow}

namespace Driver

variable (d : Driver m plan j) (prev : d.A.tracker.Prefix 1 n t x F ∅)
    (r : Reel d.A x) {D : Diagram} {N : ℕ}
    (obs : (D.observe N s τ).val = x.size)
    (agree : D.stage x.size = r.stages (plan.initialStage j (plan.η j)) x.size)
    (errors : ErrorMap F x.entries (d.read.book x))

include prev obs agree errors

/-- Read a closed prefix at its own clock value, before any further motion. -/
theorem chainData (ord : Order F w ∅ y l) (path : Chain x.entries a l a)
    (fit : ∀ i ∈ F.labels, (x.entries i).Fits G d.A.c (v i))
    (small : ∀ i ∈ F.labels, |v i - nominal G d.A.c x.entries i| ≤ d.A.ε)
    (profile : U τ = chainProfile y l x.entries a) (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (D.runAt N s U) τ
      (gapRow models R (F.withSpeeds v) x.entries) := by
  have safe := d.script.safe d.scale prev
  have mass := d.flight_masses prev r obs agree errors models R U v 0
  have zero : (F.withSpeeds v).move 0 = F.withSpeeds v := by simp [Scene.move, Scene.track]
  rw [zero] at mass
  exact (Clock.tight prev safe).chainData ord path models R safe.1 fit small profile
    mass.1 mass.2.1 mass.2.2

/-- At a group time all nominal speeds fit by strictness on the solver ball. -/
theorem nominalData (ord : Order F w ∅ y l) (path : Chain x.entries a l a)
    (profile : U τ = chainProfile y l x.entries a) (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (D.runAt N s U) τ
      (gapRow models R (F.withSpeeds (nominal G d.A.c x.entries)) x.entries) := by
  have safe := d.script.safe d.scale prev
  have inside := Clock.within safe
  refine d.chainData prev r obs agree errors ord path ?_ ?_ profile models R
  · intro i hi
    exact ((Clock.tight prev safe).legal i hi).fits_nominal
      (d.A.D.bounds.strict _ (inside i hi).1 _ (inside i hi).2) d.A.c
  · intro i _
    simpa only [sub_self, abs_zero] using d.A.pos.le

end Driver

/-- A ticket immediately following a closed prefix must start a new
group. At positive time the last edit has already emptied the queue. -/
private theorem next_after_closed {A : Clock m} {γ : ℝ} {e : Ticket}
    (run : A.Chosen γ n t x F p) (closed : p = ∅) (pos : 0 < e.time)
    (past : ∀ b ∈ x.log, b.time ≤ e.time)
    (pending : (Ticket.queue x.log e.before e.time).Nonempty) : t < e.time := by
  cases run with
  | start => exact pos
  | fly _ _ first _ => exact (Finset.not_nonempty_empty (closed ▸ first.hit)).elim
  | @replace n t x y F H p pair prev hp rule _ =>
    obtain ⟨g, new, _, rfl, rfl⟩ := rule
    let a : Ticket := ⟨t,F,pair,x.entries,g,new⟩
    have le : t ≤ e.time := past a (by simp [Memory.append, a])
    refine le.lt_of_ne fun eq => ?_
    have empty : Ticket.queue (x.log ++ [a]) e.before t = ∅ :=
      (Ticket.queue_edit x.log a e.before).trans
        ((congrArg (fun q : Pending => q.erase pair)
          (Clock.pending_eq prev.forget ⟨pair,hp⟩)).trans closed)
    rw [← eq] at pending
    exact Finset.not_nonempty_empty (empty ▸ pending)

namespace Driver.End
variable {d : Driver m plan j} {z : d.End}

/-- Even mixed tickets in the remaining suffix occur strictly later. -/
theorem group_suffix (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log) :
    ∃ rest, z.data.log = x.log ++ rest ∧ ∀ e ∈ rest, t < e.time := by
  obtain ⟨rest, split⟩ := sub
  refine ⟨rest, split.symm, ?_⟩
  cases rest with
  | nil => simp
  | cons e rest =>
    obtain ⟨_, q, before, member⟩ := Clock.prefix_at_ticket z.history.forget split.symm
    have pending := Clock.pending_eq before ⟨_,member⟩
    have lt := next_after_closed (e := e) run rfl
      (z.history.history.valid e (by rw [← split]; simp)).time.1
      (Clock.prefix_history before).past (pending.symm ▸ (show q.Nonempty from ⟨_,member⟩))
    have order := z.history.history.order
    rw [← split, List.pairwise_append, List.pairwise_cons] at order
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact lt
    exact lt.trans_le (order.2.1.1 b mem).1

namespace Tracks
variable (h : z.Tracks)

/-- The observer includes all physical edits in the group and no later
ones. This applies also at launch and at a group at time one. -/
theorem observe_group (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log)
    (s : ℝ) : (h.diagram.observe z.data.size s (s+t)).val = x.size := by
  have seen {i : ℕ} (hi : i < z.data.size) :
      i < (h.diagram.observe z.data.size s (s+t)).val ↔ (z.data.atStep i hi).time ≤ t := by
    have time : h.diagram.time (i+1) = (z.data.atStep i hi).time := z.reel.tape.time hi
    rw [h.layout.observe _ _ hi, time, add_le_add_iff_left]
  apply le_antisymm
  · refine le_of_not_gt fun more => ?_
    have hi := more.trans_le (Nat.le_of_lt_succ (h.diagram.observe z.data.size s (s+t)).isLt)
    have le := (seen hi).mp more
    obtain ⟨rest, split, later⟩ := group_suffix run sub
    have steps : Ticket.steps z.data = Ticket.steps x ++ rest.filter Ticket.physical := by
      rw [Ticket.steps, split, List.filter_append]
      rfl
    have skip : (Ticket.steps x).length ≤ x.size := le_rfl
    simp only [Memory.atStep, List.get_eq_getElem, steps, List.getElem_append_right skip] at le
    exact (later _ (List.mem_filter.mp (List.getElem_mem _)).1).not_ge le
  · refine le_of_not_gt fun lt => ?_
    have steps := sub.filter Ticket.physical
    have past := run.history.past _ (List.mem_filter.mp (List.getElem_mem lt)).1
    exact lt_irrefl _ ((seen (lt.trans_le steps.length_le)).mpr
      ((congrArg Ticket.time (steps.getElem lt)).symm.trans_le past))

/-- The completed diagram reads the closed prefix, with nominal speeds
on its outgoing fronts, including all fronts still at a common site. -/
theorem groupData (run : d.A.Chosen d.γ n t x F ∅) (sub : x.log <+: z.data.log)
    (errors : ErrorMap F x.entries (d.read.book x))
    (ord : Order F w ∅ y l) (path : Chain x.entries a l a)
    (profile : U (s+t) = chainProfile y l x.entries a) (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (h.diagram.runAt z.data.size s U)
      (s+t) (gapRow models R (F.withSpeeds (nominal G d.A.c x.entries)) x.entries) :=
  d.nominalData run.forget (z.reel.restrict sub) (h.observe_group run sub s)
    (h.stage_prefix sub) errors ord path profile models R

/-- The clear terminal row retains the actual flight speeds. -/
theorem clearData (lt : z.stop < 1) (errors : ErrorMap z.last z.data.entries (d.read.book z.data))
    (profile : U (s+1) = gapProfile z.final z.data.entries a) (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (h.diagram.runAt z.data.size s U)
      (s+1) (gapRow models R z.final z.data.entries) := by
  obtain ⟨_, v, tune, clear, final⟩ := z.endTime.resolve_left fun same => lt.ne same.1
  have atEnd : U (s+(z.stop+(1-z.stop))) =
      gapFlow (z.last.withSpeeds v) z.data.entries a (1-z.stop) := by
    rw [add_sub_cancel, profile, final]
    rfl
  have data := h.gapData_terminal tune (sub_pos.mpr lt) clear errors atEnd models R
  rwa [add_sub_cancel, ← final] at data

/-- At a clear end the ordered scan has the same value as the gap
profile, so the same profile convention works at all special times. -/
theorem chainData_terminal (lt : z.stop < 1)
    (errors : ErrorMap z.last z.data.entries (d.read.book z.data))
    (ord : Order z.final w ∅ y l)
    (profile : U (s+1) = chainProfile y l z.data.entries a) (models : LineFans L) (R : ℝ) :
    FanReadout.RowData models d.A.domain R d.A.c d.A.ε (h.diagram.runAt z.data.size s U)
      (s+1) (gapRow models R z.final z.data.entries) := by
  refine h.clearData (a := a) lt errors (profile.trans (ord.chainProfile_eq ?_ _ _)) models R
  obtain ⟨_, v, tune, clear, final⟩ := z.endTime.resolve_left fun same => lt.ne same.1
  rw [final]
  simp only [Scene.move_site_zero]
  exact tune.adjustment.regular.separated.injective (clear _ ⟨sub_pos.mpr lt, le_rfl⟩)

end Tracks
end Driver.End
end Cycle
end PeriodicEuler
end
end
