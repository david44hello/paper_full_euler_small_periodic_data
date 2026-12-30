-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CyclePassing
public import PeriodicEuler.CycleMixSite

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open FreeFlight PrefixLink.CrossingGeometry Crossings Localize

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {U : Profile}
    {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j} {z : d.End}
    {n : ℕ} {t δ : ℝ} {x : Memory} {F : Scene ℕ} {v : Speed}

/-- Agreement for every enumeration of the live labels. -/
private def Reads (s : List Front) (k : Family) (F : Scene ℕ) (f : Data) : Prop :=
  ∀ l : List ℕ, l.Nodup → l.toFinset = F.labels → Same s (display F f l k)

/-- Permute the labels before projecting to fronts, so repeated signed
strengths keep their multiplicities. The cut allows independent lifts. -/
private theorem read_mixed {e : Ticket} {s : List Front} {k : Family}
    (c : Ticket.Cut d.A e) (valid : e.Valid d.A) (mix : e.physical = false)
    (out : Reads s k (e.after d.A) e.next) : Reads s k e.before e.trace := by
  have post := c.order_after valid
  have read : Same s (c.outputs k) := out _ post.unique post.labels
  have input : Same s (c.inputs k) :=
    List.Perm.trans read (List.Perm.symm (c.mixed valid mix k).same)
  intro l nd labels
  have perm : (e.heads ++ c.rest).Perm l := by
    apply (List.perm_ext_iff_of_nodup c.order.unique nd).mpr
    intro i
    rw [← List.mem_toFinset, c.order.labels, ← labels, List.mem_toFinset]
  refine List.Perm.trans input ?_
  unfold Ticket.Cut.inputs display
  exact (perm.filterMap _).map Front.rep

/-- A closed prefix ends at its last ticket. Every ticket since the
indicated arrival has the same time, so its mixed splice can be undone
on the signed lists in reverse order. -/
private theorem read_group {e : Ticket} {prior rest : List Ticket} {s : List Front} {k : Family}
    (run : d.A.Chosen d.γ n t x F ∅)
    (mix : ∀ b ∈ x.log, b.time = t → b.physical = false)
    (out : Reads s k F x.entries)
    (split : x.log = prior ++ e :: rest) (time : e.time = t) :
    Reads s k e.before e.trace := by
  have step (b : Ticket) (hb : b ∈ x.log) (eq : b.time = t) :
      Reads s k (b.after d.A) b.next → Reads s k b.before b.trace := by
    obtain ⟨cut⟩ := Clock.cuts run.forget b hb
    exact read_mixed cut (run.history.valid b hb) (mix b hb eq)
  induction rest generalizing prior e with
  | nil =>
    apply step e (by simp [split]) time
    obtain ⟨data, _, scene⟩ := run.links.closed.2 e (by simp [split])
    rwa [← data, ← scene]
  | cons b rest ih =>
    apply step e (by simp [split]) time
    have order := run.history.order
    rw [split, List.pairwise_append, List.pairwise_cons] at order
    have later := (order.2.1.1 b List.mem_cons_self).1
    have eq := le_antisymm (run.history.past b (by simp [split])) (time ▸ later : t ≤ b.time)
    have link := run.consecutive split
    rw [← link.same (time.trans eq.symm), ← link.trace]
    exact ih (prior := prior ++ [e]) (by simpa using split) eq

/-- At a landing the timeline reads the closed group. Whenever the
observation is required, its edits are all mixed and preserve the
incoming list for each of the three families. The flight hypotheses
are included for use alongside the interior observation. -/
theorem Lands.observed_end (_p : d.A.Chosen d.γ n t x F ∅)
    (_tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v) (_pos : 0 < δ)
    (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (l : List ℕ) (nd : l.Nodup) (labels : l.toFinset = F.labels) (k : Family) :
    z.Observed k (t+δ) (display ((F.withSpeeds v).move δ) x.entries l k) := by
  intro lt free L models R s
  obtain ⟨e, rest, split, time, before, trace⟩ :=
    land.resolve_right fun h => lt.ne h.2.1
  obtain ⟨_, y, H, _, run, sub, cut⟩ := z.closed_at_split split
  rw [time] at run
  have mixed (b : Ticket) (hb : b ∈ y.log) (eq : b.time = t+δ) : b.physical = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact free b (List.mem_filter.mpr ⟨sub.subset hb, yes⟩) eq
  have read : Reads (rosterAt (z.sliceAt models R s (t+δ)) k) k H y.entries := by
    rw [sliceAt, z.timelineRow_group models R s run sub]
    have row := Clock.tight run.forget (d.script.safe d.scale run.forget)
    have nominalRow : StateRow G base d.A.c d.A.ε
        (H.withSpeeds (nominal G d.A.c y.entries)) ∅ y.entries := by
      obtain ⟨a, r, b, ord, path⟩ := row.cyclic
      exact ⟨⟨a, r, b, ord.withSpeeds _, path⟩, row.legal, row.strength⟩
    intro r unique all
    cases k with
    | fast => exact nominalRow.signedFronts_display models R unique all true
    | slow => exact nominalRow.signedFronts_display models R unique all false
    | contact => exact nominalRow.contacts_display models R unique all
  have incoming := read_group run mixed read cut time
  rw [before, trace] at incoming
  exact incoming l nd labels

end Cycle.Driver.End
end PeriodicEuler
end
end
