-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabMiddle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open Cycle.Driver.End Localize Crossings PrefixLink.CrossingGeometry
open PassageWindow (family)

section
open scoped Classical

variable {G : Gas} {base : State} {m : GasSolver G base}
    {u : Profile} {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} {L : LineSolver G base}

open PeriodicEuler.Cycle FreeFlight in
private theorem strand_log_nonneg {e : Ticket} (he : e ∈ z.data.log) :
    0 ≤ e.time := by
  exact (z.history.history.valid e he).time.1.le

private theorem strand_ticket_nonneg {t : ℝ} (ht : t ∈ z.ticketTimes) :
    0 ≤ t := by
  obtain ⟨e, he, rfl⟩ := z.mem_ticketTimes.mp ht
  exact strand_log_nonneg (z := z) he

open PeriodicEuler.Cycle PeriodicEuler.Cycle.Driver in
private theorem strand_positive (f : z.FlightAt b) : 0 < b := by
  have hu : f.u = 0 ∨ f.u ∈ z.ticketTimes :=
    group_time f.depart f.land.prefix
  have hn : 0 ≤ f.u := by
    rcases hu with he | ht
    · exact he.ge
    · exact strand_ticket_nonneg ht
  exact hn.trans_lt (sub_pos.mp f.pos)

open PeriodicEuler.Cycle FreeFlight in
private theorem strand_display_labels (F : Scene ℕ) (f : Data) (l : List ℕ) (k : Family) :
    display F f l k =
      (l.filter fun n => decide (∃ σ, (f n).kind = some (k, σ))).map
        fun n => (⟨F.x n, (f n).strength⟩ : Front) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    cases kind : (f n).kind with
    | none => simpa [display, kind] using ih
    | some a =>
      obtain ⟨h, σ⟩ := a
      by_cases same : h = k <;> simpa [display, kind, same, Entry.strength] using ih

open PeriodicEuler.Cycle PeriodicEuler.Cycle.Driver FreeFlight in
private theorem strand_flight_readout (f : z.FlightAt b) (w : Bool)
    (origin : ℝ) (fans : LineModels L) :
    let cut := f.depart.endpoint (u ((p.grid j).grid.cut 0))
    let F := (f.F.withSpeeds f.v).move (b - f.u)
    (∀ n ∈ f.F.labels, (f.x.entries n).strength = f.F.σ n) ∧
    Same (display F f.x.entries cut.word (family w))
      (rosterAt (z.physicalRows origin fans (origin+b)) (family w)) := by
  let cut := f.depart.endpoint (u ((p.grid j).grid.cut 0))
  have run := f.depart.forget
  have tight := Clock.tight run (d.script.safe d.scale run)
  have row := tight.fly_clear f.tune.adjustment f.pos.le (f.clear _ f.lt)
  have read : Same (rosterAt (z.physicalRows origin fans (origin+b)) (family w))
      (display ((f.F.withSpeeds f.v).move (b - f.u)) f.x.entries cut.word
        (family w)) := by
    rw [physicalRows, f.timelineRow_eq]
    cases w
    · exact row.signedFronts_display fans.models fans.cone cut.order.unique cut.order.labels false
    exact row.signedFronts_display fans.models fans.cone cut.order.unique cut.order.labels true
  refine ⟨?_, List.Perm.symm read⟩
  intro n hn
  exact (tight.strength n hn).symm

private theorem strand_rep {s t r : List Front}
    (h : s.Perm (t.map Front.rep)) (hr : Same t r) :
    Same s r := by
  have comp : Front.rep ∘ Front.rep = Front.rep := by
    funext g
    exact congrArg (fun x : ℝ => (⟨x, g.σ⟩ : Front)) (Cell.site_site true g.x)
  have hs := h.map Front.rep
  rw [List.map_map, comp] at hs
  have ht : (t.map Front.rep).Perm (r.map Front.rep) := by
    simpa only [Same, Multiset.coe_eq_coe] using hr
  simpa only [Same, Multiset.coe_eq_coe] using hs.trans ht

open PeriodicEuler.Cycle FreeFlight in
private theorem strand_observation {l r : ℝ} (c : Cell z l r) (w : Bool)
    (origin : ℝ) (fans : LineModels L)
    (pos : 0 < b - c.f.u) (lt : b - c.f.u < c.f.Δ) :
    Same
      ((c.cut.word.filter fun n =>
        decide (∃ σ, (c.f.x.entries n).kind = some (family w, σ))).map
          fun n => (⟨(c.f.F.withSpeeds c.f.v).site n (b - c.f.u),
            c.f.F.σ n⟩ : Front))
      (rosterAt (z.physicalRows origin fans (origin+b)) (family w)) := by
  obtain ⟨hσ, hr⟩ := strand_flight_readout (c.f.atTime pos lt) w origin fans
  refine strand_rep ?_ hr
  change List.Perm _
    ((display ((c.f.F.withSpeeds c.f.v).move (b - c.f.u))
      c.f.x.entries c.cut.word (family w)).map Front.rep)
  rw [strand_display_labels, List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro n hn
  have live := (c.live n).mp (List.mem_filter.mp hn).1
  have eq : (c.f.x.entries n).strength = c.f.F.σ n := hσ n live
  simp only [Function.comp_apply, Front.rep, eq]; rfl

private theorem strand_oriented (w : Bool) {s t r : List Front}
    (h : s.Perm (t.map fun g => (⟨Cell.site w g.x, g.σ⟩ : Front)))
    (hr : Same t r) :
    Same s (if w then r else mirrorFronts r) := by
  cases w with
  | false =>
    change Same s (mirrorFronts r)
    refine strand_rep ?_ hr.mirror
    rw [mirrorFronts, List.map_reverse, List.map_map]
    exact h.trans (List.reverse_perm _).symm
  | true =>
    exact strand_rep h hr

private theorem strand_map {α β : Type} {s : List α} {t : List β}
    {f : α → β} (h : (s.map f).Perm t) (g : β → Front) (k : α → Front)
    (agree : ∀ a ∈ s, k a = g (f a)) :
    (s.map k).Perm (t.map g) := by
  have he : s.map k = (s.map f).map g := by
    rw [List.map_map]
    exact List.map_congr_left agree
  rw [he]
  exact h.map g

private theorem strand_final_segments (q : Division z 0 b) (w : Bool)
    (i : Fin q.grid.size) (hi : i.rev.val = 0) :
    StripMoves.final (q.charts w) = q.middleSegments w i := by
  unfold StripMoves.final PeriodicEuler.Cycle.Driver.End.Division.middleSegments
  rw [hi]; rfl

end

/-- At an ordinary cut, include the right end of the final open flight. -/
theorem Cycle.Driver.End.Division.final_roster {G : Gas} {base : State} {m : GasSolver G base}
    {u : Profile} {p : Sampling.Plan m.F u} {j : ℕ} {d : Cycle.Driver m p j} {z : d.End}
    {b : ℝ} {L : LineSolver G base} (q : Division z 0 b) (w : Bool)
    (origin : ℝ) (fans : LineModels L) (f : z.FlightAt b) :
    let row := rosterAt (z.physicalRows origin fans (origin+b)) (family w)
    Same ((StripMoves.final (q.charts w)).toList.map fun a => (⟨a.top.x, q.strength w a⟩ : Front))
      (if w then row else mirrorFronts row) := by
  classical
  obtain ⟨i, hz, hb⟩ := q.uppermost (strand_positive f)
  obtain ⟨pos, lt, _⟩ := (q.cell i).flight_at_right f hb
  have hr := strand_observation (q.cell i) w origin fans pos lt
  refine strand_oriented w ?_ hr
  rw [strand_final_segments q w i hz, List.map_map]
  refine strand_map (q.middle_labels w i) _ _ ?_
  intro s hs
  have hi : q.cellIndex w s = i :=
    (q.cellIndex_eq_iff w s i).mpr
      ((q.mem_middleSegments w i).mp (Multiset.mem_toList.mp hs))
  dsimp only [Function.comp_apply]
  rw [q.segment_top w s hi rfl, q.strength_eq w s hi rfl,
    congrArg (fun v => v - (q.cell i).f.u) hb]

end PeriodicEuler
end
end
