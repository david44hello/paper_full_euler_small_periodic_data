-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleConnect
public import PeriodicEuler.CycleTimeline

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings

variable {G : Gas} {base : State} {m : GasSolver G base}
  {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}

namespace Driver.End
variable (z : d.End)

/-- The chronological induction reaches the end of the last group. -/
theorem complete_links : z.Linked z.data z.last ∅ z.stop :=
  linked z.history List.prefix_rfl (by simp)

/-- Include the time after the final replacement. At a collision exactly
at time one the last row is read on an interval of duration zero. -/
theorem final_links :
    ∃ l : List ℕ, ∀ k, z.Passes k (z.clockAt z.data.size) 1 (z.stage z.data.size k)
      (display z.final z.data.entries l k) := by
  obtain ⟨_,row⟩ := (Clock.invariant z.history.forget).2.2
  obtain ⟨_,l,_,ord,_⟩ := row.cyclic
  refine ⟨l,?_⟩
  intro k
  have step := z.complete_links.current ord k
  rcases z.endTime with ⟨time,last⟩ | ⟨lt,v,tune,_,eq⟩
  · rw [time] at step
    rwa [last]
  have land : z.Lands z.data ((z.last.withSpeeds v).move (1-z.stop)) (z.stop+(1-z.stop)) :=
    .inr ⟨rfl,add_sub_cancel _ _,eq⟩
  have last := step.trans (Passes.flight z.history tune (sub_pos.mpr lt) land l ord.unique ord.labels)
  rw [add_sub_cancel] at last
  rwa [eq]

def durationAt (i : ℕ) :=
  if i = z.data.size then 1-z.clockAt i else z.clockAt (i+1)-z.clockAt i

/-- Terminal snapshots of the physical legs agree with the input cut
of the next splice. The last row needs no subsequent input cut. -/
theorem choose_tracks (i : ℕ) (k : Family) :
    ∃ tr : List Track,
      (i ≤ z.data.size → PrefixLink.CrossingGeometry.Cyclic (z.stage i k) (tr.map (snapshot 0))) ∧
      (∀ hi : i < z.data.size, PrefixLink.CrossingGeometry.Cyclic
        (tr.map (snapshot (z.clockAt (i+1)-z.clockAt i))) ((z.reel.cut i hi).inputs k)) ∧
      ((∀ f ∈ tr, z.Piecewise k (z.clockAt i) (z.durationAt i) f) ∧
      (i ≤ z.data.size → ∀ a ∈ Ioo 0 (z.durationAt i), z.Observed k (z.clockAt i+a) (tr.map (snapshot a)))) := by
  rcases lt_trichotomy i z.data.size with hi|hi|hi
  · obtain ⟨_,tr,first,last,legs,read⟩ := z.complete_links.past i hi hi k
    refine ⟨tr,fun _ => first,fun _ => last,?_⟩
    rw [durationAt,ite_eq_right hi.ne]
    refine ⟨legs,fun _ => ?_⟩
    intro a ha
    simpa only [add_sub_cancel_left] using read (z.clockAt i+a)
      ⟨lt_add_of_pos_right _ ha.1,(lt_sub_iff_add_lt'.mp ha.2).le⟩
  · subst i
    obtain ⟨_,conn⟩ := z.final_links
    obtain ⟨_,tr,first,_,legs,read⟩ := conn k
    refine ⟨tr,fun _ => first,fun h => (lt_irrefl _ h).elim,?_⟩
    rw [durationAt,ite_eq_left rfl]
    refine ⟨legs,fun _ => ?_⟩
    intro a ha
    simpa only [add_sub_cancel_left] using read (z.clockAt z.data.size+a)
      ⟨lt_add_of_pos_right _ ha.1,(lt_sub_iff_add_lt'.mp ha.2).le⟩
  exact ⟨[],fun h => (hi.not_ge h).elim,fun h => (hi.not_ge h.le).elim,by simp [hi.not_ge]⟩

/-- No path or trajectory assumption. Every leg is certified by a
chosen prefix and a landing on the same terminal log. -/
def tracks : z.Tracks where
  paths i k := (z.choose_tracks i k).choose
  matchesRow := {
    launch := fun i hi k => (z.choose_tracks i k).choose_spec.1 hi.le
    arrive := fun i hi k => (z.choose_tracks i k).choose_spec.2.1 hi }
  final k := (z.choose_tracks z.data.size k).choose_spec.1 le_rfl
  follow i _ k := (z.choose_tracks i k).choose_spec.2.2.1

/-- The actual diagram follows the chronological list and its initial
roster is that of the fixed signed sampling plan. -/
def drawing := z.tracks.diagram

theorem observed {L : Localize.LineSolver G base} (models : LineFans L) (R s : ℝ)
    {i : ℕ} (hi : i ≤ z.data.size) (k : Family) {a : ℝ}
    (ha : a ∈ Ioo 0 (PassageCap.span z.drawing z.data.size i)) :
    Same (rosterAt (z.sliceAt models R s (z.drawing.time i + a)) k)
      ((z.drawing.paths i k).map (snapshot a)) := by
  have time := (PassageCap.clock z.tracks.layout hi).2.2
  exact (z.choose_tracks i k).choose_spec.2.2.2 hi a ha
    ((add_lt_add_right ha.2 _).trans_le time) (z.tracks.noPhysical hi _ ha) models R s

theorem flights {L : Localize.LineSolver G base} (models : LineFans L) (R s : ℝ)
    {C : ℝ} (large : d.A.c + m.J ≤ C) :
    PassageWindow.Flights z.drawing z.data.size s d.γ C
      (z.timelineRow s models R (fun r => z.specialRows models R (r-s))) := by
  have le : m.J ≤ C := le_trans (le_add_of_nonneg_left
    ((zero_le_one.trans m.one).trans d.A.upper)) large
  refine ⟨fun w => (z.tracks.final _).same,?_,?_,?_⟩
  · intro i hi _ f hf
    have hm := (z.tracks.follow i hi .fast f hf).moves
    exact ⟨hm.continuous,fun u t hu ut ht => ⟨(hm.speed u t hu ut ht).1,
      (hm.speed u t hu ut ht).2.trans (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr ut.le))⟩⟩
  · intro i hi _ f hf
    have hm := (z.tracks.follow i hi .slow f hf).moves
    exact ⟨hm.continuous,fun u t hu ut ht => ⟨(mul_le_mul_of_nonneg_right
      (neg_le_neg le) (sub_nonneg.mpr ut.le)).trans (hm.speed u t hu ut ht).1,
      (hm.speed u t hu ut ht).2⟩⟩
  intro i hi a ha w
  rw [add_assoc]
  cases w
  · exact z.observed models R s hi .slow ha
  exact z.observed models R s hi .fast ha

end Driver.End
end Cycle


end PeriodicEuler
end
end
