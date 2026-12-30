-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabOrder
public import PeriodicEuler.SlabRoster
public import PeriodicEuler.SlabBystander
public import PeriodicEuler.SlabMoves
public import PeriodicEuler.MeshSchedule
public import PeriodicEuler.SlabInitialMass

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open SlabMoves StripMoves PrefixLink.CrossingGeometry
open AssignedStrips (Item Point)
open UnitInteractions (front)
open PassageWindow (family)
set_option autoImplicit false

private def commonSign (v : Multiset ℝ) :=
  (∀ y ∈ v, 0 ≤ y) ∨ (∀ y ∈ v, y ≤ 0)

private theorem basic (x : ℝ) : (front x).card ≤ 1 ∧ commonSign (front x) := by
  unfold front commonSign
  split <;> simp [le_total]

private theorem birth {ε : ℝ} (he : 0 < ε) (p x : ℝ) :
    commonSign (InitialFans.outgoing ε p x) := by
  unfold InitialFans.outgoing
  split
  · rcases le_or_gt x 0 with hn|hp
    · right
      intro y hy
      exact ((InitialFans.mem_split he hy).resolve_right fun h => hn.not_gt h.1).2.le.trans hn
    left
    intro y hy
    exact ((InitialFans.mem_split he hy).resolve_left fun h => hp.asymm h.1).2.2.1.le
  exact (basic _).2

theorem packet_laws {d : Diagram} {ε : ℝ} {i : ℕ}
    (he : 0 < ε) (labels : d.Labels i)
    (primary : d.output i (d.primary i) = front (d.event i).u)
    (secondary : d.output i (d.secondary i) = InitialFans.outgoing ε |(d.event i).z| (d.event i).v)
    (w : Bool) :
    (d.input i (family w) ≠ 0 → (d.output i (family w)).card ≤ 1) ∧
    ((∀ y ∈ d.output i (family w), 0 ≤ y) ∨ ∀ y ∈ d.output i (family w), y ≤ 0) := by
  have alt : family w = d.primary i ∨ family w = d.secondary i := by
    cases w <;> cases h : d.primaryFast i <;> simp [family,Diagram.primary,Diagram.secondary,h]
  rcases alt with e|e
  · rw [e,primary]
    exact ⟨fun _ => (basic _).1,(basic _).2⟩
  rw [e,secondary,labels.z]
  refine ⟨?_,birth he _ _⟩
  intro h
  have pos : |(d.event i).z| ≠ 0 := by
    intro hz
    exact h (by rw [abs_eq_zero.mp hz]; simp [front])
  rw [InitialFans.outgoing,ite_eq_right pos]
  exact (basic _).1

namespace Driver.End.Division
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

include hb in
theorem event_input (i : z.PrefixIndex s b) :
    (incoming (q.charts w) (q.point w (z.edit i))).map (q.strength w) =
      MeetingRule.input (z.pair (z.toIndex i)).first (z.pair (z.toIndex i)).next (family w) := by
  rw [q.top_roster w (z.edit_mem i) (z.encounter_time s hb i.isLt).1]
  have pair := z.read (z.toIndex i)
  change (Physical.family (z.encounters.get (z.toIndex i)).trace
    (z.encounters.get (z.toIndex i)).heads (family w) : Multiset ℝ) = _
  simp only [Ticket.heads,Physical.family,Physical.waves,List.map_cons,List.map_nil,pair.left,pair.right]
  by_cases h : (z.pair (z.toIndex i)).first.1 = family w <;>
    by_cases h' : (z.pair (z.toIndex i)).next.1 = family w <;>
      simp [MeetingRule.input,h,h']
  rfl

include hb in
theorem event_output (i : z.PrefixIndex s b) :
    (outgoing (q.charts w) (q.point w (z.edit i))).map (q.strength w) =
      z.drawing.output i (family w) := by
  rw [q.foot_roster w (z.edit_mem i) (z.encounter_time s hb i.isLt).1]
  exact ((z.tracks.clock (z.toIndex i).isLt).2.2.2 (family w)).symm

theorem physical_rows (i : z.PrefixIndex s b) :
    ∃ rows, RowsAt (q.strength w) (q.point w (z.edit i)) (q.atEvent s hb w i) rows ∧
      Coherent (q.strength w) rows := by
  have recd := z.tracks.log.record i (z.toIndex i).isLt
  obtain ⟨small,sign⟩ := packet_laws z.tracks.log.mesh (recd.labels z.tracks.log.mesh)
    recd.primary recd.secondary w
  have inp := q.event_input s hb w i
  have eq : (incoming (q.charts w) (q.point w (z.edit i))).map (q.strength w) =
      z.drawing.input i (family w) := inp.trans (recd.incoming (family w)).symm
  have out := q.event_output s hb w i
  refine exists_coherent_rows (q.atEvent_spec s hb w i) inp ?_ ?_
  · intro h
    rw [← Multiset.card_map (q.strength w),out]
    apply small
    change z.drawing.input i (family w) ≠ 0
    rw [← eq]
    exact fun nil => h (Multiset.card_eq_zero.mp (by rw [← Multiset.card_map (q.strength w),nil]; rfl))
  intro _
  rw [show z.drawing = z.tracks.diagram from rfl] at out
  rw [← out] at sign
  exact sign.imp (fun hp g hg => hp _ (Multiset.mem_map_of_mem _ hg))
    (fun hn g hg => hn _ (Multiset.mem_map_of_mem _ hg))

theorem local_rows (X : Point) (pos : 0 < X.level) (small : X.level < (q.charts w).length) :
    ∃ rows, RowsAt (q.strength w) X
      ((q.posts s hb w).filter (fun a => decide (location a = X))) rows ∧
        Coherent (q.strength w) rows := by
  by_cases hit : ∃ i : z.PrefixIndex s b, q.point w (z.edit i) = X
  · obtain ⟨i,rfl⟩ := hit
    rw [q.posts_at]
    exact q.physical_rows s hb w i
  have none := not_exists.mp hit
  rw [q.posts_away s hb w X none]
  have away (e : Ticket) (hm : e ∈ z.data.log) (hp : e.physical) (ht : e.time ∈ Ioo 0 b) :
      q.point w e ≠ X := by
    obtain ⟨i,rfl⟩ := index_of_edit s e hm hp ht.2
    exact none i
  rcases q.bystander_of_interior w X pos small away with ⟨a,c⟩ | ⟨_,_,a,c,_⟩
  · exact ⟨[],empty_rows a c⟩
  exact pass_rows a c

theorem all_rows (X : Point) :
    ∃ rows, PointRows (q.strength w) (q.posts s hb w) X rows ∧ Coherent (q.strength w) rows := by
  by_cases h : 0 < X.level ∧ X.level < (q.charts w).length
  · obtain ⟨r,⟨ord,valid,ins,outs,post⟩,coh⟩ := q.local_rows s hb w X h.1 h.2
    refine ⟨r,⟨valid,ord,?_,?_,?_⟩,coh⟩
    · rw [interiorFiber,ite_eq_left h]; exact ins
    · rw [interiorFiber,ite_eq_left h]; exact outs
    exact post
  refine ⟨[],⟨by simp,by simp,by rw [interiorFiber,ite_eq_right h]; rfl,by rw [interiorFiber,ite_eq_right h]; rfl,
    ?_⟩,by simp [Coherent]⟩
  symm
  apply List.filter_eq_nil_iff.mpr
  intro a ha he
  have eq : location a = X := of_decide_eq_true he
  exact h (eq ▸ q.posts_inside s hb w a ha)

/-- All interior movements, including unposted mixed crossings, using
the very same chronological list that gives the contact replacements. -/
def schedule : Schedule (q.strength w) (q.posts s hb w) :=
  Schedule.ofRows (R := fun X => (q.all_rows s hb w X).choose)
    (q.strength_ne w) (q.posts_order s hb w) fun X => (q.all_rows s hb w X).choose_spec.1

theorem coherent : Coherent (q.strength w) (q.schedule s hb w).moves := by
  intro X
  have read (r : Row (q.charts w)) (hr : r ∈ (q.schedule s hb w).moves) (eq : r.point = X) :
      r ∈ (q.all_rows s hb w X).choose := by
    obtain ⟨Y,_,mem⟩ := List.mem_flatMap.mp hr
    have e := ((q.all_rows s hb w Y).choose_spec.1.valid r mem).1.symm.trans eq
    rwa [← e]
  exact ((q.all_rows s hb w X).choose_spec.2 X).imp
    (fun h r hr e => h r (read r hr e) e) (fun h r hr e => h r (read r hr e) e)

end Driver.End.Division
end Cycle

end PeriodicEuler
end
end
