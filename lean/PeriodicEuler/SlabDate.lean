-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSchedule
public import PeriodicEuler.SlabBounds
public import PeriodicEuler.ShortTruncate
public import PeriodicEuler.MirrorDiagram

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle

open AssignedStrips (Point Item Index owner)
open PrefixLink.CrossingGeometry
open PassageWindow (family)
open StripProduct (Kind Visit active place Placed)
set_option autoImplicit false

namespace SlabEvent

open UnitInteractions (Event front)

/-- In a genuinely transverse interaction the incident sound cannot
disappear. Use the sharp local coefficients before enlarging the solver
constant to a common bound for all three kinds of event. -/
private theorem transmitted {Ω : Set State} {δ L : ℝ} {e : Event}
    (r : PrefixLink.Resolution Ω δ L e) (scale : Interaction.Scale L δ) :
    (e.y = 0 → e.x ≠ 0 → e.u ≠ 0) ∧ (e.z ≠ 0 → e.v ≠ 0) := by
  have small {x : ℝ} (hx : |x| ≤ δ) : 4 * L ^ 2 * |x| < 1 := by
    linarith only [scale.small, mul_le_mul_of_nonneg_left hx (sq_nonneg L)]
  cases r with
  | simplified _ hu hv =>
    exact ⟨fun hy hx => by rwa [hu,hy,add_zero], fun hz => hv.symm ▸ hz⟩
  | accurate data =>
    cases data with
    | contact _ hz f =>
      refine ⟨?_, fun h => (h hz).elim⟩
      intro _ hx hu
      have hk : |e.k| ≤ δ := (le_add_of_nonneg_left (abs_nonneg _)).trans f.small
      have coeff : 2 * L * |e.k| < 1 := by
        linarith only [small hk, mul_le_mul_of_nonneg_right scale.sq (abs_nonneg e.k),
          mul_nonneg (sq_nonneg L) (abs_nonneg e.k)]
      have bound := (f.estimate scale).1
      rw [hu,zero_sub,abs_neg,abs_mul] at bound
      linarith only [bound, abs_nonneg e.v,
        mul_lt_mul_of_pos_right coeff (abs_pos.mpr hx)]
    | different _ _ f =>
      have squares : e.x ^ 2 + e.z ^ 2 ≤ 1 := by
        linarith only [sq_abs e.x, sq_abs e.z, pow_le_pow_left₀ (abs_nonneg _) f.hx 2,
          pow_le_pow_left₀ (abs_nonneg _) f.hz 2, scale.square, scale.radius]
      have bound := (f.estimate scale).trans
        (mul_le_of_le_one_right (by positivity) squares)
      rw [abs_mul] at bound
      constructor
      · intro _ hx hu
        rw [hu,zero_sub,abs_neg] at bound
        linarith only [bound, abs_nonneg (e.v - e.z), abs_nonneg e.l,
          mul_lt_mul_of_pos_right (small f.hz) (abs_pos.mpr hx)]
      intro hz hv
      rw [hv,zero_sub,abs_neg] at bound
      linarith only [bound, abs_nonneg (e.u - e.x), abs_nonneg e.l,
        mul_lt_mul_of_pos_right (small f.hx) (abs_pos.mpr hz)]
    | same hz _ f =>
      refine ⟨?_, fun h => (h hz).elim⟩
      intro hy hx hu
      have bound := f.estimate scale
      simp only [hy,hu,add_zero,zero_sub,abs_neg,mul_zero,abs_zero,zero_mul] at bound
      linarith only [bound,abs_pos.mpr hx,abs_nonneg e.v,abs_nonneg e.l]

/-- A singleton input in a sound family has an outgoing segment. Only
a two-input merger can end that family at a physical site. -/
theorem output_of_singleton {D : Diagram} {i : ℕ} {Ω : Set State}
    {δ L x : ℝ} {w : Bool} (lab : D.Labels i) (binary : LocalGeneration.Binary (D.event i))
    (r : PrefixLink.Resolution Ω δ L (D.event i)) (scale : Interaction.Scale L δ)
    (single : D.input i (family w) = {x}) : D.output i (family w) ≠ 0 := by
  have hx := (binary.live (r.solver scale le_rfl)).first
  have survives := transmitted r scale
  have alt : family w = D.primary i ∨ family w = D.secondary i := by
    cases w <;> cases h : D.primaryFast i <;> simp [family,Diagram.primary,Diagram.secondary,h]
  intro zero
  rcases alt with eq | eq
  · rw [eq, lab.xy] at single
    have hy : (D.event i).y = 0 := by
      by_contra ne
      have card := congrArg Multiset.card single
      simp [front,hx,ne] at card
    rw [eq] at zero
    have out := lab.u.total
    rw [zero] at out
    exact survives.1 hy hx (abs_eq_zero.mp (by simpa [UnitInteractions.mass] using out.symm))
  rw [eq,lab.z] at single
  have hz : (D.event i).z ≠ 0 := by
    intro hz
    simp [front,hz] at single
  rw [eq] at zero
  have out := lab.v.total
  rw [zero] at out
  exact survives.2 hz (abs_eq_zero.mp (by simpa [UnitInteractions.mass] using out.symm))

/-- Read the two singleton packets before forgetting which segment was
posted. Reflection swaps the two sound families and fixes contacts. -/
theorem Posts.picked {D : AssignedStrips.Run} {w : Bool} {P : Point}
    {σ : AssignedStrips.Segment D → ℝ} {a c : Family × ℝ} {e : Event}
    {l : List (Item D)} (h : Posts w P σ a c e l) {k : Kind} {v : Visit D}
    (hv : v ∈ l.filterMap k.pick) :
    v.1.top = P ∧ MeetingRule.input a c (family w) = {σ v.1} ∧
      MeetingRule.input a c (if w then k.partner else k.partner.mirror) = {v.2} := by
  cases h <;> cases k <;> simp [Kind.pick] at hv
  all_goals
    subst v
    cases w <;> exact ⟨by assumption, by assumption, by assumption⟩

end SlabEvent

namespace Driver.End
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ}

/-- Truncate before reflecting, so the new terminal paths are extended in
the original coordinates. The clock is measured relative to the launch. -/
def slabDiagram (z : d.End) (s b : ℝ) (w : Bool) (C : ℝ) : Diagram :=
  let D := z.drawing.truncate z.data.size ((z.physicalRun s).stage (s+b)).val C
  if w then D else D.mirror

theorem slabDiagram_point (s b : ℝ) (w : Bool) (C : ℝ) (i : z.PrefixIndex s b) :
    (z.slabDiagram s b w C).point i = ((z.edit i).time, Cell.site w (z.edit i).site) := by
  have eq : z.drawing.point i = (z.edit i).point := (z.tracks.clock (z.toIndex i).isLt).1
  have time : z.drawing.time (i.val+1) = (z.edit i).time := congrArg Prod.fst eq
  refine Prod.ext (by cases w <;> exact time) ?_
  have site : Int.fract (z.drawing.site i) = (z.edit i).site := congrArg Prod.snd eq
  change _ = Cell.site w (z.edit i).site
  rw [← site]
  cases w
  · exact (show Int.fract (-Int.fract (z.drawing.site i)) = Int.fract (-z.drawing.site i)
      by simpa only [zero_sub] using Int.fract_sub_fract (0 : ℝ) (z.drawing.site i)).symm
  exact (Int.fract_fract _).symm

namespace Division

variable (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

/-- The upper end of slab zero is the ordinary terminal observation. -/
def date (l : ℕ) := q.grid.cut (q.grid.size - l)

@[simp] theorem date_zero : q.date 0 = b := by simp [date, q.grid.last]

theorem date_strictAntiOn : StrictAntiOn q.date (Iic q.grid.size) := by
  intro i hi k hk lt
  change k ≤ q.grid.size at hk
  have h : q.grid.size - k < q.grid.size - i := by omega
  exact ((q.cell ⟨_,h.trans_le (Nat.sub_le _ _)⟩).time).trans_le (q.grid.mono h)

include hb in
theorem date_edit (i : z.PrefixIndex s b) :
    q.date (q.point w (z.edit i)).level = (z.edit i).time := by
  obtain ⟨ht,mem⟩ := z.encounter_time s hb i.isLt
  exact q.cut_level ht mem

/-- Keep the incoming trace at the strip end. An entire simultaneous
group at that date is excluded, even when it contains a cancellation. -/
def stop (P : Index (q.charts w)) : ℕ :=
  ((Finset.range ((z.physicalRun s).stage (s+b)).val).filter
    fun i => z.drawing.time (i+1) < q.date P.val.level).card

theorem stop_le (P : Index (q.charts w)) :
    q.stop s w P ≤ ((z.physicalRun s).stage (s+b)).val :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

theorem before_stop (P : Index (q.charts w)) (i : z.PrefixIndex s b) :
    i.val < q.stop s w P ↔ z.drawing.time (i.val+1) < q.date P.val.level := by
  unfold stop
  constructor
  · intro hi
    by_contra ge
    apply hi.not_ge
    refine (Finset.card_le_card ?_).trans_eq (Finset.card_range i.val)
    intro k hk
    obtain ⟨hk,lt⟩ := Finset.mem_filter.mp hk
    have kn := (Finset.mem_range.mp hk).trans_le (z.stage_le_encounters s (s+b))
    exact Finset.mem_range.mpr (lt_of_not_ge fun le =>
      ge ((z.tracks.layout.time_le (Nat.succ_le_succ le) kn).trans_lt lt))
  intro lt
  refine Nat.lt_of_succ_le ((Finset.card_range (i.val+1)).symm.le.trans (Finset.card_le_card ?_))
  intro k hk
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (le.trans_lt i.isLt),
    (z.tracks.layout.time_le (Nat.succ_le_succ le) (z.toIndex i).isLt).trans_lt lt⟩

theorem segment_level (f : AssignedStrips.Segment (q.charts w)) : f.top.level < q.grid.size := by
  rw [← q.length_charts w]
  exact f.i.isLt

theorem owner_level (f : AssignedStrips.Segment (q.charts w)) :
    (owner (q.joins w) f).val.level ≤ f.top.level :=
  ((AssignedStrips.owner_iff (q.joins w) f _).mp rfl).level

/-- The only arrival of a strip that can be on its terminal date is
at the terminal point itself. Continuation rules out precisely this case. -/
theorem owner_level_lt {f g : AssignedStrips.Segment (q.charts w)} (step : f.top = g.foot) :
    (owner (q.joins w) f).val.level < f.top.level := by
  rw [AssignedStrips.owner_through (q.joins w) step,step]
  exact Nat.lt_succ_of_le (q.owner_level w g)

theorem active_order (k : Kind) :
    ((active (q.strength w) (q.posts s hb w) k).map (place q.date)).Pairwise
      (fun a c => a.1 ≤ c.1 ∧ a ≠ c) := by
  have loc {a : Item (q.charts w)} {v : Visit (q.charts w)} (h : k.pick a = some v) :
      location a = v.1.top := by
    cases k <;> cases a <;> simp [Kind.pick] at h <;> subst v <;> rfl
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  rw [List.pairwise_filterMap]
  apply (q.posts_order s hb w).imp
  intro a c ord v hv r hr
  rw [loc hv,loc hr] at ord
  have lv : v.1.top.level ∈ Iic q.grid.size := (q.segment_level w v.1).le
  have lr : r.1.top.level ∈ Iic q.grid.size := (q.segment_level w r.1).le
  exact ⟨q.date_strictAntiOn.antitoneOn lr lv ord.1, fun eq => ord.2
    (Point.ext (q.date_strictAntiOn.injOn lv lr (congrArg Prod.fst eq)) (congrArg Prod.snd eq))⟩

theorem active_nodup (k : Kind) :
    ((active (q.strength w) (q.posts s hb w) k).map (place q.date)).Nodup :=
  (q.active_order s hb w k).imp fun h => h.2

include hb in
/-- At an arrival, the strict prefix misses exactly the owner's endpoint.
A cancellation nested in a larger strip is still earlier than that strip's end. -/
theorem before_owner_stop_iff {f : AssignedStrips.Segment (q.charts w)}
    (i : z.PrefixIndex s b) (top : f.top = q.point w (z.edit i)) :
    i.val < q.stop s w (owner (q.joins w) f) ↔ f.top ≠ (owner (q.joins w) f).val := by
  have clock : z.drawing.time (i.val+1) = (z.edit i).time :=
    congrArg Prod.fst (z.tracks.clock (z.toIndex i).isLt).1
  rw [q.before_stop,clock,← q.date_edit s hb w i,← top]
  have inc := (AssignedStrips.owner_iff (q.joins w) f _).mp rfl
  have bound := (q.segment_level w f).le
  constructor
  · exact fun lt eq => lt.ne (congrArg (fun X : Point => q.date X.level) eq)
  intro ne
  exact q.date_strictAntiOn (inc.level.trans bound) bound
    (lt_of_le_of_ne inc.level fun eq => ne (inc.eq_of_level eq))

include hb in
/-- At level zero there is no terminal edit to discard. -/
theorem stop_final (P : Index (q.charts w)) (last : P.val.level = 0) :
    q.stop s w P = ((z.physicalRun s).stage (s+b)).val := by
  refine le_antisymm (q.stop_le s w P) (le_of_not_gt fun lt => ?_)
  let i : z.PrefixIndex s b := ⟨_,lt⟩
  have clock : z.drawing.time (i.val+1) = (z.edit i).time :=
    congrArg Prod.fst (z.tracks.clock (z.toIndex i).isLt).1
  have hit := q.before_stop s w P i
  rw [last,q.date_zero,clock] at hit
  exact (lt_irrefl _) (hit.mpr (z.encounter_time s hb i.isLt).1.2)

variable (k : Kind) {v : Visit (q.charts w)}

/-- Filtering the actual concatenation retains precisely the selected
occurrences from the individual physical tickets. -/
theorem mem_active_posts :
    v ∈ active (q.strength w) (q.posts s hb w) k ↔
      ∃ i : z.PrefixIndex s b, v ∈ active (q.strength w) (q.atEvent s hb w i) k := by
  rw [q.posts_eq]
  constructor
  · intro h
    obtain ⟨mem,live⟩ := List.mem_filter.mp h
    obtain ⟨a,ha,pick⟩ := List.mem_filterMap.mp mem
    obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ha
    exact ⟨i,List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨a,ha,pick⟩,live⟩⟩
  rintro ⟨i,h⟩
  obtain ⟨mem,live⟩ := List.mem_filter.mp h
  obtain ⟨a,ha,pick⟩ := List.mem_filterMap.mp mem
  exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr
    ⟨a,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,ha⟩,pick⟩,live⟩

theorem atEvent_packets (i : z.PrefixIndex s b)
    (hv : v ∈ (q.atEvent s hb w i).filterMap k.pick) :
    v.1.top = q.point w (z.edit i) ∧ z.drawing.input i (family w) = {q.strength w v.1} ∧
    z.drawing.input i (if w then k.partner else k.partner.mirror) = {v.2} := by
  obtain ⟨top,wave,partner⟩ := (q.atEvent_spec s hb w i).picked hv
  have recd := z.tracks.log.record i (z.toIndex i).isLt
  exact ⟨top,(recd.incoming _).trans wave,(recd.incoming _).trans partner⟩

/-- The recorded sound continues at a contact or opposite-family meeting,
even before discarding visits with zero product. -/
theorem atEvent_continues (i : z.PrefixIndex s b)
    (hv : v ∈ (q.atEvent s hb w i).filterMap k.pick) :
    ∃ g : AssignedStrips.Segment (q.charts w), v.1.top = g.foot := by
  obtain ⟨top,wave,_⟩ := q.atEvent_packets s hb w k i hv
  have hi := (z.toIndex i).isLt
  have live := SlabEvent.output_of_singleton (z.tracks.log.labels i hi)
    (z.tracks.log.binary i hi) (z.tracks.log.resolution i hi) d.A.D.p.scale wave
  have out := q.event_output s hb w i
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (show
      (SlabMoves.outgoing (q.charts w) (q.point w (z.edit i))).map (q.strength w) ≠ 0 from
    fun eq => live (out.symm.trans eq))
  obtain ⟨g,hg,_⟩ := Multiset.mem_map.mp hx
  exact ⟨g,top.trans (SlabMoves.mem_outgoing.mp hg).symm⟩

theorem atEvent_before_stop (i : z.PrefixIndex s b)
    (hv : v ∈ (q.atEvent s hb w i).filterMap k.pick) :
    i.val < q.stop s w (owner (q.joins w) v.1) := by
  obtain ⟨g,step⟩ := q.atEvent_continues s hb w k i hv
  apply (q.before_owner_stop_iff s hb w i (q.atEvent_packets s hb w k i hv).1).mpr
  exact fun eq => (q.owner_level_lt w step).ne (congrArg Point.level eq.symm)

/-- Signed partner and spacetime point on the oriented physical prefix. -/
theorem atEvent_incident (C : ℝ) (i : z.PrefixIndex s b)
    (hv : v ∈ (q.atEvent s hb w i).filterMap k.pick) :
    (z.slabDiagram s b w C).point i = place q.date v ∧
    (z.slabDiagram s b w C).input i .fast = {q.strength w v.1} ∧
    (z.slabDiagram s b w C).input i k.partner = {v.2} := by
  obtain ⟨top,wave,partner⟩ := q.atEvent_packets s hb w k i hv
  constructor
  · rw [slabDiagram_point,place,top,q.date_edit s hb w i]
    rfl
  cases w <;> simp only [slabDiagram,Bool.false_eq_true,ite_false,ite_true,
    Diagram.mirror_input,Diagram.truncate_input] <;> exact ⟨wave,partner⟩

/-- Only the segment name on the incident track is needed from the marking.
The endpoint is tested on the circle, also for a zero-duration flight. -/
def Carries (t : StripProduct.Tracks (q.charts w)) : Prop :=
  ∀ (i : z.PrefixIndex s b) (v : Visit (q.charts w)),
    v ∈ active (q.strength w) (q.atEvent s hb w i) k →
    ∃ f ∈ t i, f.1 = v.1 ∧ Int.fract (f.2 (z.drawing.dt i)) = v.1.top.x

theorem placed (C : ℝ) (t : StripProduct.Tracks (q.charts w)) (carried : q.Carries s hb w k t) :
    Placed (z.slabDiagram s b w C) t (q.joins w) (q.strength w)
      (q.posts s hb w) q.date (q.stop s w) k := by
  refine ⟨q.active_nodup s hb w k,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := (q.mem_active_posts s hb w k).mp hv
  have pick := (List.mem_filter.mp hi).1
  obtain ⟨pt,_,other⟩ := q.atEvent_incident s hb w k C i pick
  obtain ⟨f,hf,eq,hit⟩ := carried i v hi
  refine ⟨i,q.atEvent_before_stop s hb w k i pick,pt,by rw [other]; simp,f,hf,eq,?_⟩
  have dt : (z.slabDiagram s b w C).dt i = z.drawing.dt i := by cases w <;> rfl
  have site : Int.fract ((z.slabDiagram s b w C).site i) = v.1.top.x := congrArg Prod.snd pt
  rw [dt,site,hit]

/-- The incident segment is unique as a segment, regardless of equal
strengths at other sites in the same time group. -/
theorem atEvent_incoming (i : z.PrefixIndex s b)
    (hv : v ∈ (q.atEvent s hb w i).filterMap k.pick) :
    SlabMoves.incoming (q.charts w) (q.point w (z.edit i)) = {v.1} := by
  obtain ⟨top,wave,_⟩ := (q.atEvent_spec s hb w i).picked hv
  symm
  apply Multiset.eq_of_le_of_card_le (Multiset.singleton_le.mpr (SlabMoves.mem_incoming.mpr top))
  rw [← Multiset.card_map (q.strength w),q.event_input s hb w i,wave]
  exact le_rfl

/-- With the physical paths already marked, it suffices to check that an
incident mark ends at this slab point. Existence of the track follows from
the input roster, and uniqueness in the slab identifies its name. -/
theorem carries_of_marking (C : ℝ) {t : StripProduct.Tracks (q.charts w)}
    (paths : ∀ i : z.PrefixIndex s b, ((t i).map (StripProduct.track (q.strength w))).Perm
      ((z.slabDiagram s b w C).paths i .fast))
    (ends : ∀ (i : z.PrefixIndex s b) (v : Visit (q.charts w)),
      v ∈ active (q.strength w) (q.atEvent s hb w i) k →
      ∀ f ∈ t i, Int.fract (f.2 (z.drawing.dt i)) = (q.point w (z.edit i)).x →
        f.1.top = q.point w (z.edit i)) :
    q.Carries s hb w k t := by
  intro i v hv
  have pick := (List.mem_filter.mp hv).1
  obtain ⟨pt,input,_⟩ := q.atEvent_incident s hb w k C i pick
  have top := (q.atEvent_packets s hb w k i pick).1
  let D := z.slabDiagram s b w C
  have mem : q.strength w v.1 ∈ D.input i .fast := by simp only [D,input,Multiset.mem_singleton]
  obtain ⟨front,hfront,_⟩ := List.mem_map.mp (Multiset.mem_coe.mp mem)
  obtain ⟨arrived,hit⟩ := List.mem_filter.mp hfront
  change front ∈ (D.paths i .fast).map (Crossings.snapshot (D.dt i)) at arrived
  obtain ⟨path,hp,rfl⟩ := List.mem_map.mp arrived
  unfold D at hp
  have hp := (paths i).symm.subset hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  have site : Int.fract (D.site i) = v.1.top.x := congrArg Prod.snd pt
  have dt : D.dt i = z.drawing.dt i := by unfold D; cases w <;> rfl
  have eq : Int.fract (f.2 (D.dt i)) = Int.fract (D.site i) := of_decide_eq_true hit
  rw [dt,site] at eq
  refine ⟨f,hf,?_,eq⟩
  have hf' := SlabMoves.mem_incoming.mpr (ends i v hv f hf (eq.trans (congrArg Point.x top)))
  rw [q.atEvent_incoming s hb w k i pick] at hf'
  exact Multiset.mem_singleton.mp hf'

include hb in
/-- Every interior terminal is an actual same-family cancellation. The
strict prefix ends before its time group, leaving both incoming waves. -/
theorem terminal_cancellation (P : Index (q.charts w)) (pos : 0 < P.val.level) :
    ∃ i : z.PrefixIndex s b, q.point w (z.edit i) = P.val ∧
      q.stop s w P ≤ i.val ∧ (z.drawing.input i (family w)).card = 2 ∧
      z.drawing.output i (family w) = 0 := by
  obtain ⟨⟨f,hf⟩,ends⟩ := AssignedStrips.mem_terminals.mp
    (Finset.mem_filter.mp P.property).1
  have lt : P.val.level < (q.charts w).length := by rw [← hf]; exact f.i.isLt
  have hit : ∃ i : z.PrefixIndex s b, q.point w (z.edit i) = P.val := by
    by_contra none
    have away (e : Ticket) (he : e ∈ z.data.log) (phys : e.physical) (ht : e.time ∈ Ioo 0 b) :
        q.point w e ≠ P.val := by
      obtain ⟨i,rfl⟩ := index_of_edit s e he phys ht.2
      exact not_exists.mp none i
    rcases q.bystander_of_interior w P.val pos lt away with ⟨nil,_⟩ | ⟨_,g,_,out,_⟩
    · have mem := SlabMoves.mem_incoming.mpr hf
      rw [SlabMoves.incoming,nil] at mem
      exact Multiset.notMem_zero _ mem
    exact ends ⟨g,SlabMoves.mem_outgoing.mp (by rw [SlabMoves.outgoing,out]; simp)⟩
  obtain ⟨i,site⟩ := hit
  have clock : z.drawing.time (i.val+1) = (z.edit i).time :=
    congrArg Prod.fst (z.tracks.clock (z.toIndex i).isLt).1
  have before := q.before_stop s w P i
  rw [← site,q.date_edit s hb w i,clock] at before
  have out : z.drawing.output i (family w) = 0 := by
    rw [← q.event_output s hb w i,site]
    have nil : SlabMoves.outgoing (q.charts w) P.val = 0 :=
      Multiset.eq_zero_of_forall_notMem fun g hg => ends ⟨g,SlabMoves.mem_outgoing.mp hg⟩
    rw [nil, Multiset.map_zero]
  refine ⟨i,site,le_of_not_gt (fun lt => (lt_irrefl _) (before.mp lt)),?_,out⟩
  have hi := (z.toIndex i).isLt
  have input := (z.tracks.log.record i hi).incoming (family w)
  have notOne {x : ℝ} (one : z.drawing.input i (family w) = {x}) : False :=
    SlabEvent.output_of_singleton (z.tracks.log.labels i hi) (z.tracks.log.binary i hi)
      (z.tracks.log.resolution i hi) d.A.D.p.scale one out
  have posted := q.atEvent_spec s hb w i
  generalize q.atEvent s hb w i = l at posted
  cases posted with
  | empty absent =>
    have ins := (q.event_input s hb w i).trans absent
    have mem := Multiset.mem_map_of_mem (q.strength w)
      (SlabMoves.mem_incoming.mpr (hf.trans site.symm))
    rw [ins] at mem
    exact (Multiset.notMem_zero _ mem).elim
  | contact _ one | opposite _ one => exact (notOne (input.trans one)).elim
  | same _ _ two =>
    have eq : z.drawing.input i (family w) = _ := input.trans two
    rw [eq]
    simp

end Division
end Driver.End
end Cycle

namespace UnitRuns.Full

open Localize

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k : ℝ} (h : Full s U t b k) (n : ℕ) (e : ℝ) (w : Bool)
    (q : (h.driver n).endState.Division 0 (e-t))

theorem slabDiagram_eq :
    (h.slabPeriod n e w).diagram =
      (h.driver n).endState.slabDiagram t (e-t) w s.scale.C := by
  rw [h.slabPeriod_diagram,Cycle.Driver.End.slabDiagram,add_sub_cancel]
  rfl

theorem slabStop_le (P : AssignedStrips.Index (q.charts w)) :
    q.stop t w P ≤ (h.slabPeriod n e w).n := by
  have le := q.stop_le t w P
  rw [add_sub_cancel] at le
  exact le

/-- The placement field for the very period selected at absolute time e. -/
theorem slabPlaced (ordinary : (h.driver n).endState.OrdinaryTime (e-t))
    (a : StripProduct.Kind) (tracks : StripProduct.Tracks (q.charts w))
    (carried : q.Carries t ordinary w a tracks) :
    StripProduct.Placed (h.slabPeriod n e w).diagram tracks (q.joins w) (q.strength w)
      (q.posts t ordinary w) q.date (q.stop t w) a := by
  rw [h.slabDiagram_eq]
  exact q.placed t ordinary w a s.scale.C tracks carried

end UnitRuns.Full
end PeriodicEuler
end
end
