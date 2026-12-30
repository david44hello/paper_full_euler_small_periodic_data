-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRegion

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open FreeFlight PrefixLink.CrossingGeometry Crossings Localize

variable {G : Gas} {base : State} {m : GasSolver G base} {U : Profile}
    {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}
    {L : LineSolver G base} {i : ℕ} {t : ℝ}
    (z : d.End) (s : ℝ) (models : LineModels L)

theorem initialContacts :
    Same (z.drawing.stage 0 .contact) (ContactRoster.contacts (z.physicalRows s models s)) := by
  obtain ⟨l,h,scene,entries⟩ := d.launched
  have order := initial_order h d.A.c
  have showStart : ∀ v : Speed,
      display (d.A.scene.withSpeeds v) d.A.entries (List.range l.length) .contact =
      z.drawing.stage 0 .contact := by
    intro v
    rw [scene,entries,show z.drawing.stage 0 = _ from z.tracks.start]
    exact initial_display h _
  have early : z.physicalRows s models s = gapRow models.models models.cone
      (d.A.scene.withSpeeds (nominal G d.A.c d.A.entries)) d.A.entries := by
    have start := z.timelineRow_group models.models models.cone s
      (t := 0) (n := 0) (x := d.A.tracker.data) (F := d.A.scene) Clock.Chosen.start
      ⟨z.data.log,rfl⟩
    rw [add_zero] at start
    exact start
  rw [early]
  let v := nominal G d.A.c d.A.entries
  have row : StateRow G base d.A.c d.A.ε (d.A.scene.withSpeeds v) ∅ d.A.entries :=
    ⟨by
      obtain ⟨x,r,a,ord,chain⟩ := d.A.start.cyclic
      exact ⟨x,r,a,ord.withSpeeds v,chain⟩,d.A.start.legal,d.A.start.strength⟩
  have labels : (List.range l.length).toFinset = (d.A.scene.withSpeeds v).labels :=
    by change _ = d.A.scene.labels; rw [scene]; exact order.labels
  have same := row.contacts_display models.models models.cone order.unique labels
  rw [showStart] at same
  exact List.Perm.symm same

theorem plain (z : d.End) (ht : z.OrdinaryTime t) (i : ℕ) (hi : i < z.data.size) :
    z.drawing.time (i+1) ≠ t := by
  intro eq
  have clock := congrArg Prod.fst (z.tracks.clock hi).1
  have mem := List.mem_filter.mp (List.get_mem z.encounters ⟨i,hi⟩)
  exact ht.2 (z.mem_ticketTimes.mpr ⟨_,mem.1,clock.symm.trans eq⟩)

theorem stage_inside {τ : ℝ} (ht : z.OrdinaryTime (τ-s)) :
    let i := (z.physicalRun s).stage τ
    τ-s-z.drawing.time i ∈ Ioo 0 (PassageCap.span z.drawing z.data.size i) := by
  let i := (z.drawing.observe z.data.size s τ).val
  have hi : i ≤ z.data.size := Nat.le_of_lt_succ (Fin.isLt _)
  change τ-s-z.drawing.time i ∈ Ioo 0 (PassageCap.span z.drawing z.data.size i)
  constructor
  · apply sub_pos.mpr
    cases eq : i with
    | zero => exact ht.1.1
    | succ k =>
      have hk : k < z.data.size := by omega
      have le : s + z.drawing.time (k+1) ≤ τ :=
        (z.tracks.layout.observe s τ hk).mp (show k < i from eq ▸ Nat.lt_succ_self _)
      exact lt_of_le_of_ne (le_sub_iff_add_le'.mpr le) (z.plain ht k hk)
  rcases hi.eq_or_lt with e | lt
  · rw [PassageCap.span,ite_eq_left e]
    exact sub_lt_sub_right ht.1.2 _
  have gt : τ < s + z.drawing.time (i+1) :=
    lt_of_not_ge fun le => lt_irrefl i ((z.tracks.layout.observe s τ lt).mpr le)
  rw [PassageCap.span,ite_eq_right lt.ne,Diagram.dt]
  exact sub_lt_sub_right (sub_lt_iff_lt_add'.mpr gt) _

theorem contacts {τ : ℝ} (ht : z.OrdinaryTime (τ-s)) :
    Same (z.drawing.stage ((z.physicalRun s).stage τ) .contact)
      (ContactRoster.contacts (z.physicalRows s models τ)) := by
  let i := ((z.physicalRun s).stage τ).val
  let a := τ-s-z.drawing.time i
  have hi : i ≤ z.data.size := Nat.le_of_lt_succ ((z.physicalRun s).stage τ).isLt
  have ha : a ∈ Ioo 0 (PassageCap.span z.drawing z.data.size i) := z.stage_inside s ht
  have read := z.observed models.models models.cone s hi .contact ha
  have eq : z.drawing.time i + a = τ-s := add_sub_cancel _ _
  rw [eq,sliceAt,add_sub_cancel] at read
  have stationary : (z.drawing.paths i .contact).map (snapshot a) = z.drawing.start i .contact := by
    apply List.map_congr_left
    intro f hf
    have fixed := (z.tracks.follow i hi .contact f hf).stationary a (Ioo_subset_Icc_self ha)
    rw [snapshot,snapshot,fixed]
  rw [stationary] at read
  have start : Same (z.drawing.stage i .contact) (z.drawing.start i .contact) := by
    rcases hi.eq_or_lt with e|lt
    · rw [e]; exact (z.tracks.final .contact).same
    exact (z.tracks.layout.launch _ lt .contact).same
  exact List.Perm.trans start (List.Perm.symm read)

end Cycle.Driver.End

end PeriodicEuler
end
end
