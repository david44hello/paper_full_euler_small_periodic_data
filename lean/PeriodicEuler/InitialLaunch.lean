-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabCell

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight
open LaunchSpeeds (Front Initial Launch scene entry)
open InitialBoundary (orient)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {s : List Front}

/-- At birth the clock's nominal scene is exactly the one built from the
sample. The actual speed already satisfies the launch tests on this row. -/
theorem SafeAdjustment.launch {ε R c γ δ : ℝ} {v : Speed}
    (a : SafeAdjustment G c γ δ (scene G s) (launchData s) v)
    (h : Initial m p j ε R s) : Launch G s m.J c δ v := by
  have fits : ∀ i ∈ (scene G s).labels, (entry s i).Fits G (v i) := a.fits
  refine ⟨a.adjustment, fits, ?_⟩
  intro i hi
  obtain ⟨left,right,_⟩ := h.path.member (LaunchSpeeds.entry_mem hi)
  exact (fits i hi).band h.bounds left right

/-- The adjustment respects both ordinary ties and ties across the cut. -/
theorem Order.adjust {F : Scene ℕ} {x v w : Speed} {l : List ℕ} {r : Finset ℕ} {δ : ℝ}
    (h : Order F v ∅ x l) (a : (F.withSpeeds v).Adjustment r δ w) :
    Order F w ∅ x l := by
  have tie {i k : ℕ} (hi : i ∈ l) (hk : k ∈ l) (lt : Tied v ∅ i k) : Tied w ∅ i k := by
    rw [← List.mem_toFinset, h.labels] at hi hk
    exact .inr ⟨Finset.notMem_empty _, a.order _ hi _ hk
      (lt.resolve_left (Finset.notMem_empty _)).2⟩
  refine ⟨h.unique, h.labels, h.site, h.pairs.imp_of_mem ?_⟩
  intro i k hi hk o
  exact ⟨o.left, o.right, fun e => tie hi hk (o.tie e), fun e => tie hk hi (o.seam e)⟩

namespace Driver.End.Cell
variable {d : Driver m p j} {z : d.End} {b : ℝ} (q : z.Cell 0 b)

/-- Every ticket is strictly positive. None can occur before the midpoint
of this first cell, even if there is an entire group at the right end. -/
theorem initial_log : q.f.x.log = [] := by
  rw [q.f.log_eq]
  apply List.filter_eq_nil_iff.mpr
  intro e he
  simp only [decide_eq_true_eq]
  intro lt
  exact q.clear e.time ⟨(z.history.history.valid e he).time.1,
    by linarith only [lt, q.time]⟩ (z.mem_ticketTimes.mpr ⟨e,he,rfl⟩)

/-- The departure is closed, so an empty log identifies the start itself. -/
theorem initial_departure :
    q.f.n = 0 ∧ q.f.u = 0 ∧ q.f.x = d.A.tracker.data ∧ q.f.F = d.A.scene := by
  obtain ⟨entries,time,scene⟩ := q.f.depart.links.closed.1 q.initial_log
  refine ⟨(Clock.invariant q.f.depart.forget).1.symm.trans ?_, time, ?_, scene⟩
  · rw [q.initial_log]; rfl
  exact congrArg₂ Memory.mk entries q.initial_log

theorem initial_time : q.f.u = 0 := q.initial_departure.2.1

theorem initial_data : q.f.x = d.A.tracker.data := q.initial_departure.2.2.1

theorem initial_scene : q.f.F = d.A.scene := q.initial_departure.2.2.2

theorem initial_entries : q.f.x.entries = d.A.entries := congrArg Memory.entries q.initial_data

theorem initial_cut_order : Order d.A.scene (nominal G d.A.c d.A.entries) ∅
    q.cut.lift q.cut.word := by
  rw [← q.initial_scene, ← q.initial_entries]
  exact q.cut.order

theorem initial_cut_chain : Chain d.A.entries q.cut.cut q.cut.word q.cut.cut := by
  rw [← q.initial_entries]
  exact q.cut.chain

theorem initial_empty_state (nil : q.cut.word = []) :
    q.cut.cut = u ((p.grid j).grid.cut 0) := by
  rw [q.cut.empty nil, q.initial_data]
  rfl

/-- Retain the original list and the same natural occurrence labels for
both orientations. A different cut may rotate the list of labels. -/
structure InitialRow (q : z.Cell 0 b) (s : List Front) : Prop where
  first : Initial m p j (p.η j) d.A.D.radius s
  scene : q.f.F = LaunchSpeeds.scene G s
  entries : q.f.x.entries = launchData s

theorem initialRow_of_launched (h : Initial m p j (p.η j) d.A.D.radius s)
    (hs : d.A.scene = scene G s) (he : d.A.entries = launchData s) : q.InitialRow s :=
  ⟨h, q.initial_scene.trans hs, q.initial_entries.trans he⟩

theorem initial_row : ∃ s, q.InitialRow s := by
  obtain ⟨s,h,hs,he⟩ := d.launched
  exact ⟨s,q.initialRow_of_launched h hs he⟩

/-- Add this integer to the cell's copy number zero to recover the
original launch lift. Reflection reverses the translation. -/
def initialOffset (w : Bool) (i : ℕ) : ℤ :=
  let k := ⌊q.f.F.x i⌋ - ⌊q.cut.lift i⌋
  if w then k else -k

namespace InitialRow
variable {q} (h : q.InitialRow s)
include h

theorem launch : Launch G s m.J d.A.c d.A.ε q.f.v := by
  have tune := q.f.tune
  rw [h.scene, h.entries] at tune
  exact tune.launch h.first

theorem labels : q.f.F.labels = Finset.range s.length := by
  rw [h.scene]
  rfl

theorem live (i : ℕ) : i ∈ q.cut.word ↔ i < s.length := by
  rw [q.live, h.labels, Finset.mem_range]

theorem occurrence (i : Fin s.length) :
    i.val ∈ q.f.F.labels ∧ q.f.F.x i = (s.get i).x ∧ q.f.F.σ i = (s.get i).wave.2 := by
  rw [h.scene]
  refine ⟨Finset.mem_range.mpr i.isLt, ?_⟩
  simp only [LaunchSpeeds.scene, LaunchSpeeds.entry_eq i.isLt]
  exact ⟨rfl,rfl⟩

theorem entry_eq (i : Fin s.length) :
    q.f.x.entries i = ⟨(s.get i).left, (s.get i).right, some (s.get i).wave⟩ := by
  rw [h.entries, launchData, LaunchSpeeds.entry_eq i.isLt]
  rfl

theorem nominal_order : Order (LaunchSpeeds.scene G s) (LaunchSpeeds.scene G s).speed ∅
    q.cut.lift q.cut.word := by
  rw [← launch_nominal G d.A.c s, ← h.scene, ← h.entries]
  exact q.cut.order

theorem order : Order (LaunchSpeeds.scene G s) q.f.v ∅ q.cut.lift q.cut.word :=
  h.nominal_order.adjust h.launch.adjustment

theorem original_order : Order (LaunchSpeeds.scene G s) q.f.v ∅
    (LaunchSpeeds.scene G s).x (List.range s.length) :=
  (initial_order h.first d.A.c).adjust h.launch.adjustment

theorem rotation : ∃ n, (List.range s.length).rotate n = q.cut.word :=
  h.original_order.rotation h.order ⟨by simp, by simp⟩

theorem empty : q.cut.word = [] ↔ s = [] := by
  have eq := q.cut.order.labels.trans h.labels
  simpa using (congrArg (· = (∅ : Finset ℕ)) eq).to_iff

/-- The state prescribed for a vacant cut gives the same sampled profile
as the original row, including when no front was launched. -/
theorem profile : q.cut.profile = p.sample j := by
  rw [Clock.Endpoint.profile, h.entries, ← initial_chainProfile h.first]
  have path := q.cut.chain
  rw [h.entries] at path
  apply h.nominal_order.chainProfile_agree ⟨by simp, by simp⟩ path
    (initial_order h.first d.A.c) (initial_chain h.first)
  intro nil
  exact q.initial_empty_state (h.empty.mpr (by simpa using nil))

/-- A cut can split a packet, so the translation is indexed by occurrence. -/
theorem lift (w : Bool) (i : Fin s.length) :
    orient w (q.cut.lift i) + q.initialOffset w i = orient w (s.get i).x := by
  have site := q.cut.order.site i ((h.live _).mpr i.isLt)
  rw [Scene.site_zero] at site
  rw [← (h.occurrence i).2.1]
  unfold Int.fract at site
  cases w <;> simp only [orient, initialOffset, Bool.false_eq_true, ite_false, ite_true,
    Int.cast_neg, Int.cast_sub] <;> linarith only [site]

/-- The same integer identifies the affine track throughout the cell. -/
theorem position (w : Bool) (i : Fin s.length) (k : ℤ) (t : ℝ) :
    ((q.front w i).offset (q.initialOffset w i + k)).pos (b-t) =
      orient w ((s.get i).x + q.f.v i * t) + k := by
  rw [q.position, coord, q.initial_time, sub_zero, Int.cast_add]
  have eq := h.lift w i
  cases w <;> simp only [orient, Bool.false_eq_true, ite_false, ite_true] at eq ⊢ <;>
    linarith only [eq]

theorem front_pos (w : Bool) (i : Fin s.length) (k : ℤ) :
    ((q.front w i).offset (q.initialOffset w i + k)).pos b = orient w (s.get i).x + k := by
  simpa using h.position w i k 0

/-- In either direction the sign of the physical wave is unchanged.
The reflected diagram exchanges the traces and negates the velocity. -/
theorem front_eq (w : Bool) (i : Fin s.length) :
    q.front w i = ⟨orient w (q.coord i b), orient w (q.f.v i),
      G.soundSpeed (if w then (s.get i).left else (s.get i).right),
      G.soundSpeed (if w then (s.get i).right else (s.get i).left),
      if (s.get i).wave.1 = StripSampling.family w then
        (if (s.get i).wave.2 < 0 then .shock else .rare) else .transverse⟩ := by
  rw [Cell.front, h.entry_eq i]
  rfl

end InitialRow

/-- The launch for the backward diagrams uses the velocity of this
execution on the full original row. -/
theorem initial_launch : ∃ s, q.InitialRow s ∧ Launch G s m.J d.A.c d.A.ε q.f.v := by
  obtain ⟨s,h⟩ := q.initial_row
  exact ⟨s,h,h.launch⟩

end Driver.End.Cell

/-- Choose the row once for the driver, before choosing an execution,
the first subdivision point or the orientation of the diagram. -/
theorem Driver.initial_launches (d : Driver m p j) :
    ∃ s, Initial m p j (p.η j) d.A.D.radius s ∧
      d.A.scene = scene G s ∧ d.A.entries = launchData s ∧
      ∀ {z : d.End} {b : ℝ} (q : z.Cell 0 b),
        q.InitialRow s ∧ Launch G s m.J d.A.c d.A.ε q.f.v := by
  obtain ⟨s,h,hs,he⟩ := d.launched
  refine ⟨s,h,hs,he,?_⟩
  intro z b q
  have row := q.initialRow_of_launched h hs he
  exact ⟨row,row.launch⟩

end Cycle
end PeriodicEuler
end
end
