-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleGaps
public import PeriodicEuler.CycleSlice
public import PeriodicEuler.PassageSweep
public import PeriodicEuler.ContactRoster

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight Localize RunInput PrefixLink.CrossingGeometry Crossings

set_option autoImplicit false

variable {G : Gas} {base : State} {L : LineSolver G base} {c ε : ℝ}
  {F : Scene ℕ} {pending : Pending} {f : Data} {l : List ℕ}

/-! Read the canonical row at the level of individual occurrences. We permute
labels before projecting to fronts, so equal signed jumps at the same site
retain their multiplicities. -/

private def Entry.signedValue (e : Entry) (k : Family) : ℝ :=
  match e.kind with
  | none => 0
  | some a => if a.1 = k then a.2 else 0

private theorem Entry.gap_weight (e : Entry) (models : LineFans L) (R x v : ℝ) (w : Bool) :
    (if e.gapFamily = w then RunInput.strength (e.gapFront models R x v) else 0) =
      e.signedValue (PassageWindow.family w) := by
  cases kind : e.kind with
  | none => simp [gapFront, kind, RunInput.strength, FanReadout.extra, signedValue]
  | some a =>
    rw [gapFront, gapFamily, signedValue, kind]
    exact FanReadout.physical_weight (models := models) (v := v)
      (f := ⟨x, e.left, e.right, a⟩) w

private theorem Entry.gap_stationary (e : Entry) (models : LineFans L) (R x v : ℝ)
    (legal : e.Legal G base ε) :
    Drift.stationary (e.gapFront models R x v) = e.signedValue .contact := by
  cases kind : e.kind with
  | none => simp [gapFront, kind, Drift.stationary, FanReadout.extra, signedValue]
  | some a =>
    rw [Legal, kind] at legal
    rw [gapFront, signedValue, kind]
    exact FanReadout.physical_stationary (models := models) (v := v)
      (f := ⟨x, e.left, e.right, a⟩) legal

private theorem label_perm (nd : l.Nodup) (labels : l.toFinset = F.labels) :
    (List.ofFn fun i => (F.labels.equivFin.symm i).val).Perm l := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr
    (Subtype.val_injective.comp F.labels.equivFin.symm.injective)) nd).mpr
  intro j
  rw [List.mem_ofFn, ← List.mem_toFinset, labels]
  constructor
  · rintro ⟨i, rfl⟩
    exact (F.labels.equivFin.symm i).property
  · intro hj
    exact ⟨F.labels.equivFin ⟨j,hj⟩, by simp⟩

private theorem filter_display (L : LineSolver G base) (k : Family)
    (legal : ∀ i ∈ l, (f i).Legal G base ε) :
    ((l.map fun i => (⟨gapLift L (F.x i), (f i).signedValue k⟩ : Front)).filter
      (fun a => decide (a.σ ≠ 0))) =
      (display F f l k).map (fun a => ⟨gapLift L a.x, a.σ⟩) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have head := legal i List.mem_cons_self
    have tail := ih fun j hj => legal j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.filter_cons, tail]
    unfold display
    cases kind : (f i).kind with
    | none => simp [Entry.signedValue, kind]
    | some a =>
      rw [Entry.Legal, kind] at head
      have nz := LaunchSpeeds.strength_ne head
      by_cases eq : a.1 = k <;> simp [Entry.signedValue, kind, eq, nz]

private theorem read_perm (row : StateRow G base c ε F pending f) (L : LineSolver G base)
    (nd : l.Nodup) (labels : l.toFinset = F.labels) (k : Family)
    (σ : Fin F.labels.card → ℝ)
    (eq : ∀ i, σ i = (f (F.labels.equivFin.symm i)).signedValue k) :
    ((List.ofFn fun i => (⟨gapLift L (F.x (F.labels.equivFin.symm i)), σ i⟩ : Front)).filter
      (fun a => decide (a.σ ≠ 0))).Perm
      ((display F f l k).map (fun a => ⟨gapLift L a.x, a.σ⟩)) := by
  have legal : ∀ i ∈ l, (f i).Legal G base ε := by
    intro i hi
    exact row.legal i (labels ▸ List.mem_toFinset.mpr hi)
  rw [funext eq, ← filter_display L k legal]
  have perm := (label_perm nd labels).map fun i =>
    (⟨gapLift L (F.x i), (f i).signedValue k⟩ : Front)
  rw [List.map_ofFn] at perm
  exact perm.filter _

/-- The signed acoustic list uses the line solver's chosen lift of each site. -/
theorem StateRow.signedFronts_perm (row : StateRow G base c ε F pending f)
    (models : LineFans L) (R : ℝ) (nd : l.Nodup) (labels : l.toFinset = F.labels) (w : Bool) :
    ((gapRow models R F f).signedFronts w).Perm
      ((display F f l (PassageWindow.family w)).map (fun a => ⟨gapLift L a.x, a.σ⟩)) := by
  apply read_perm row L nd labels _ ((gapRow models R F f).weight w)
  intro i
  exact Entry.gap_weight _ models R _ _ w

/-- Each contact contributes its signed entropy jump at its lifted position. -/
theorem StateRow.contacts_perm (row : StateRow G base c ε F pending f)
    (models : LineFans L) (R : ℝ) (nd : l.Nodup) (labels : l.toFinset = F.labels) :
    (ContactRoster.contacts (gapRow models R F f)).Perm
      ((display F f l .contact).map (fun a => ⟨gapLift L a.x, a.σ⟩)) := by
  apply read_perm row L nd labels .contact
    (fun i => Drift.stationary ((gapRow models R F f).front i))
  intro i
  exact Entry.gap_stationary _ models R _ _ (row.legal _ (F.labels.equivFin.symm i).property)

private theorem same_of_lift_perm {s t : List Front}
    (perm : s.Perm (t.map (fun a => ⟨gapLift L a.x, a.σ⟩))) : Same s t := by
  have lift (x : ℝ) : Int.fract (gapLift L x) = Int.fract x := by
    have site : (gapLift L x : Circle) = (x : Circle) :=
      AddCircle.coe_equivIco (p := (1:ℝ)) (a := FrontConvergence.start L) (y := (x : Circle))
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at site
    obtain ⟨n, hn⟩ := site
    exact Int.fract_eq_fract.mpr ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
  have h := perm.map Front.rep
  simp only [List.map_map, Function.comp_def, Front.rep, lift] at h
  exact h

/-- The two acoustic families can be read in any enumeration of the scene. -/
theorem StateRow.signedFronts_display (row : StateRow G base c ε F pending f)
    (models : LineFans L) (R : ℝ) (nd : l.Nodup) (labels : l.toFinset = F.labels) (w : Bool) :
    Same ((gapRow models R F f).signedFronts w) (display F f l (PassageWindow.family w)) :=
  same_of_lift_perm (row.signedFronts_perm models R nd labels w)

/-- The contact roster agrees with the scene up to permutation and integer lifts. -/
theorem StateRow.contacts_display (row : StateRow G base c ε F pending f)
    (models : LineFans L) (R : ℝ) (nd : l.Nodup) (labels : l.toFinset = F.labels) :
    Same (ContactRoster.contacts (gapRow models R F f)) (display F f l .contact) :=
  same_of_lift_perm (row.contacts_perm models R nd labels)

end Cycle
end PeriodicEuler
end
end
