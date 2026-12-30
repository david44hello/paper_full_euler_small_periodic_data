-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleErrors
public import PeriodicEuler.CycleRegion

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open EntropyStep (Factors Jump)
open Localize

set_option autoImplicit false

namespace RunInput.Row
open FrontConvergence

def isResidual (a : Front) : Bool :=
  match a.kind with
  | .nonphysical _ _ => true
  | _ => false

def frontJump (a : Front) : Jump :=
  ⟨periodLift (a.x : Circle), entropy a.right - entropy a.left⟩

/-- Select exactly the nonphysical fronts, even when their entropy jump is zero. -/
def residualJumps (q : Row) : List Jump :=
  ((List.ofFn q.front).filter isResidual).map frontJump

def physicalEntropyJumps (q : Row) : List Jump :=
  ((List.ofFn q.front).filter fun a => !isResidual a).map frontJump

theorem entropy_jumps_perm (q : Row) :
    (q.jumps entropy).Perm (q.physicalEntropyJumps ++ q.residualJumps) := by
  have split := ((List.filter_append_perm isResidual (List.ofFn q.front)).map frontJump).symm
  rw [List.map_append, List.map_ofFn] at split
  exact split.trans List.perm_append_comm

end RunInput.Row

namespace Cycle.Driver.End.FlightAt
open FreeFlight

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {t : ℝ} (f : z.FlightAt t)

/-- Each site moves at the adjusted speed. A label on the seam contributes at one. -/
def extraAt (i : ℕ) : StripHistory.Extra :=
  ⟨periodLift ((f.F.withSpeeds f.v).site i (t-f.u) : Circle),
    (f.x.entries i).left, (f.x.entries i).right⟩

/-- Signed entropy increment of a live label, before separating the kinds. -/
def entropyJump (i : ℕ) : Jump :=
  ⟨periodLift ((f.F.withSpeeds f.v).site i (t-f.u) : Circle),
    entropy (f.x.entries i).right - entropy (f.x.entries i).left⟩

variable (errors : z.PrefixErrors)

/-- Use the departure book, including all mixed crossings before the observation.
Only the positions need updating during the open flight. -/
def extraTraces : StripHistory.ExtraTraces d.A.ε := by
  let e := (errors f.depart f.land.prefix).some
  let I := residualLabels f.F f.x.entries
  have evidence := d.script.ledger.evidence d.scale f.depart.forget
  refine evidence.extraTraces d.scale (I.toList.map fun i => (e.birth i, f.extraAt i)) ?_ ?_
  · rw [List.map_map]
    apply List.Nodup.map_on _ I.nodup_toList
    intro i hi j hj eq
    exact e.distinct (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) eq
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact e.traced i (Finset.mem_toList.mp hi)

variable {k : Factors} (hk : 1/2 ≤ k.defect)

/-- The active fronts are precisely the live residuals, with both states intact. -/
theorem active_fronts_eq :
    ((f.extraTraces errors).active d.A.pos.le hk).fronts =
      (residualLabels f.F f.x.entries).toList.map f.extraAt := by
  change ((residualLabels f.F f.x.entries).toList.map fun i =>
    ((errors f.depart f.land.prefix).some.birth i, f.extraAt i)).map Prod.snd = _
  rw [List.map_map]
  rfl

/-- Reading the active jumps removes only the birth indices. -/
theorem active_noise_eq :
    ((f.extraTraces errors).active d.A.pos.le hk).noise =
      (residualLabels f.F f.x.entries).toList.map f.entropyJump := by
  rw [StripHistory.Active.noise, f.active_fronts_eq errors hk, List.map_map]
  rfl

/-- Any complete enumeration works. Filter on the label before taking the jump,
so equal or zero entropy increments retain their multiplicities. -/
theorem active_noise_perm {l : List ℕ} (nd : l.Nodup) (live : l.toFinset = f.F.labels) :
    ((f.extraTraces errors).active d.A.pos.le hk).noise.Perm
      ((l.filter fun i => (f.x.entries i).kind.isNone).map f.entropyJump) := by
  rw [f.active_noise_eq errors hk]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (nd.filter _)).mpr
  intro i
  simp [residualLabels, ← live]

private theorem site_coe (F : Scene ℕ) (i : ℕ) (a : ℝ) :
    (F.site i a : Circle) = ((F.move a).x i : Circle) := by
  apply QuotientAddGroup.eq.mpr
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨⌊(F.track i).x a⌋, ?_⟩
  simp only [Scene.site, Scene.move, Int.fract, zsmul_eq_mul, mul_one]
  ring

/-- The row index can differ from both the scene label and the birth index. -/
theorem active_noise_gapRow {q : RunInput.Row}
    (r : GapRow ((f.F.withSpeeds f.v).move (t-f.u)) f.x.entries q)
    (kind : ∀ i, RunInput.Row.isResidual (q.front i) = (f.x.entries (r.label i)).kind.isNone) :
    ((f.extraTraces errors).active d.A.pos.le hk).noise.Perm q.residualJumps := by
  let ids := List.ofFn (fun i : Fin q.m => i)
  let name := fun i => (r.label i).val
  have nd : (ids.map name).Nodup := by
    unfold ids
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr (Subtype.val_injective.comp r.label.injective)
  have live : (ids.map name).toFinset = f.F.labels := by
    ext i
    simp only [ids, List.map_ofFn, List.mem_toFinset, List.mem_ofFn, Function.comp_def, name]
    constructor
    · rintro ⟨a, rfl⟩
      exact (r.label a).property
    · intro hi
      exact ⟨r.label.symm ⟨i,hi⟩, by simp⟩
  have h := f.active_noise_perm errors hk nd live
  have fronts : List.ofFn q.front = ids.map q.front := by simp [ids, Function.comp_def]
  rw [RunInput.Row.residualJumps, fronts, List.filter_map, List.map_map]
  rw [List.filter_map, List.map_map] at h
  simp only [Function.comp_def, name, kind, entropyJump, site_coe,
    RunInput.Row.frontJump, r.site, r.left, r.right] at h ⊢
  exact h

variable {L : LineSolver G base}

theorem active_noise_row (models : LineFans L) (R : ℝ) :
    ((f.extraTraces errors).active d.A.pos.le hk).noise.Perm
      (f.row models R).residualJumps := by
  apply f.active_noise_gapRow errors hk (gapLabels models R _ _)
  intro i
  let a := f.x.entries (f.F.labels.equivFin.symm i)
  change RunInput.Row.isResidual (a.gapFront models R _ _) = a.kind.isNone
  cases eq : a.kind with
  | none => simp [Entry.gapFront, eq, FanReadout.extra, RunInput.Row.isResidual]
  | some w =>
    simp only [Entry.gapFront, eq, FanReadout.physical, RunInput.Row.isResidual]
    split_ifs <;> rfl

/-- The same identification at absolute time on the driver's observed row. -/
theorem active_noise_physicalRows (s : ℝ) (fans : LineModels L) :
    ((f.extraTraces errors).active d.A.pos.le hk).noise.Perm
      (z.physicalRows s fans (s+t)).residualJumps := by
  rw [physicalRows, f.timelineRow_eq]
  exact f.active_noise_row errors hk fans.models fans.cone

/-- Split the actual observation into its physical entropy increments and the
active noise that appears in the terminal strip trace. -/
theorem physicalRows_entropy_perm (s : ℝ) (fans : LineModels L) :
    ((z.physicalRows s fans (s+t)).jumps entropy).Perm
      ((z.physicalRows s fans (s+t)).physicalEntropyJumps ++
        ((f.extraTraces errors).active d.A.pos.le hk).noise) :=
  (RunInput.Row.entropy_jumps_perm _).trans
    (List.Perm.append_left _ (f.active_noise_physicalRows errors hk s fans).symm)

/-- The terminal trace with all physical fronts still grouped together. -/
theorem physicalRun_entropy (s : ℝ) (fans : LineModels L) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    entropy ((z.physicalRun s).profile (s+t) x) =
      entropy ((z.physicalRun s).profile (s+t) 0) + Jump.trace
        ((z.physicalRows s fans (s+t)).physicalEntropyJumps ++
          ((f.extraTraces errors).active d.A.pos.le hk).noise) x := by
  have ht : s+t ∈ Icc s (s+1) :=
    ⟨le_add_of_nonneg_right f.ordinary.1.1.le, add_le_add_right f.ordinary.1.2.le _⟩
  have data := z.tracks.timeline_rowData_all s fans.models fans.cone z.fallback errors ht
  refine (data.trace entropy x hx).trans (congrArg (_ + ·) ?_)
  exact ((f.physicalRows_entropy_perm errors hk s fans).map
    fun a => if a.pos ≤ x then a.change else 0).sum_eq

/-- At the lifted position the physical profile takes the right state.
The two one-sided limits recover the very same pair used in the book. -/
theorem extraAt_sides (s : ℝ) (fans : LineModels L) {i : ℕ} (hi : i ∈ f.F.labels) :
    let V := (z.physicalRun s).profile (s+t)
    let a := f.extraAt i
    Function.leftLim V a.pos = a.left ∧ V a.pos = a.right ∧
      Function.rightLim V a.pos = a.right := by
  let F := (f.F.withSpeeds f.v).move (t-f.u)
  have clear := f.clear _ f.lt
  have safe := d.script.safe d.scale f.depart.forget
  have row := (Clock.tight f.depart.forget safe).fly_clear f.tune.adjustment f.pos.le clear
  have distinct : InjOn (fun j => F.site j 0) (F.labels : Set ℕ) := by
    simp only [F, Scene.move_site_zero]
    exact f.tune.adjustment.regular.separated.injective (clear _ ⟨f.pos, le_rfl⟩)
  have pos : ((f.extraAt i).pos : Circle) = (F.x i : Circle) :=
    (AddCircle.coe_equivIoc (a := 0)).trans (site_coe _ _ _)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at pos
  obtain ⟨n, hn⟩ := pos
  have site : Int.fract (f.extraAt i).pos = F.site i 0 := by
    rw [Scene.site_zero]
    exact Int.fract_eq_fract.mpr ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
  have profile : (z.physicalRun s).profile (s+t) = gapProfile F f.x.entries z.fallback :=
    f.timeline_eq s z.fallback (fun r => z.specialFlow (r-s))
  rw [profile]
  exact (gapLabels fans.models fans.cone F f.x.entries).sides row.cyclic distinct
    (gapRow_lifts _ _ _ _) z.fallback hi site

/-- Thus the active noise can also be read using only the positions and
the one-sided traces of the observed profile. -/
theorem active_noise_profile (s : ℝ) (fans : LineModels L) :
    let V := (z.physicalRun s).profile (s+t)
    ((f.extraTraces errors).active d.A.pos.le hk).noise =
      (residualLabels f.F f.x.entries).toList.map fun i =>
        let y := (f.extraAt i).pos
        (⟨y, entropy (V y) - entropy (Function.leftLim V y)⟩ : Jump) := by
  rw [f.active_noise_eq errors hk]
  apply List.map_congr_left
  intro i hi
  obtain ⟨left, right, _⟩ :=
    f.extraAt_sides s fans (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1
  dsimp only
  rw [left, right]
  rfl

end Cycle.Driver.End.FlightAt
end PeriodicEuler
end
end
