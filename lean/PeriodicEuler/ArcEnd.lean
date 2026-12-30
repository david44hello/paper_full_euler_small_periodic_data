-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ArcRoster
public import PeriodicEuler.StrandSelect
public import PeriodicEuler.StrandSeparation
public import PeriodicEuler.PhysicalReading

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace UnitRuns.Full.EndPoint
open Localize PrefixLink.CrossingGeometry Crossings
open FiniteStrips (Run)
open Sound.SliceLink (arc project)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e)

section
include p

/-- At an ordinary terminal time even the full row, before filtering out
contacts and residual fronts, has distinct positions on the circle. -/
theorem front_injective :
    Function.Injective (fun i => (((h.rows n e).front i).x : Circle)) := by
  obtain ⟨inside, avoid⟩ := h.slabPath_ordinary n p.ordinary
  exact (h.slabPath n).distinct inside avoid

/-- The flight moves positions but leaves the multiset of strengths unchanged. -/
private theorem scene_roster (a : Bool) :
    roster ((h.scene n).stage ((h.run n).stage e) (PassageWindow.family a)) =
      roster ((h.rows n e).signedFronts a) := by
  let z := (h.driver n).endState
  let i := ((h.run n).stage e).val
  have hi : i ≤ z.data.size := Nat.le_of_lt_succ ((h.run n).stage e).isLt
  have flights := z.flights fans.models fans.cone t (h.slabProjection n).large
  have read := flights.read i hi _ (z.stage_inside t p.ordinary) a
  rw [add_assoc, add_sub_cancel, add_sub_cancel] at read
  have start : Same (z.drawing.stage i (PassageWindow.family a))
      (z.drawing.start i (PassageWindow.family a)) := by
    rcases hi.eq_or_lt with eq | lt
    · rw [eq]
      exact flights.terminal a
    exact (z.tracks.layout.launch i lt _).same
  refine (roster_same start).trans (Eq.trans ?_ (roster_same read).symm)
  rw [Diagram.start, roster, roster, List.map_map, List.map_map]
  rfl

theorem fast_roster (w : Bool) :
    roster ((h.slabPeriod n e w).diagram.stage (h.slabPeriod n e w).n .fast) =
      roster ((h.rows n e).signedFronts w) := by
  rw [h.slabPeriod_n, h.slabPeriod_diagram]
  cases w
  · exact (Diagram.mirror_roster _ _ _).trans (p.scene_roster false)
  exact p.scene_roster true

theorem slow_roster (w : Bool) :
    roster ((h.slabPeriod n e w).diagram.stage (h.slabPeriod n e w).n .slow) =
      roster ((h.rows n e).signedFronts (!w)) := by
  rw [h.slabPeriod_n, h.slabPeriod_diagram]
  cases w
  · exact (Diagram.mirror_roster _ _ _).trans (p.scene_roster true)
  exact p.scene_roster false

end

/-- A fixed terminal numbering in the class 1 modulo 4. The low bit of
the quotient distinguishes the two physical families. -/
def endLabel (d : ℕ) : (Fin d × Bool) ↪ ℕ where
  toFun j := 4 * (2 * j.1.val + j.2.toNat) + 1
  inj' := by
    rintro ⟨i, a⟩ ⟨j, c⟩ eq
    cases a <;> cases c <;> simp [Bool.toNat] at eq ⊢ <;> omega

theorem endLabel_mod (d : ℕ) (j : Fin d × Bool) : endLabel d j % 4 = 1 := by
  change (4 * (2 * j.1.val + j.2.toNat) + 1) % 4 = 1
  omega

section
variable (r : RunInput.Row) (label : (Fin r.m × Bool) ↪ ℕ)

/-- Terminal labels of one physical family, keeping precisely nonzero jumps. -/
def familyLabels (a : Bool) : Finset ℕ :=
  (Finset.univ.filter fun i => r.weight a i ≠ 0).map
    ⟨fun i => label (i, a), fun _ _ eq => congrArg Prod.fst (label.injective eq)⟩

theorem familyLabels_disjoint (w : Bool) :
    Disjoint (familyLabels r label w) (familyLabels r label (!w)) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨l, _, eq⟩ := Finset.mem_map.mp hk
  have bad : (!w) = w := congrArg Prod.snd (label.injective eq)
  cases w <;> contradiction

/-- Reindex before projecting to strengths, so repeated strengths retain
their multiplicity. This works for both the roster and the selected mass. -/
theorem familyLabels_map (a : Bool) (f : ℕ → ℝ) (g : Front → ℝ)
    (eq : ∀ i, f (label (i, a)) = g ⟨(r.front i).x, r.weight a i⟩) :
    (familyLabels r label a).val.map f = ↑((r.signedFronts a).map g) := by
  rw [familyLabels, Finset.map_val, Multiset.map_map, Finset.filter_val,
    Finset.val_univ_fin, Multiset.filter_coe, Multiset.map_coe,
    RunInput.Row.signedFronts, List.ofFn_eq_map, List.filter_map, List.map_map]
  exact congrArg (fun l : List ℝ => (l : Multiset ℝ)) (List.map_congr_left fun i _ => eq i)

end

variable {R : Run} {good : ℝ → Prop}

/-- Read both families at the ordinary endpoint. Both use the same
oriented arc, even though their occurrence labels are disjoint. -/
def sectionAtEnd (w : Bool) (label : (Fin (h.rows n e).m × Bool) ↪ ℕ)
    (side : ∀ i a, R.right e (label (i, a)) = PeriodicLift.canonical (p.division.slabs w) 0
      ⟨0, InitialBoundary.orient w ((h.rows n e).front i).x⟩)
    (read : ∀ I, tests good I → R.waves I e = ArcTransfer.rowWaves (h.rows n e) w I)
    (clear : ∀ x, good x → p.clear w x) :
    StripIncidence.Section R e
      ((h.slabPeriod n e w).diagram.history.sounds (h.slabPeriod n e w).n) (tests good) := by
  let r := h.rows n e
  let σ := Function.extend label (fun j => r.weight j.2 j.1) (fun _ => 0)
  have strength (i : Fin r.m) (a : Bool) : σ (label (i, a)) = r.weight a i :=
    label.injective.extend_apply _ _ _
  refine ⟨(familyLabels r label w).disjUnion (familyLabels r label (!w))
    (familyLabels_disjoint r label w), σ, ?_, ?_⟩
  · dsimp only [Diagram.history]
    rw [p.fast_roster w, p.slow_roster w, Finset.disjUnion_val, Multiset.map_add]
    exact congrArg₂ (· + ·)
      (familyLabels_map r label w σ Front.σ (fun i => strength i w))
      (familyLabels_map r label (!w) σ Front.σ (fun i => strength i (!w)))
  intro I hi
  have avoid (i : Fin r.m) (x : ℝ) (hx : x ∈ ({I.1, I.2} : Set ℝ)) :
      project w x ≠ ((r.front i).x : Circle) := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact (clear _ hi.2.1).1 n i
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (clear _ hi.2.2).1 n i
  have selected (i : Fin r.m) (a : Bool) :
      label (i, a) ∈ R.fronts I e ↔ ((r.front i).x : Circle) ∈ arc w I := by
    change PeriodicLift.keep (R.right e (label (i, a))) I ↔ _
    rw [side]
    exact StrandSelect.keep_front_iff (p.division.slabs w) (r := r) avoid i
  have amount (a : Bool) :
      ((familyLabels r label a).val.map
        (fun j => if j ∈ R.fronts I e then |σ j| else 0)).sum =
      ((r.signedFronts a).map fun f => if (f.x : Circle) ∈ arc w I then |f.σ| else 0).sum := by
    rw [familyLabels_map r label a _ (fun f =>
      if (f.x : Circle) ∈ arc w I then |f.σ| else 0), Multiset.sum_coe]
    intro i
    simp only [selected, strength]
  rw [read I hi, FiniteStrips.Waves.V,
    ArcTransfer.rowWaves_mass_w r w p.front_injective hi.1,
    ArcTransfer.rowWaves_mass_z r w p.front_injective hi.1,
    Finset.sum_filter, Finset.sum_eq_multiset_sum, Finset.disjUnion_val,
    Multiset.map_add, Multiset.sum_add, amount w, amount (!w)]

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
