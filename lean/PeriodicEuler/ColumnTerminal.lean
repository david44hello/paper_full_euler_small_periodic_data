-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceTests

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace UnitRuns.Full.EndPoint
open Localize
open Decay (Piece)
open FiniteStrips (Short Ends)
open Sound.SliceLink (arc project)
open UnitInteractions (mass)
set_option autoImplicit false

/-! The two kind (a) competitors at the top of a column use the same
physical section. The column has orientation w (equal to !z in a layout),
while the competitor for family f uses its own principal register. -/

/-- Terminal coordinates for the principal strip of family f. -/
def columnPiece (w f : Bool) (I : Piece) : Piece :=
  if w = f then I else (-I.2, -I.1)

theorem columnPiece_arc (w f : Bool) (I : Piece) :
    arc f (columnPiece w f I) = arc w I := by
  cases w <;> cases f <;> simp [columnPiece, arc]

theorem columnPiece_short (w f : Bool) {I : Piece} (hi : Short I) :
    Short (columnPiece w f I) := by
  unfold columnPiece
  split
  · exact hi
  exact ⟨neg_le_neg hi.1, by dsimp; linarith only [hi.2]⟩

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w f : Bool) {I : Piece}

theorem columnPiece_ends (hc : Ends (h.offFronts e w) I) :
    Ends (h.offFronts e f) (columnPiece w f I) := by
  cases w <;> cases f <;>
    simp only [Ends, offFronts, columnPiece, project, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, AddCircle.coe_neg, neg_neg] at hc ⊢ <;> first | exact hc | exact hc.symm

/-- Keep the physical signs and put all positions in column coordinates. -/
def columnFronts (_p : h.EndPoint n e) (w f : Bool) : List (Circle × ℝ) :=
  ((h.rows n e).signedFronts f).map fun a => (project w a.x, a.σ)

private theorem project_eq (w : Bool) (x y : ℝ) :
    (y : Circle) = project w x ↔ project w y = (x : Circle) := by
  cases w <;> simp [project, neg_eq_iff_eq_neg]

theorem columnFronts_clear (hi : Short I) (hc : Ends (h.offFronts e w) I) :
    ∀ x ∈ p.columnFronts w f, x.1 ≠ (I.1 : Circle) ∧ x.1 ≠ (LongBudget.right I : Circle) := by
  rw [LongBudget.right_eq hi]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp ha).1
  exact ⟨fun eq => hc.1 n i ((project_eq w _ _).mp eq.symm),
    fun eq => hc.2 n i ((project_eq w _ _).mp eq.symm)⟩

private theorem closed_iff (x : ℝ) (hi : Short I)
    (hc : Ends (fun y => project w y ≠ (x : Circle)) I) :
    (∃ y ∈ Icc I.1 (LongBudget.right I), (y : Circle) = project w x) ↔
      (x : Circle) ∈ arc w I := by
  rw [LongBudget.right_eq hi]
  simp only [project_eq]
  cases w
  · change (∃ y ∈ Icc I.1 I.2, -(y : Circle) = (x : Circle)) ↔
      (x : Circle) ∈ Acoustic.arc (-I.2) (-I.1)
    constructor
    · rintro ⟨y, hy, eq⟩
      have lt : y < I.2 := hy.2.lt_of_ne fun h => hc.2 (h ▸ eq)
      exact ⟨-y, ⟨neg_lt_neg lt, neg_le_neg hy.1⟩, (AddCircle.coe_neg (1 : ℝ)).trans eq⟩
    rintro ⟨y, hy, eq⟩
    exact ⟨-y, ⟨le_neg.mpr hy.2, (neg_lt.mpr hy.1).le⟩, by rw [AddCircle.coe_neg, neg_neg]; exact eq⟩
  change (∃ y ∈ Icc I.1 I.2, (y : Circle) = (x : Circle)) ↔
    (x : Circle) ∈ Acoustic.arc I.1 I.2
  constructor
  · rintro ⟨y, hy, eq⟩
    exact ⟨y, ⟨hy.1.lt_of_ne fun h => hc.1 (h.symm ▸ eq), hy.2⟩, eq⟩
  rintro ⟨y, hy, eq⟩
  exact ⟨y, Ioc_subset_Icc_self hy, eq⟩

private theorem closed_sum (hi : Short I) (hc : Ends (h.offFronts e w) I) (g : ℝ → ℝ) :
    ((LongBudget.closedLast (p.columnFronts w f) I).map g).sum =
      (((h.rows n e).signedFronts f).map fun a =>
        if (a.x : Circle) ∈ arc w I then g a.σ else 0).sum := by
  have clear (a : Crossings.Front) (ha : a ∈ (h.rows n e).signedFronts f) :
      Ends (fun y => project w y ≠ (a.x : Circle)) I := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp ha).1
    exact ⟨hc.1 n i, hc.2 n i⟩
  unfold columnFronts LongBudget.closedLast
  rw [Multiset.map_coe, Multiset.sum_coe]
  generalize (h.rows n e).signedFronts f = l at clear ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    have eq := closed_iff w a.x hi (clear a List.mem_cons_self)
    specialize ih (fun b hb => clear b (List.mem_cons_of_mem _ hb))
    by_cases ha : (a.x : Circle) ∈ arc w I
    · simp only [List.map_cons, List.filter_cons, decide_eq_true (eq.mpr ha), ↓reduceIte,
        List.sum_cons, ha, ih]
    · simp only [List.map_cons, List.filter_cons, decide_eq_false (mt eq.mp ha),
        Bool.false_eq_true, ↓reduceIte, List.sum_cons, ha, zero_add, ih]

private theorem column_rosterAt (r : RunInput.Row) (f : Bool) :
    Cycle.Driver.End.rosterAt r (PassageWindow.family f) = r.signedFronts f := by
  cases f <;> rfl

/-- Read the principal register against an arbitrary strength test.
This retains multiplicities even when several final strengths agree. -/
private theorem selected_sum (hc : Ends (h.offFronts e f) I) (g : ℝ → ℝ) :
    (((h.rows n e).signedFronts f).map fun a =>
      if (a.x : Circle) ∈ arc f I then g a.σ else 0).sum =
    p.total f I (strandCount h n e) g := by
  have avoid (i : Fin (h.rows n e).m) (x : ℝ) (hx : x ∈ ({I.1, I.2} : Set ℝ)) :
      project f x ≠ (((h.rows n e).front i).x : Circle) := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hc.1 n i
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hc.2 n i
  have same := p.division.final_roster f t fans p.ordinary.flight.some
  dsimp only at same
  rw [add_sub_cancel, column_rosterAt] at same
  refine (StrandSelect.selected_sum (p.division.slabs f) (r := h.rows n e)
    (a := f) avoid same g).symm.trans ?_
  rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList,
    total, selected, Finset.sum_filter, Finset.sum_eq_multiset_sum, strandCount,
    (p.strands f).final, Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  have zero : a.i.val = 0 := (Multiset.mem_filter.mp ha).2
  have link := (p.division.strandLink t p.ordinary f a).same (p.division.lifted f) 0
  rw [zero, List.take_zero, Backward.elapsed] at link
  dsimp only [Function.comp_apply]
  rw [(p.strands f).strength_name, link]
  rfl

private theorem test_count (a : ℝ) (v : Multiset ℝ) :
    (v.map fun x => if x = a then (1 : ℝ) else 0).sum = (v.count a : ℝ) := by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons x v ih =>
    by_cases eq : x = a
    · subst x
      simp [ih, add_comm]
    simp [ih, eq, Ne.symm eq]

/-- The closed section of the oriented row equals the actual final
multiset of the principal strip, in the coordinates of its own family. -/
theorem column_closedLast (hi : Short I) (hc : Ends (h.offFronts e w) I) :
    LongBudget.closedLast (p.columnFronts w f) I =
      (p.selected f (columnPiece w f I) (h.slabPeriod n e f).n).val.map
        (p.strands f).strength := by
  rw [← count_eq]
  apply Multiset.ext.mpr
  intro a
  apply Nat.cast_injective (R := ℝ)
  rw [← test_count, ← test_count, p.closed_sum w f hi hc,
    ← columnPiece_arc w f I, p.selected_sum f (columnPiece_ends w f hc)
      (fun x => if x = a then 1 else 0), Multiset.map_map]
  rfl

theorem column_mass (hi : Short I) (hc : Ends (h.offFronts e w) I) :
    mass (LongBudget.closedLast (p.columnFronts w f) I) =
      (ArcTransfer.rowWaves (h.rows n e) f (columnPiece w f I)).mass .w := by
  rw [mass, p.closed_sum w f hi hc,
    ArcTransfer.rowWaves_mass_w _ _ p.front_injective (columnPiece_short w f hi),
    columnPiece_arc]

theorem column_V (hi : Short I) (hc : Ends (h.offFronts e w) I) :
    (ArcTransfer.rowWaves (h.rows n e) w I).V =
      ∑ f, mass (LongBudget.closedLast (p.columnFronts w f) I) := by
  simp only [p.column_mass w _ hi hc, ArcTransfer.rowWaves, columnPiece_arc,
    ArcTransfer.waves_V, Fintype.sum_bool]
  rfl

/-- Both registers count the same physical section. Each term uses
the principal orientation and the last stage of its own register. -/
theorem column_selected_V (hi : Short I) (hc : Ends (h.offFronts e w) I) :
    (ArcTransfer.rowWaves (h.rows n e) w I).V =
      ∑ f, mass ((p.selected f (columnPiece w f I) (h.slabPeriod n e f).n).val.map
        (p.strands f).strength) := by
  rw [p.column_V w hi hc]
  exact Finset.sum_congr rfl fun f _ => congrArg mass (p.column_closedLast w f hi hc)

/-- Every processed event is in the strip time range. This gives the
trace on the entire prefix, including the stage-zero selected multiset. -/
theorem column_trace (J : Piece) :
    ((p.register f).strip t e J).Trace
      (fun i => (p.selected f J i).val.map (p.strands f).strength)
      (h.slabPeriod n e f).n := by
  refine StripCharges.Occurrences.trace (d := (p.register f).occ)
    (keep := (p.register f).keep J) (fun i hi => (p.register f).incidence hi) ?_
  intro i hi
  apply (p.register f).assigned hi _ J
  have layout := (h.slabPeriod n e f).control.layout
  have ge := layout.time_le (Nat.zero_le (i+1)) hi
  rw [layout.zero] at ge
  have last : (h.slabPeriod n e f).n ≤ (h.run n).last :=
    Nat.le_of_lt_succ ((h.run n).stage e).isLt
  exact ⟨le_add_of_nonneg_right ge,
    (h.slabPeriod_events n e f p.ordinary i (hi.trans_le last)).mp hi⟩

variable {α ι : Type*} {u : Dense.Run ι} {K : Finset α} {q : α → Piece}

theorem column_intervalTrace (hi : Short I) (hc : Ends (h.offFronts e w) I) {i : ι}
    (V : u.V i = mass ((p.selected f (columnPiece w f I) 0).val.map (p.strands f).strength))
    (S : u.S i = ((p.register f).strip t e (columnPiece w f I)).source (h.slabPeriod n e f).n) :
    LongBudget.IntervalTrace u i (LongBudget.closedLast (p.columnFronts w f) I) :=
  ⟨_, _, _, _, V.symm, S.symm, p.column_trace f (columnPiece w f I),
    (p.column_closedLast w f hi hc).symm⟩

/-- Terminal competitor for any dense labels with the stated geometry
and the actual initial mass and charge of the principal strip. -/
def columnTerminal (valid : ∀ j ∈ K, Short (q j) ∧ Ends (h.offFronts e w) (q j))
    (tag : α → ι) (separate : ∀ A ⊆ K, u.disjoint (A.image tag))
    (ends : ι → Arc)
    (same : ∀ j ∈ K, (ends (tag j)).carrier = (LongBudget.interiorArc (q j)).carrier)
    (size : ∀ j ∈ K, u.d (tag j) = (LongBudget.interiorArc (q j)).length)
    (V : ∀ j ∈ K, u.V (tag j) =
      mass ((p.selected f (columnPiece w f (q j)) 0).val.map (p.strands f).strength))
    (S : ∀ j ∈ K, u.S (tag j) =
      ((p.register f).strip t e (columnPiece w f (q j))).source (h.slabPeriod n e f).n) :
    LongBudget.Terminal u K q where
  fronts := p.columnFronts w f
  clear j hj := p.columnFronts_clear w f (valid j hj).1 (valid j hj).2
  tag := tag
  separate := separate
  ends := ends
  same := same
  size := size
  trace j hj := p.column_intervalTrace w f (valid j hj).1 (valid j hj).2 (V j hj) (S j hj)

/-- For competitors built by `columnTerminal`, the fronts hypothesis
is reflexive. The equality reads the two strengths in column coordinates. -/
theorem columnTerminal_V (final : Bool → LongBudget.Terminal u K q)
    (fronts : ∀ f, (final f).fronts = p.columnFronts w f) {j : α} (hj : j ∈ K)
    (hi : Short (q j)) (hc : Ends (h.offFronts e w) (q j)) :
    (ArcTransfer.rowWaves (h.rows n e) w (q j)).V = ∑ f, (final f).strength j := by
  rw [p.column_V w hi hc]
  apply Finset.sum_congr rfl
  intro f _
  rw [LongBudget.Terminal.strength, (final f).last_eq hj, fronts]

/-- The terminal field for the acoustic reading of a layout. -/
theorem columnTerminal_read {good : ℝ → Prop} (r : SelectedFrames.Reading p w good)
    (clear : ∀ x, good x → h.offFronts e w x)
    (valid : ∀ j ∈ K, Short (q j) ∧ Ends good (q j))
    (final : Bool → LongBudget.Terminal u K q)
    (fronts : ∀ f, (final f).fronts = p.columnFronts w f) :
    ∀ j ∈ K, (r.run.waves (q j) e).V = ∑ f, (final f).strength j := by
  intro j hj
  obtain ⟨hi, hc⟩ := valid j hj
  rw [r.read _ hi hc]
  exact p.columnTerminal_V w final fronts hj hi ⟨clear _ hc.1, clear _ hc.2⟩

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
