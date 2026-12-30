-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TerminalSite
public import PeriodicEuler.PoolSpeed
public import PeriodicEuler.PoolDisplacement
public import PeriodicEuler.SourceTests
public import PeriodicEuler.PassageRows

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open AssignedStrips
open Backward (Cut elapsed Lifted)
open PeriodicLift (split split_shift split_terminal)
open InitialBoundary (orient)
open SourceSplit (Band)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (w : Bool)

/-- Start at the incoming cut at level i. The clock t is local forward time. -/
def pointSplit (i : ℕ) (t : ℝ) (a : Cut) : Cut :=
  split ((q.slabs w).drop i) (q.date i - t) a

theorem elapsed_drop_slabs (i : ℕ) : elapsed ((q.slabs w).drop i) = q.date i := by
  have h := PeriodicLift.elapsed_append ((q.slabs w).take i) ((q.slabs w).drop i)
  rw [List.take_append_drop, q.elapsed_slabs, q.elapsed_take, sub_zero] at h
  unfold date
  linarith only [h]

theorem point_date_mem (i : ℕ) : q.date i ∈ Icc 0 b :=
  ⟨q.grid.first.ge.trans (q.grid.mono (Nat.zero_le _)),
    (q.grid.mono (Nat.sub_le _ _)).trans q.grid.last.le⟩

private theorem drop_window (i : ℕ) {e : Backward.Slab} (he : e ∈ (q.slabs w).drop i) :
    Backward.Window e (-m.J - 1) (m.J + 2) m.J := by
  apply (q.lifted w).windows
  exact (List.drop_sublist i (q.slabs w)).subset he

theorem lifted_drop_slabs (i : ℕ) :
    Lifted ((q.slabs w).drop i) (lo 0) (-m.J - 1) (m.J + 2) m.J := by
  have le : elapsed ((q.slabs w).drop i) ≤ elapsed (q.slabs w) := by
    rw [q.elapsed_drop_slabs, q.elapsed_slabs, sub_zero]
    exact (q.point_date_mem i).2
  have h := mul_le_mul_of_nonneg_left le (zero_le_one.trans m.one)
  exact ⟨fun _ he => q.drop_window w i he,
    (q.lifted w).lower.trans (sub_le_sub_left h _),
    (add_le_add_right h _).trans (q.lifted w).upper⟩

variable (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (short : m.J * b < 1 / 2)

include short in
private theorem short_drop (i : ℕ) : m.J * elapsed ((q.slabs w).drop i) < 1 / 2 := by
  rw [q.elapsed_drop_slabs]
  exact (mul_le_mul_of_nonneg_left (q.point_date_mem i).2 (zero_le_one.trans m.one)).trans_lt short

include short in
/-- At a seam the exit of a unit cut can be in the preceding period.
The window gives agreement there for the full cut, including its side. -/
private theorem split_drop_walk (i : ℕ) (t : ℝ) {a : Cut} (ha : a.x ∈ Ico (-1 : ℝ) 1) :
    split ((q.slabs w).drop i) t a = PeriodicLift.walk ((q.slabs w).drop i) a t := by
  rcases le_or_gt 0 a.x with h | h
  · exact PeriodicLift.split_unit _ _ ⟨h, ha.2⟩
  have unit : a.next.x ∈ Ico (0 : ℝ) 1 := by
    change a.x + 1 ∈ Ico (0 : ℝ) 1
    constructor <;> linarith only [ha.1, h]
  have bound := q.short_drop w short i
  have lift : Lifted ((q.slabs w).drop i) a (-m.J - 1) (m.J + 2) m.J :=
    ⟨fun _ he => q.drop_window w i he, by linarith only [unit.1, bound, m.one],
      by linarith only [unit.2, bound, m.one]⟩
  have eq := PeriodicLift.split_unit ((q.slabs w).drop i) t unit
  rw [PeriodicLift.split_next, PeriodicLift.walk_shift lift] at eq
  simp [Backward.Cut.next] at eq
  exact Cut.ext eq.1 (propext eq.2)

include start short in
private theorem pointSplit_step {i : ℕ} (hi : i < q.grid.size) (a : Cut)
    {t : ℝ} (ht : t ≤ q.date (i+1)) :
    q.pointSplit w i t a = q.pointSplit w (i+1) t (advance (q.charts w) i a) := by
  let k := (Fin.mk i hi).rev
  let e := (q.lifts k w).slab
  have ds : (q.slabs w).drop i = e :: (q.slabs w).drop (i+1) := by
    rw [List.drop_eq_getElem_cons (show i < (q.slabs w).length by simpa using hi),
      q.getElem_slabs w hi]
  have dur := q.elapsed_drop_slabs w i
  rw [ds, Backward.elapsed, q.elapsed_drop_slabs] at dur
  have time : q.date i - t = e.T + (q.date (i+1) - t) := by rw [← dur, add_sub_assoc]
  let r : Cut := ⟨Int.fract a.x, a.right⟩
  have adv : advance (q.charts w) i a = AssignedStrips.shift (e.exit r) ⌊a.x⌋ := by
    rw [advance, List.getElem?_eq_getElem (show i < (q.charts w).length by simpa using hi),
      q.getElem_charts w hi]
    rfl
  have unit : (e.exit r).x ∈ Ico (-1 : ℝ) 1 := by
    have travel := (abs_le.mp (e.diagram.travel (q.lifts k w).window.speed r
      (right_mem_Icc.mpr e.duration.le))).1
    change -(m.J * e.T) ≤ (e.exit r).x - r.x at travel
    have bound := q.short_drop w short i
    rw [ds, Backward.elapsed, mul_add] at bound
    have tail := mul_nonneg (zero_le_one.trans m.one) (Backward.elapsed_nonneg
      ((q.slabs w).drop (i+1)))
    have pos : 0 ≤ r.x := Int.fract_nonneg _
    exact ⟨by linarith only [travel, bound, tail, pos],
      ((q.lifts k w).forward start |>.left r (right_mem_Ioc.mpr e.duration)).trans
        (Int.fract_lt_one _)⟩
  rw [pointSplit, ds, time, pointSplit, adv, split_shift, q.split_drop_walk w short _ _ unit]
  change AssignedStrips.shift (PeriodicLift.walk (e :: _) r _) _ = _
  rw [PeriodicLift.walk, ite_eq_right (add_pos_of_pos_of_nonneg e.duration
      (sub_nonneg.mpr ht)).not_ge, ite_eq_right (le_add_of_nonneg_right (sub_nonneg.mpr ht)).not_gt,
    add_sub_cancel_left]

include start short in
/-- At any common knot the remaining split starts at the transported cut. -/
theorem pointSplit_carry {i n : ℕ} (hin : i ≤ n) (hn : n ≤ q.grid.size) (a : Cut)
    {t : ℝ} (ht : t ≤ q.date n) :
    q.pointSplit w i t a = q.pointSplit w n t (carry (q.charts w) i a n) := by
  induction n, hin using Nat.le_induction with
  | base => rw [carry_start]
  | succ n hin ih =>
    have lt : n < q.grid.size := hn
    have earlier := q.date_strictAntiOn lt.le hn (Nat.lt_succ_self n)
    rw [ih lt.le (ht.trans earlier.le), carry_step hin]
    exact q.pointSplit_step w start short lt _ ht

include start short in
theorem split_drop_carry {i n : ℕ} (hin : i ≤ n) (hn : n ≤ q.grid.size) (a : Cut) :
    split ((q.slabs w).drop i) (q.date i - q.date n) a = carry (q.charts w) i a n := by
  change q.pointSplit w i (q.date n) a = _
  rw [q.pointSplit_carry w start short hin hn a le_rfl, pointSplit, sub_self, split_terminal]

/-- Spatial separation of the two split cuts, including both time endpoints. -/
def pointGap (P : Point) (t : ℝ) : ℝ :=
  (q.pointSplit w P.level t (hi P.x)).x - (q.pointSplit w P.level t (lo P.x)).x

def pointWidth (P : Point) : ℝ :=
  sSup (q.pointGap w P '' Icc 0 (q.date P.level))

theorem pointGap_mem (P : Point) (t : ℝ) : q.pointGap w P t ∈ Icc (0 : ℝ) 1 := by
  have ord : (lo P.x).Before (hi P.x) := ⟨le_rfl, fun _ _ => trivial⟩
  have next : (hi P.x).Before (lo P.x).next := by
    simp [Cut.Before, lo, hi, Cut.next]
  exact (PeriodicLift.strip (q.lifted_drop_slabs w P.level) (q.date P.level - t) ord next).2.2

theorem pointWidth_sup (P : Point) :
    IsLUB (q.pointGap w P '' Icc 0 (q.date P.level)) (q.pointWidth w P) := by
  refine isLUB_csSup ⟨_, 0, left_mem_Icc.mpr (q.point_date_mem P.level).1, rfl⟩ ⟨1, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact (q.pointGap_mem w P t).2

theorem pointGap_le (P : Point) {t : ℝ} (ht : t ∈ Icc 0 (q.date P.level)) :
    q.pointGap w P t ≤ q.pointWidth w P :=
  (q.pointWidth_sup w P).1 ⟨t, ht, rfl⟩

theorem pointWidth_nonneg (P : Point) : 0 ≤ q.pointWidth w P :=
  (q.pointGap_mem w P 0).1.trans (q.pointGap_le w P (left_mem_Icc.mpr (q.point_date_mem _).1))

variable {L : Localize.LineSolver G base} {fans : LineModels L}
    {s : SoundChoice m fans} (chosen : UnitRuns.Chosen s d)

include chosen start in
/-- The chart provides the lower speed and the solver the upper speed. -/
theorem pointSplit_movement (i : ℕ) (a : Cut) {v t : ℝ}
    (hv : 0 ≤ v) (hvt : v ≤ t) (ht : t ≤ q.date i) :
    (q.pointSplit w i t a).x - (q.pointSplit w i v a).x ∈
      Icc (s.chart.cMin * (t-v)) (m.J * (t-v)) := by
  rw [show t-v = (q.date i-v) - (q.date i-t) by ring]
  refine PeriodicLift.displacement ((q.slabs w).drop i) _ _ ?_ a (sub_nonneg.mpr ht)
    (sub_le_sub_left hvt _) ?_
  · intro e he c x y hx hxy hy
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ((List.drop_sublist i (q.slabs w)).subset he)
    exact ⟨((q.lifts k.rev w).chosen_movement chosen start c hx hxy hy).1,
      ((q.lifts k.rev w).back_movement start c hx hxy hy).2⟩
  rw [q.elapsed_drop_slabs]
  exact sub_le_self _ hv

/-- The two sides start at the same terminal position. Throughout the
local time interval both stay in the same half-period behind it. -/
def pointBand (P : Point) : Band s.chart.cMin (q.pointWidth w P) where
  w := w
  stop := q.date P.level
  L t := (q.pointSplit w P.level t (lo P.x)).x
  R t := (q.pointSplit w P.level t (hi P.x)).x
  advance _ hv _ ht hvt :=
    (q.pointSplit_movement w start chosen P.level _ hv.1 hvt.le ht.2.le).1
  width _ ht := q.pointGap_le w P (Ico_subset_Icc_self ht)
  limits := by
    refine ⟨P.x - 1/2, P.x, by linarith, ?_⟩
    intro t ht
    have move (a : Cut) := q.pointSplit_movement w start chosen P.level a ht.1 ht.2.le le_rfl
    have left := (move (lo P.x)).2
    have right := (move (hi P.x)).1
    simp only [pointSplit, sub_self, split_terminal, lo, hi] at left right ⊢
    have bound := (mul_le_mul_of_nonneg_left
      ((sub_le_self _ ht.1).trans (q.point_date_mem P.level).2) (zero_le_one.trans m.one)).trans_lt short
    have pos := mul_nonneg s.chart.min_pos.le (sub_nonneg.mpr ht.2.le)
    constructor <;> linarith only [left, right, bound, pos]

theorem pointBand_knot (P : Point) {n : ℕ} (hP : P.level ≤ n) (hn : n ≤ q.grid.size) :
    let B := q.pointBand w start short chosen P
    B.L (q.date n) = (Lift.left (q.charts w) (P, 0) n).x ∧
      B.R (q.date n) = (Lift.right (q.charts w) (P, 0) n).x := by
  simp only [pointBand, pointSplit, Lift.left, Lift.right, Lift.pos_zero,
    q.split_drop_carry w start short hP hn, and_self]

/-- Nonempty cuts are seen at their original physical site and local time.
The right side advances strictly after an equality at the edit. -/
theorem pointBand_hit (r : ℝ) (hb : z.OrdinaryTime b) (P : ↥(terminals (q.charts w)))
    (i : z.PrefixIndex r b) (cut : (q.portion r hb w P.val).cut i ≠ ∅) :
    (q.pointBand w start short chosen P.val).Hit ((q.charges r hb w).time i)
      (Int.fract (z.drawing.site i)) := by
  let X := q.point w (z.edit i)
  let B := q.pointBand w start short chosen P.val
  obtain ⟨before, k, site⟩ := q.cut_site r hb w i P cut
  have time := (z.encounter_time r hb i.isLt).1
  have date : q.date X.level = (z.edit i).time := q.date_edit r hb w i
  have lev : X.level ≤ q.grid.size := by
    have h := (q.edit_level w _ (z.edit_mem i) time).2
    rw [q.length_charts] at h
    exact h.le
  have order : P.val.level ≤ X.level := by
    by_contra! h
    exact before.not_ge ((q.grid.mono (Nat.sub_le_sub_left h.le q.grid.size)).trans_eq date)
  obtain ⟨left, right⟩ := q.pointBand_knot w start short chosen P.val order lev
  rw [date] at left right
  have physical : Int.fract (z.drawing.site i) = (z.edit i).site :=
    congrArg Prod.snd (z.tracks.clock (z.toIndex i).isLt).1
  let y := orient w (z.edit i).site
  have copy : orient B.w (z.edit i).site + ↑(k - ⌊y⌋) = X.x + k := by
    change y + ↑(k - ⌊y⌋) = Int.fract y + k
    rw [Int.cast_sub, Int.fract]
    ring
  have inside : X.x + k ∈ Icc (B.L (z.edit i).time) (B.R (z.edit i).time) := by
    rw [show B.L _ = _ from left, show B.R _ = _ from right]
    exact site
  rw [q.stamp, physical]
  change B.Hit _ _
  refine ⟨k - ⌊y⌋, ?_⟩
  rw [copy]
  refine ⟨⟨time.1.le, before⟩, inside, ?_⟩
  intro v hv later
  exact inside.2.trans_lt (sub_pos.mp ((mul_pos s.chart.min_pos (sub_pos.mpr later)).trans_le
    (q.pointSplit_movement w start chosen P.val.level (hi P.val.x) time.1.le later.le hv.2.le).1))

/-- The incidence field for the survey, with no condition on the event strength. -/
theorem pointBand_incident (r : ℝ) (hb : z.OrdinaryTime b) (P : ↥(terminals (q.charts w)))
    (i : ℕ) (lt : i < ((z.physicalRun r).stage (r+b)).val)
    (cut : (q.portion r hb w P.val).cut i ≠ ∅) :
    (q.pointBand w start short chosen P.val).Hit ((q.charges r hb w).time i)
      (Int.fract (z.drawing.site i)) :=
  q.pointBand_hit w start short chosen r hb P ⟨i, lt⟩ cut

private theorem interior_translate {c D t x : ℝ} {B : Band c D} (hx : x ∈ B.interior t) :
    t ∈ Ico 0 B.stop ∧ ∃ k : ℤ, orient B.w x ∈ Ioo (B.L t + k) (B.R t + k) := by
  obtain ⟨l, hl⟩ := hx
  by_cases ht : t ∈ Ico 0 B.stop
  · refine ⟨ht, ?_⟩
    simp only [Band.left, Band.right, ite_eq_left ht, mem_Ioo] at hl
    cases hw : B.w
    · rw [hw] at hl
      refine ⟨l, ?_⟩
      simp only [orient, Bool.false_eq_true, ite_false, mem_Ioo] at hl ⊢
      constructor <;> linarith only [hl.1, hl.2]
    rw [hw] at hl
    refine ⟨-l, ?_⟩
    simp only [orient, ite_true, Int.cast_neg, mem_Ioo] at hl ⊢
    constructor <;> linarith only [hl.1, hl.2]
  simp [Band.left, Band.right, ht] at hl

/-- Put a physical interior point in an actual translated strip. -/
theorem pointBand_interior {P : Point} {t x : ℝ}
    (hx : x ∈ (q.pointBand w start short chosen P).interior t) :
    t ∈ Ico 0 (q.date P.level) ∧ ∃ k : ℤ, orient w x ∈
      Ioo (q.pointSplit w P.level t (lo (P.x + k))).x
        (q.pointSplit w P.level t (hi (P.x + k))).x := by
  obtain ⟨ht, k, hk⟩ := interior_translate hx
  refine ⟨ht, k, ?_⟩
  rw [show lo (P.x + k) = AssignedStrips.shift (lo P.x) k from rfl,
    show hi (P.x + k) = AssignedStrips.shift (hi P.x) k from rfl, pointSplit, pointSplit,
    split_shift, split_shift]
  exact hk

private theorem point_terminal_level (P : ↥(terminals (q.charts w))) :
    P.val.level ≤ q.grid.size := by
  obtain ⟨f, hf⟩ := (mem_terminals.mp P.property).1
  rw [← hf]
  exact (q.segment_level w f).le

/-- At the later level in backward order, both sides are on the same
remaining list. Split order on this list separates all earlier sections. -/
theorem pointBand_disjoint {P Q : ↥(terminals (q.charts w))}
    (apart : DisjointStrips (q.charts w) P.val Q.val) (t : ℝ) :
    Disjoint ((q.pointBand w start short chosen P.val).interior t)
      ((q.pointBand w start short chosen Q.val).interior t) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hp, k, hk⟩ := q.pointBand_interior w start short chosen hx
  obtain ⟨hq, l, hl⟩ := q.pointBand_interior w start short chosen hy
  let n := max P.val.level Q.val.level
  have pn : P.val.level ≤ n := le_max_left _ _
  have qn : Q.val.level ≤ n := le_max_right _ _
  have hn : n ≤ q.grid.size :=
    max_le (q.point_terminal_level w P) (q.point_terminal_level w Q)
  have ht : t ≤ q.date n := by
    rcases le_total P.val.level Q.val.level with h | h
    · simpa only [n, max_eq_right h] using hq.2.le
    simpa only [n, max_eq_left h] using hp.2.le
  rw [q.pointSplit_carry w start short pn hn _ ht,
    q.pointSplit_carry w start short pn hn _ ht] at hk
  rw [q.pointSplit_carry w start short qn hn _ ht,
    q.pointSplit_carry w start short qn hn _ ht] at hl
  have mono {a c : Cut} (h : a.Before c) :
      (q.pointSplit w n t a).Before (q.pointSplit w n t c) :=
    PeriodicLift.before (q.lifted_drop_slabs w n) _ h
  rcases apart k l with left | right
  · exact (hk.2.trans_le (mono (left pn qn)).1).not_ge hl.1.le
  exact (hl.2.trans_le (mono (right qn pn)).1).not_ge hk.1.le

/-- The pairwise field of a survey indexed by the terminals. -/
theorem pointBand_pairwise (T : Finset ↥(terminals (q.charts w)))
    (apart : ∀ P ∈ T, ∀ Q ∈ T, ∀ k l : ℤ, (P.val, k) ≠ (Q.val, l) →
      Apart (q.charts w) (P.val, k) (Q.val, l)) (t : ℝ) :
    (T : Set ↥(terminals (q.charts w))).PairwiseDisjoint fun P =>
      (q.pointBand w start short chosen P.val).interior t := by
  intro P hp Q hq ne
  exact q.pointBand_disjoint w start short chosen (P := P) (Q := Q)
    (fun k l => apart P hp Q hq k l (fun eq => ne (Subtype.ext (congrArg Prod.fst eq)))) t

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
