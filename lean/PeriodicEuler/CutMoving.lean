-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutClock

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open Localize Crossings PrefixLink.CrossingGeometry
open InitialBoundary (orient)
open Backward (Cut)
open Width Width.TransitRows Width.LiveTransit
set_option autoImplicit false

namespace UnitRuns.Full.CutPair.Partition

private theorem oriented_mem (r : RunInput.Row) (w b : Bool) (f : Front) :
    f ∈ (if w then r.signedFronts b else mirrorFronts (r.signedFronts b)) ↔
      ∃ j : Fin r.m, r.weight b j ≠ 0 ∧
        (⟨orient w (r.front j).x, r.weight b j⟩ : Front) = f := by
  have mem (g : Front) : g ∈ r.signedFronts b ↔
      ∃ j : Fin r.m, r.weight b j ≠ 0 ∧ (⟨(r.front j).x, r.weight b j⟩ : Front) = g := by
    rw [RunInput.Row.signedFronts, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,hj,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,rfl⟩,hj⟩
  cases w
  · simp only [Bool.false_eq_true, ite_false, mirrorFronts, List.mem_reverse, List.mem_map, mem]
    constructor
    · rintro ⟨_,⟨j,hj,rfl⟩,eq⟩
      exact ⟨j,hj,eq⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨_,⟨j,hj,rfl⟩,rfl⟩
  exact mem f

private theorem orient_fract (w : Bool) (x y : ℝ) :
    Int.fract (orient w x) = Int.fract (orient w y) ↔ Int.fract x = Int.fract y := by
  cases w
  · exact mirror_fract_eq x y
  exact Iff.rfl

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.CutPair n e} {w : Bool} {x y : Cut} {E : Set ℝ} {τ : ℝ}

/-- Recover a live label of the opposite family at the given physical site.
The chart for this family uses the reverse of the strip orientation. -/
private theorem opposite_label (p : h.CutPair n e) (w : Bool)
    {d : Fin p.division.grid.size} (hd : τ-t ∈ p.division.grid.cell d)
    (j : Fin (h.rows n τ).m) (nz : (h.rows n τ).weight (!w) j ≠ 0) :
    let c := p.division.cell d
    ∃ l ∈ c.f.F.labels, orient w (c.f.v l) < 0 ∧
      Int.fract (orient w ((h.rows n τ).front j).x) =
        Int.fract (orient w (c.coord l (τ-t))) := by
  let q := p.division
  let r := h.rows n τ
  have same : Same (q.middleRoster (!w) d (τ-t))
      (if !w then r.signedFronts (!w) else mirrorFronts (r.signedFronts (!w))) := by
    have hr := q.middle_roster (!w) d t fans hd
    rw [add_sub_cancel] at hr
    cases w <;> exact hr
  let f : Front := ⟨orient (!w) (r.front j).x, r.weight (!w) j⟩
  have mem := (oriented_mem r (!w) (!w) f).mpr ⟨j,nz,rfl⟩
  have hit := (List.Perm.mem_iff same).mpr (List.mem_map.mpr ⟨f,mem,rfl⟩)
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hit
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have live := Multiset.mem_toList.mp ha
  have idx := (q.cellIndex_eq_iff (!w) a d).mpr ((q.mem_middleSegments (!w) d).mp live)
  obtain ⟨lab,_,place⟩ := q.label_spec (!w) a
  have kind := q.label_kind (!w) a
  rw [idx] at lab kind place
  have band := (q.cell d).f.physical_band lab kind
  refine ⟨_,lab,?_,(orient_fract w _ _).mpr ?_⟩
  · cases w
    · exact neg_neg_of_pos band.1
    exact band.2
  have pos := congrArg Front.x eq
  simp only [Front.rep, f, place, Cycle.Driver.End.Cell.position, Int.fract_add_intCast] at pos
  exact (orient_fract (!w) _ _).mp pos.symm

variable (a : p.Partition w x y E) {i : ℕ}

/-- In the oriented, truncated drawing the slow paths are precisely the
opposite signed family in the actual row, modulo integer translations. -/
theorem moving_snapshot (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i) :
    Same ((a.clock.paths i).map (snapshot (τ - (t + (p.period w).diagram.time
      (a.clock.stage i)))))
      (if w then (h.rows n τ).signedFronts (!w)
       else mirrorFronts ((h.rows n τ).signedFronts (!w))) := by
  let z := (h.driver n).endState
  let j := ((h.run n).stage τ).val
  have hj : j ≤ z.data.size := Nat.le_of_lt_succ ((h.run n).stage τ).isLt
  have elapsed : τ-t-(h.scene n).time j ∈ Ioo 0
      (PassageCap.span (h.scene n) (h.run n).last j) := z.stage_inside t (a.ordinary hi hτ)
  have read := z.observed fans.models fans.cone t hj (PassageWindow.family (!w)) elapsed
  rw [add_sub_cancel, Cycle.Driver.End.sliceAt, add_sub_cancel] at read
  unfold Clock.paths
  rw [a.stage hi hτ, sub_add_eq_sub_sub, p.period_diagram]
  cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true, Diagram.mirror_time,
    Diagram.truncate_time, Diagram.mirror_snapshot] <;>
    rw [Diagram.truncate_snapshot _ elapsed.2.le]
  · exact List.Perm.symm read.mirror
  exact List.Perm.symm read

private theorem boundary_strict (hi : i < a.grid.size) (z : Cut) :
    StrictMonoOn (fun u => p.curve w u z) (Icc (a.grid.cut i) (a.grid.cut (i+1))) :=
  fun _ hu _ hv lt => p.advance w z (a.grid.sub hi hu).1 lt (a.grid.sub hi hv).2

/-- At any interior observation every nonzero opposite-family term misses
both boundaries, for every lift. No exclusion at the time cuts is needed. -/
theorem moving_no_tie (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i))
    (j : Fin (h.rows n τ).m) (nz : (h.rows n τ).weight (!w) j ≠ 0)
    (u : ℤ) (z : Cut) (hz : z ∈ ({x,y} : Set Cut)) :
    orient w ((h.rows n τ).front j).x + u ≠ p.curve w τ z := by
  intro hit
  obtain ⟨d,cell,compare⟩ := order
  let c := p.division.cell d
  obtain ⟨l,hl,speed,site⟩ := opposite_label p w (cell τ hτ) j nz
  rw [← Int.fract_add_intCast _ u,hit] at site
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp site
  have atτ := sub_eq_iff_eq_add'.mp hk
  rcases compare z hz l hl k with lt | gt | eq
  · exact (lt τ hτ).ne' atτ
  · exact (gt τ hτ).ne atτ
  obtain ⟨v,hv,he⟩ := exists_between hτ.2
  have mem : v ∈ a.grid.cell i := ⟨hτ.1.trans hv,he⟩
  have rise : p.curve w τ z < p.curve w v z :=
    a.boundary_strict hi z (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self mem) hv
  have drop : orient w (c.coord l (v-t)) < orient w (c.coord l (τ-t)) := by
    have neg := mul_neg_of_neg_of_pos speed (sub_pos.mpr hv)
    cases w <;> simp only [orient, Bool.false_eq_true, ite_false, ite_true,
      Cycle.Driver.End.Cell.coord, c] at neg ⊢ <;> linarith only [neg]
  rw [eq τ hτ, eq v mem] at rise
  exact (add_lt_add_left drop (k : ℝ)).not_gt rise

private theorem cut_tests {l r : ℝ} {f g : ℝ → ℝ} (hτ : τ ∈ Ioo l r)
    (cf : ContinuousOn f (Icc l r)) (anti : StrictAntiOn f (Icc l r))
    (cg : Continuous g) (mono : MonotoneOn g (Icc l r))
    (miss : ∀ u ∈ Ioo l r, f u ≠ g u) :
    (f l ≤ g l ↔ f τ < g τ) ∧ (g r ≤ f r ↔ g τ < f τ) := by
  have no_cross {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ r)
      (before : g a < f a) (after : f b < g b) : False := by
    have cont : ContinuousOn (fun u => f u - g u) (Icc a b) :=
      (cf.sub cg.continuousOn).mono (Icc_subset_Icc ha hb)
    obtain ⟨u,hu,eq⟩ := intermediate_value_Ioo' hab cont
      (show (0 : ℝ) ∈ Ioo (f b - g b) (f a - g a) from
        ⟨sub_neg.mpr after,sub_pos.mpr before⟩)
    exact miss u (Ioo_subset_Ioo ha hb hu) (sub_eq_zero.mp eq)
  have left := left_mem_Icc.mpr (hτ.1.trans hτ.2).le
  have right := right_mem_Icc.mpr (hτ.1.trans hτ.2).le
  have mid := Ioo_subset_Icc_self hτ
  exact ⟨⟨fun h => (anti left mid hτ.1).trans_le (h.trans (mono left mid hτ.1.le)),
    fun h => le_of_not_gt fun bad => no_cross le_rfl hτ.1.le hτ.2.le bad h⟩,
    ⟨fun h => (mono mid right hτ.2.le).trans_lt (h.trans_lt (anti mid right hτ.2)),
    fun h => le_of_not_gt fun bad => no_cross hτ.1.le hτ.2.le le_rfl h bad⟩⟩

/-- Lift the no-tie test from a row entry to any copy of a clock path. -/
private theorem path_miss (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i)) {f : Track} (hf : f ∈ a.clock.paths i)
    (k : ℤ) {z : Cut} (hz : z ∈ ({x,y} : Set Cut)) :
    f.x (τ - (t + (p.period w).diagram.time (a.clock.stage i))) + k ≠ p.curve w τ z := by
  let u := τ - (t + (p.period w).diagram.time (a.clock.stage i))
  have mem : snapshot u f ∈ (a.clock.paths i).map (snapshot u) := List.mem_map_of_mem hf
  have hit := (List.Perm.mem_iff (a.moving_snapshot hi hτ)).mp
    (List.mem_map.mpr ⟨_,mem,rfl⟩)
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hit
  obtain ⟨j,nz,rfl⟩ := (oriented_mem _ _ _ g).mp hg
  have rep : Int.fract (orient w ((h.rows n τ).front j).x) = Int.fract (f.x u) :=
    congrArg Front.x eq
  intro tie
  rw [← Int.fract_add_intCast (f.x u) k, show f.x u + k = _ from tie] at rep
  obtain ⟨l,hl⟩ := Int.fract_eq_fract.mp rep.symm
  exact a.moving_no_tie hi hτ order j nz l z hz (sub_eq_iff_eq_add'.mp hl).symm

private theorem path_tests (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i)) {f : Track} (hf : f ∈ a.clock.paths i)
    (k : ℤ) {z : Cut} (hz : z ∈ ({x,y} : Set Cut)) :
    let X := f.x (τ - (t + (p.period w).diagram.time (a.clock.stage i))) + k
    (f.x (a.clock.depart i) + k ≤ p.curve w (a.grid.cut i) z ↔ X < p.curve w τ z) ∧
    (p.curve w (a.grid.cut (i+1)) z ≤ f.x (a.clock.arrive i) + k ↔ p.curve w τ z < X) := by
  let D := p.period w
  let o := t + D.diagram.time (a.clock.stage i)
  let T := PassageCap.span D.diagram D.n (a.clock.stage i)
  obtain ⟨v,hv,_,slow⟩ := D.travel.relative D.control.layout (a.clock.valid i hi) (-(k : ℝ))
  have rel : Relative v D.C T (fun u => f.x u - -(k : ℝ)) :=
    slow _ (List.mem_singleton_self _) f hf
  simp only [sub_neg_eq_add] at rel
  have sub : MapsTo (fun u => u-o) (Icc (a.grid.cut i) (a.grid.cut (i+1))) (Icc 0 T) :=
    fun _ hu => ⟨sub_nonneg.mpr ((a.clock.start i hi).trans hu.1),
      sub_le_iff_le_add'.mpr (hu.2.trans (a.clock.finish i hi))⟩
  refine cut_tests (f := fun u => f.x (u-o) + k) (g := fun u => p.curve w u z) hτ ?_ ?_
    (p.division.split_continuous w p.level t z) (a.boundary_strict hi z).monotoneOn
    (fun _ hu => a.path_miss hi hu order hf k hz)
  · exact rel.continuous.comp (continuous_id.sub continuous_const).continuousOn sub
  exact fun _ hu _ hr lt => rel.strictAnti hv (sub hu) (sub hr) (sub_lt_sub_right lt o)

section
variable {v δ : ℝ} (S : Strip a.grid v δ)
    (hL : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) x)
    (hR : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) y)
include hL hR

/-- The two weak cut tests select exactly the copies strictly inside at
one interior time. The auxiliary backward window drops out. -/
theorem moving_inside_iff (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i)) (q : Copy) :
    q ∈ ((a.clock.flights S (p.period w).travel).inside i).roster ↔
      q.1 < (a.clock.paths i).length ∧
      (track (a.clock.paths i) q.1).x (τ - (t + (p.period w).diagram.time
        (a.clock.stage i))) + q.2 ∈ Ioo (p.curve w τ x) (p.curve w τ y) := by
  rw [a.clock.inside_iff S _ (zero_le_one.trans (p.period w).control.one) hi,
    hR i hi.le, hL (i+1) hi]
  refine and_congr_right fun hj => ?_
  have hf := track_mem hj
  rw [(a.path_tests hi hτ order hf q.2 (z := y) (by simp)).1,
    (a.path_tests hi hτ order hf q.2 (z := x) (by simp)).2, mem_Ioo, and_comm]

end

private def movingTerm (l r : ℝ) (f : Front) :=
  if ∃ k : ℤ, f.x + k ∈ Ioo l r then |f.σ| else 0

private theorem term_rep (l r : ℝ) (f : Front) :
    movingTerm l r f.rep = movingTerm l r f := by
  have eq : (∃ k : ℤ, Int.fract f.x + k ∈ Ioo l r) ↔ ∃ k : ℤ, f.x + k ∈ Ioo l r := by
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k - ⌊f.x⌋, by rwa [Int.cast_sub, ← add_sub_assoc, add_sub_right_comm]⟩
    rintro ⟨k,hk⟩
    exact ⟨⌊f.x⌋ + k, by rwa [Int.cast_add, ← add_assoc, Int.fract_add_floor]⟩
  simp only [movingTerm, Front.rep, eq]

/-- Forgetting the shift gives a bijection onto the selected track numbers.
The open interval gives a unique shift even at width one. -/
private theorem total_snapshot (R : Row Copy) (fs : List Track) (u l r : ℝ)
    (short : r - l ≤ 1)
    (mem : ∀ q, q ∈ R.roster ↔ q.1 < fs.length ∧ (track fs q.1).x u + q.2 ∈ Ioo l r)
    (amp : ∀ q, R.amp q = |(track fs q.1).σ|) :
    R.total = ((fs.map (snapshot u)).map (movingTerm l r)).sum := by
  have shift {x : ℝ} {k : ℤ} (hk : x + k ∈ Ioo l r) : ⌊r - x⌋ = k :=
    Int.floor_eq_iff.mpr ⟨by linarith only [hk.2], by linarith only [hk.1, short]⟩
  rw [Row.total, List.map_map, ← sum_tracks]
  change _ = ∑ j ∈ Finset.range fs.length,
    if ∃ k : ℤ, (track fs j).x u + k ∈ Ioo l r then |(track fs j).σ| else 0
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ (fun q _ => amp q)
  · intro q hq
    obtain ⟨hj,hk⟩ := (mem q).mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,q.2,hk⟩
  · rintro ⟨i,k⟩ hi ⟨j,m⟩ hj (rfl : i = j)
    have eq : k = m := (shift ((mem _).mp hi).2).symm.trans (shift ((mem _).mp hj).2)
    rw [eq]
  intro j hj
  obtain ⟨hj,k,hk⟩ := Finset.mem_filter.mp hj
  exact ⟨⟨j,k⟩,(mem _).mpr ⟨Finset.mem_range.mp hj,hk⟩,rfl⟩

private theorem sum_ordinary {fs : List Front} (row : RunInput.Row) (w b : Bool) (l r : ℝ)
    (same : Same fs (if w then row.signedFronts b else mirrorFronts (row.signedFronts b))) :
    (fs.map (movingTerm l r)).sum =
      ∑ j : Fin row.m, if ∃ k : ℤ, orient w (row.front j).x + k ∈ Ioo l r
        then |row.weight b j| else 0 := by
  let F (f : Front) := movingTerm l r ⟨orient w f.x, f.σ⟩
  have rep := (List.Perm.map (movingTerm l r) same).sum_eq
  simp only [List.map_map, Function.comp_def, term_rep] at rep
  have reflect (s : List Front) :
      ((if w then s else mirrorFronts s).map (movingTerm l r)).sum = (s.map F).sum := by
    cases w
    · simp only [Bool.false_eq_true, ite_false, mirrorFronts, List.map_reverse, List.map_map]
      exact (List.reverse_perm _).sum_eq
    rfl
  refine rep.trans ((reflect _).trans ?_)
  have keep (f : Front) : (if f.σ ≠ 0 then F f else 0) = F f := by
    by_cases hz : f.σ = 0
    · simp [F, movingTerm, hz]
    exact ite_eq_left hz
  let s := List.ofFn fun j => (⟨(row.front j).x, row.weight b j⟩ : Front)
  have eq := List.sum_map_ite (fun f : Front => f.σ ≠ 0) F (fun _ => 0) s
  simp only [keep, List.sum_map_zero, add_zero, s, List.map_ofFn, List.sum_ofFn,
    Function.comp_def] at eq
  exact eq.symm

/-- The moving total in the sound readout, evaluated on any one ordinary
row of this cell. Each physical front contributes at most once. -/
theorem moving_total {I : Piece} (a : p.Partition w I.1 I.2 E)
    {i : ℕ} (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w I.1 I.2 (a.grid.cell i)) (short : Short I)
    {v δ : ℝ} (S : Strip a.grid v δ)
    (hL : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) I.1)
    (hR : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) I.2) :
    ((a.clock.flights S (p.period w).travel).inside i).total =
      ∑ j : Fin (h.rows n τ).m,
        if ∃ k : ℤ, orient w ((h.rows n τ).front j).x + k ∈
            Ioo (p.curve w τ I.1) (p.curve w τ I.2)
        then |(h.rows n τ).weight (!w) j| else 0 := by
  refine Eq.trans ?_ (sum_ordinary _ _ _ _ _ (a.moving_snapshot hi hτ))
  exact total_snapshot _ _ _ _ _ (p.order w short τ).2.2.2
    (a.moving_inside_iff S hL hR hi hτ order) (fun _ => rfl)

end UnitRuns.Full.CutPair.Partition
end PeriodicEuler
end
end
