-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotSorted
public import PeriodicEuler.StripBreaks

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
open Localize
open LocalFans (pos)
set_option autoImplicit false

namespace Cycle.Driver.End.Cell

variable {G : Gas} {base : State} {m : GasSolver G base} {U : Profile}
    {P : Sampling.Plan m.F U} {j : ℕ} {D : Driver m P j} {z : D.End}
    {l r t u : ℝ} {c : Cell z l r} {f g : ℝ → ℝ}

/-- A physical trajectory in absolute time, with its integer translate fixed. -/
private def LiftLine (c : Cell z l r) (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ i ∈ c.f.F.labels, ∃ k : ℤ, f = fun v => c.coord i (v-t) + k

/-- The row at any interior time enumerates exactly the same lines. Its
choice of period cut need not agree with the one used in the cell. -/
private theorem liftLine_iff {L : LineSolver G base} (fans : LineModels L)
    (hu : u-t ∈ Ioo l r) :
    c.LiftLine t f ↔ ∃ q : LocalFans.Lift (z.physicalRows t fans u),
      f = fun v => pos _ q (v-u) := by
  let labels : GapRow ((c.f.F.withSpeeds c.f.v).move (u-t-c.f.u)) c.f.x.entries
      (z.physicalRows t fans u) := by
    simpa only [add_sub_cancel] using c.physicalGapLabels hu t fans
  have travel (q : LocalFans.Lift (z.physicalRows t fans u)) (i : ℕ) (k : ℤ)
      (label : (labels.label q.1).val = i) (hit : pos _ q 0 = c.coord i (u-t) + k) :
      (fun v => pos _ q (v-u)) = fun v => c.coord i (v-t) + k := by
    have speed : ((z.physicalRows t fans u).front q.1).speed = c.f.v i := by
      rw [← label]
      exact labels.speed q.1
    funext v
    simp only [pos, mul_zero, add_zero] at hit ⊢
    rw [hit, speed]
    unfold coord
    ring
  constructor
  · rintro ⟨i,hi,k,rfl⟩
    obtain ⟨q,label,hit⟩ := coord_row_pos (c := c) labels hi k
    exact ⟨q,(travel q i k label hit).symm⟩
  rintro ⟨q,rfl⟩
  obtain ⟨k,hit⟩ := row_pos_coord (c := c) labels q
  exact ⟨_,(labels.label q.1).property,k,travel q _ k rfl hit⟩

/-- A meeting in the open cell fixes first the label modulo the period,
then the integer copy. Distinct lines may meet at a landing time. -/
private theorem LiftLine.eq_of_hit (hf : c.LiftLine t f) (hg : c.LiftLine t g)
    (hu : u-t ∈ Ioo l r) (hit : f u = g u) : f = g := by
  obtain ⟨i,hi,k,rfl⟩ := hf
  obtain ⟨j,hj,a,rfl⟩ := hg
  have start := sub_pos.mpr (c.left.trans_lt hu.1)
  have stop := sub_lt_iff_lt_add'.mpr (hu.2.trans_le c.right)
  have same : i = j := by
    apply c.f.tune.adjustment.regular.separated.injective
      (c.f.clear _ stop _ ⟨start,le_rfl⟩) hi hj
    have sites := congrArg Int.fract hit
    simp only [Int.fract_add_intCast, coord_site hi, coord_site hj] at sites
    exact sites
  subst j
  have copy : (k : ℝ) = a := add_left_cancel hit
  simp only [copy]

end Cycle.Driver.End.Cell

namespace Width.GridRegular.SlotSorted

private theorem carry_le {l r τ u : ℝ} {f g : ℝ → ℝ}
    (hτ : τ ∈ Ioo l r) (hu : u ∈ Ioo l r)
    (hf : Continuous f) (hg : Continuous g)
    (tie : ∀ v ∈ Ioo l r, f v = g v → f u = g u) (le : f τ ≤ g τ) :
    f u ≤ g u := by
  by_contra! bad
  obtain ⟨v,hv,eq⟩ := isPreconnected_Ioo.intermediate_value₂ hτ hu
    hf.continuousOn hg.continuousOn le bad.le
  exact bad.ne' (tie v hv eq)

/-- Transport the sample geometry through an interval on which every row
lift comes from a sample lift and every tie with a cut persists. The two
outer cuts must also be ordered when no fronts are selected. -/
theorem travel {R : OneStep.Run} {rows : ℝ → RunInput.Row} {l r τ a b v₀ v₁ : ℝ}
    {keepLo keepHi : Prop} (d : SlotSorted R τ (rows τ) a b v₀ v₁ keepLo keepHi)
    (hτ : τ ∈ Ioo l r)
    (outer : ∀ u ∈ Ioo l r, d.p.pos u 0 ≤ d.p.pos u (d.p.n+1))
    (cover : ∀ u ∈ Ioo l r, ∀ q : LocalFans.Lift (rows u),
      ∃ q' : LocalFans.Lift (rows τ), pos _ q 0 = pos _ q' (u-τ))
    (tie : ∀ q : LocalFans.Lift (rows τ), ∀ i ≤ d.p.n+1, ∀ v ∈ Ioo l r,
      pos _ q (v-τ) = d.p.pos v i → ∀ u ∈ Ioo l r, pos _ q (u-τ) = d.p.pos u i) :
    (∀ u ∈ Icc l r, ∀ i < d.p.n+1, d.p.pos u i ≤ d.p.pos u (i+1)) ∧
    (∀ u ∈ Ioo l r, ∀ i < d.p.n+1, ∀ q : LocalFans.Lift (rows u),
      pos _ q 0 ∉ Ioo (d.p.pos u i) (d.p.pos u (i+1))) := by
  have cont (i) : Continuous (fun u => d.p.pos u i) := by unfold Subflight.pos; fun_prop
  have compare (u) (hu : u ∈ Ioo l r) (q : LocalFans.Lift (rows τ)) (i) (hi : i ≤ d.p.n+1) :
      (pos _ q 0 ≤ d.p.pos τ i → pos _ q (u-τ) ≤ d.p.pos u i) ∧
      (d.p.pos τ i ≤ pos _ q 0 → d.p.pos u i ≤ pos _ q (u-τ)) := by
    have line : Continuous (fun z => pos _ q (z-τ)) := by unfold pos; fun_prop
    constructor
    · simpa only [sub_self] using carry_le hτ hu line (cont i)
        (fun v hv eq => tie q i hi v hv eq u hu)
    · simpa only [sub_self] using carry_le hτ hu (cont i) line
        (fun v hv eq => (tie q i hi v hv eq.symm u hu).symm)
  have ordered (u) (hu : u ∈ Ioo l r) (i) (hi : i < d.p.n+1) :
      d.p.pos u i ≤ d.p.pos u (i+1) := by
    cases i with
    | zero =>
      by_cases hn : 0 < d.p.n
      · let j : Fin d.p.n := ⟨0,hn⟩
        have step := (compare u hu (d.e j) 0 (Nat.zero_le _)).2
        rw [d.place, ← d.front_at u] at step
        exact step (d.order 0 hi)
      simpa only [Nat.eq_zero_of_not_pos hn] using outer u hu
    | succ i =>
      let j : Fin d.p.n := ⟨i,by omega⟩
      have step := (compare u hu (d.e j) (i+1+1) hi).1
      rw [d.place, ← d.front_at u] at step
      exact step (d.order (i+1) hi)
  constructor
  · intro u hu i hi
    have closed := isClosed_le (cont i) (cont (i+1))
    have incl : closure (Ioo l r) ⊆ {z | d.p.pos z i ≤ d.p.pos z (i+1)} :=
      closure_minimal (fun z hz => ordered z hz i hi) closed
    rw [closure_Ioo (hτ.1.trans hτ.2).ne] at incl
    exact incl hu
  intro u hu i hi q inside
  obtain ⟨q',eq⟩ := cover u hu q
  rw [eq] at inside
  exact d.clear i hi q' ⟨lt_of_not_ge fun le => inside.1.not_ge ((compare u hu q' i hi.le).1 le),
    lt_of_not_ge fun le => inside.2.not_ge ((compare u hu q' (i+1) hi).2 le)⟩

end Width.GridRegular.SlotSorted

namespace UnitRuns.Full.EndPoint
open Width Width.GridRegular

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.EndPoint n e} {w : Bool} {x y : ℝ} {E I : Set ℝ}

/-- In physical coordinates a reflected comparison negates the whole
lift, including the translation. A hit persists everywhere in the slot. -/
private theorem StripOrder.physical (order : p.StripOrder w x y I) :
    ∃ j : Fin p.division.grid.size, (∀ u ∈ I, u-t ∈ p.division.grid.cell j) ∧
      ∀ f, (p.division.cell j).LiftLine t f → ∀ z ∈ ({x,y} : Set ℝ),
      ∀ v ∈ I, ∀ u ∈ I,
        f v = (if w then p.curve w v z else -p.curve w v z) →
        f u = (if w then p.curve w u z else -p.curve w u z) := by
  obtain ⟨j,cell,compare⟩ := order
  refine ⟨j,cell,?_⟩
  rintro _ ⟨i,hi,a,rfl⟩ z hz v hv u hu
  let q (r : ℝ) := if w then (p.division.cell j).coord i (r-t)
    else -(p.division.cell j).coord i (r-t)
  have tie (k : ℤ) (hit : p.curve w v z = q v + k) : p.curve w u z = q u + k := by
    rcases compare z hz i hi k with lt | gt | eq
    · exact ((lt v hv).ne' hit).elim
    · exact ((gt v hv).ne hit).elim
    exact eq u hu
  cases w
  · specialize tie (-a)
    simp only [q,Bool.false_eq_true,ite_false,Int.cast_neg,← neg_add] at tie ⊢
    intro hit
    apply neg_injective
    rw [neg_neg]
    exact (tie (by rw [hit,neg_neg])).symm
  · exact fun hit => (tie a hit.symm).symm

/-- One sorted ordinary row determines the whole physical slot. The
sample itself witnesses positive duration. Only the two endpoint laws
are needed to turn its placement into a witness for the path. -/
theorem Partition.slot_of_sorted (a : p.Partition w x y E) {i : ℕ} (hi : i < a.grid.size)
    (order : p.StripOrder w x y (a.grid.cell i)) {τ : ℝ} (hτ : τ ∈ a.grid.cell i)
    {loPos hiPos v₀ v₁ : ℝ} {keepLo keepHi : Prop}
    (d : SlotSorted (h.run n) τ (h.rows n τ) loPos hiPos v₀ v₁ keepLo keepHi)
    (ends : ∀ u ∈ Icc (a.grid.cut i) (a.grid.cut (i+1)),
      d.p.pos u 0 = (if w then p.curve w u x else -p.curve w u y) ∧
      d.p.pos u (d.p.n+1) = (if w then p.curve w u y else -p.curve w u x))
    (xy : x ≤ y)
    (left : End G (h.rows n τ) w (d.p.state 0) v₀)
    (right : End G (h.rows n τ) w (d.p.state d.p.n) v₁) :
    Slot (h.slabPath n) w d.p (a.grid.cut i) (a.grid.cut (i+1)) := by
  obtain ⟨j,cell,boundary⟩ := order.physical
  let c := p.division.cell j
  have lines (u) (hu : u ∈ a.grid.cell i) (f : ℝ → ℝ) :
      c.LiftLine t f ↔ ∃ q : LocalFans.Lift (h.rows n u), f = fun v => pos _ q (v-u) :=
    Cycle.Driver.End.Cell.liftLine_iff (c := c) fans (cell u hu)
  have outer (u) (hu : u ∈ a.grid.cell i) : d.p.pos u 0 ≤ d.p.pos u (d.p.n+1) := by
    obtain ⟨first,last⟩ := ends u (Ioo_subset_Icc_self hu)
    rw [first,last]
    have mono := (p.lift w u).mono xy
    cases w
    · exact neg_le_neg mono
    · exact mono
  have cover (u) (hu : u ∈ a.grid.cell i) (q : LocalFans.Lift (h.rows n u)) :
      ∃ q' : LocalFans.Lift (h.rows n τ), pos _ q 0 = pos _ q' (u-τ) := by
    have line := (lines u hu (fun v => pos _ q (v-u))).mpr ⟨q,rfl⟩
    obtain ⟨q',eq⟩ := (lines τ hτ _).mp line
    exact ⟨q',by simpa only [sub_self] using congrFun eq u⟩
  have tie (q : LocalFans.Lift (h.rows n τ)) (m : ℕ) (hm : m ≤ d.p.n+1)
      (v) (hv : v ∈ a.grid.cell i) (hit : pos _ q (v-τ) = d.p.pos v m)
      (u) (hu : u ∈ a.grid.cell i) : pos _ q (u-τ) = d.p.pos u m := by
    have line := (lines τ hτ (fun z => pos _ q (z-τ))).mpr ⟨q,rfl⟩
    have atX := boundary _ line x (by simp) v hv u hu
    have atY := boundary _ line y (by simp) v hv u hu
    obtain ⟨lv,rv⟩ := ends v (Ioo_subset_Icc_self hv)
    obtain ⟨lu,ru⟩ := ends u (Ioo_subset_Icc_self hu)
    by_cases low : m = 0
    · rw [low,lv] at hit
      rw [low,lu]
      split_ifs at hit atX atY ⊢
      · exact atX hit
      · exact atY hit
    by_cases high : m = d.p.n+1
    · rw [high,rv] at hit
      rw [high,ru]
      split_ifs at hit atX atY ⊢
      · exact atY hit
      · exact atX hit
    let k : Fin d.p.n := ⟨m-1,by omega⟩
    have mk : m = k.val+1 := by dsimp [k]; omega
    have front : c.LiftLine t (fun z => d.p.pos z m) := by
      refine (lines τ hτ _).mpr ⟨d.e k,?_⟩
      funext z
      rw [mk,d.front_at]
    exact congrFun (line.eq_of_hit front (cell v hv) hit) u
  obtain ⟨ordered,clear⟩ := d.travel (rows := h.rows n) hτ outer cover tie
  have duration := hτ.1.trans hτ.2
  exact ⟨ordered _ (left_mem_Icc.mpr duration.le),ordered _ (right_mem_Icc.mpr duration.le),
    fun u hu _ => clear u hu,τ,hτ,(a.clear i hi τ hτ).1,⟨d.placed left right⟩⟩

end UnitRuns.Full.EndPoint
end PeriodicEuler
end
end
