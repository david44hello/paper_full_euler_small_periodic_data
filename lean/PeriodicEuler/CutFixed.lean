-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutClock

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open Crossings PrefixLink.CrossingGeometry
open InitialBoundary (orient)
open Backward (Cut)
open Localize Width Width.LiveTransit Width.TransitRows
set_option autoImplicit false

namespace UnitRuns.Full.CutPair.Partition

/-- Reflect positions before taking representatives. The contact roster
omits the zero jumps, which contribute zero to every site. -/
private theorem contact_site (r : RunInput.Row) (w : Bool) (y : ℝ) :
    site (if w then ContactRoster.contacts r else mirrorFronts (ContactRoster.contacts r)) y =
      ∑ j : Fin r.m, if Int.fract (orient w (r.front j).x) = y
        then RunInput.contact (r.front j) else 0 := by
  let g (f : Front) := if Int.fract (orient w f.x) = y then |f.σ| else 0
  have read (l : List Front) :
      site (if w then l else mirrorFronts l) y = (l.map g).sum := by
    cases w
    · simp only [Bool.false_eq_true, ite_false, site, mirrorFronts, List.map_reverse, List.map_map]
      exact (List.reverse_perm _).sum_eq
    rfl
  have zero (f : Front) : (if f.σ ≠ 0 then g f else 0) = g f := by
    by_cases hz : f.σ = 0
    · simp [g,hz]
    exact ite_eq_left hz
  have mass (f : FrontConvergence.Front) : |Drift.stationary f| = RunInput.contact f := by
    cases hf : f.kind <;> simp [Drift.stationary,RunInput.contact,hf]
  let row := List.ofFn fun j => (⟨(r.front j).x, Drift.stationary (r.front j)⟩ : Front)
  have sum := List.sum_map_ite (fun f : Front => f.σ ≠ 0) g (fun _ => 0) row
  rw [read]
  simp only [zero,List.sum_map_zero,add_zero] at sum
  simpa only [row,List.map_ofFn,List.sum_ofFn,Function.comp_def,g,mass,
    ContactRoster.contacts] using sum.symm

/-- At a nonzero site the clock locates the copy by its integer shift.
On a short open interval there is at most one such shift for each front. -/
private theorem sum_at_sample {d : Diagram} {n i : ℕ} {s b v δ l r : ℝ}
    {g : Grid s b} (c : Clock d n g) (S : Strip g v δ) (hi : i < g.size)
    {ι : Type} [Fintype ι] (x weight : ι → ℝ)
    (nonneg : ∀ j, 0 ≤ weight j)
    (read : ∀ y, site (d.stage (c.stage i) .contact) y =
      ∑ j, if Int.fract (x j) = y then weight j else 0)
    (short : r ≤ l+1)
    (inside : ∀ j, weight j ≠ 0 → ∀ k : ℤ,
      x j + k ∈ Icc (S.L (i+1)) (S.R i) ↔ x j + k ∈ Ioo l r) :
    (∑ q ∈ (c.stationary S).active i, |(c.stationary S).σ i q.1|) =
      ∑ j, if ∃ k : ℤ, x j + k ∈ Ioo l r then weight j else 0 := by
  have amp (q : Stationary.Copy ℝ) :
      |(c.stationary S).σ i q.1| = ∑ j, if Int.fract (x j) = q.1 then weight j else 0 := by
    simp only [Clock.stationary,ite_eq_left hi,abs_of_nonneg (site_nonneg _ _)]
    exact read _
  simp_rw [amp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases nz : weight j = 0
  · simp [nz]
  have live : site (d.stage (c.stage i) .contact) (Int.fract (x j)) ≠ 0 := by
    rw [read, ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun b _ => ite_nonneg (nonneg b) le_rfl)]
    exact fun h => nz (by simpa using h j (Finset.mem_univ _))
  have floor {a : ℤ} (ha : x j + a ∈ Ioo l r) : ⌊r - x j⌋ = a := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith only [ha.1,ha.2,short]
  have lift (a : ℤ) : Int.fract (x j) + a = x j + ((a - ⌊x j⌋ : ℤ) : ℝ) := by
    rw [Int.fract,Int.cast_sub]
    ring
  have hit (q : Stationary.Copy ℝ) (hq : q ∈ (c.stationary S).active i)
      (eq : Int.fract (x j) = q.1) :
      x j + ((q.2 - ⌊x j⌋ : ℤ) : ℝ) ∈ Ioo l r := by
    apply (inside j nz _).mp
    rw [← lift,eq]
    exact (((c.stationary S).active_iff hi q).mp hq).2
  split
  · rename_i he
    obtain ⟨a,ha⟩ := he
    let q : Stationary.Copy ℝ := ⟨Int.fract (x j),a + ⌊x j⌋⟩
    have mem : q ∈ (c.stationary S).active i := by
      refine (Finset.mem_filter.mp ((c.active_iff S hi q).mpr ⟨?_,live⟩)).1
      change Int.fract (x j) + ((a + ⌊x j⌋ : ℤ) : ℝ) ∈ _
      rw [lift,add_sub_cancel_right]
      exact (inside j nz a).mpr ha
    rw [Finset.sum_eq_single_of_mem q mem,ite_eq_left (show Int.fract (x j) = q.1 from rfl)]
    rintro ⟨y,k⟩ hk ne
    apply ite_eq_right
    intro eq
    have same : k - ⌊x j⌋ = a := (floor (hit _ hk eq)).symm.trans (floor ha)
    exact ne (by change Int.fract (x j) = y at eq; rw [← eq,sub_eq_iff_eq_add.mp same])
  · rename_i none
    exact Finset.sum_eq_zero fun q hq => ite_eq_right fun eq => none ⟨_,hit q hq eq⟩

/-- For an advancing boundary, persistent equality with a fixed site
would force equal values at the two cuts. A one-sided comparison extends
weakly to each cut, including an arrival exactly at that cut. -/
private theorem fixed_comparison {l r τ X : ℝ} {f : ℝ → ℝ}
    (hτ : τ ∈ Ioo l r) (cont : Continuous f) (step : f l < f r)
    (order : (∀ u ∈ Ioo l r, X < f u) ∨ (∀ u ∈ Ioo l r, f u < X) ∨
      (∀ u ∈ Ioo l r, f u = X)) :
    X ≠ f τ ∧ (f τ < X ↔ f r ≤ X) ∧ (X < f τ ↔ X ≤ f l) := by
  have lt := hτ.1.trans hτ.2
  have left : l ∈ closure (Ioo l r) := by rw [closure_Ioo lt.ne]; exact left_mem_Icc.mpr lt.le
  have right : r ∈ closure (Ioo l r) := by rw [closure_Ioo lt.ne]; exact right_mem_Icc.mpr lt.le
  have lo (le : ∀ u ∈ Ioo l r, X ≤ f u) : X ≤ f l :=
    le_on_closure le continuousOn_const cont.continuousOn left
  have hi (le : ∀ u ∈ Ioo l r, f u ≤ X) : f r ≤ X :=
    le_on_closure le cont.continuousOn continuousOn_const right
  rcases order with a | a | a
  · have le := lo fun u hu => (a u hu).le
    exact ⟨(a τ hτ).ne,iff_of_false (a τ hτ).not_gt (le.trans_lt step).not_ge,
      iff_of_true (a τ hτ) le⟩
  · have le := hi fun u hu => (a u hu).le
    exact ⟨(a τ hτ).ne',iff_of_true (a τ hτ) le,
      iff_of_false (a τ hτ).not_gt (step.trans_le le).not_ge⟩
  exact (step.not_ge ((hi fun u hu => (a u hu).le).trans (lo fun u hu => (a u hu).ge))).elim

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.CutPair n e} {w : Bool} {x y z : Cut} {τ : ℝ} {E : Set ℝ}
    (a : p.Partition w x y E) {i : ℕ}

private theorem stage_site (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i) (Y : ℝ) :
    site ((p.period w).diagram.stage (a.clock.stage i) .contact) Y =
      ∑ j : Fin (h.rows n τ).m, if Int.fract (orient w ((h.rows n τ).front j).x) = Y
        then RunInput.contact ((h.rows n τ).front j) else 0 := by
  have same := (h.driver n).endState.contacts t fans (a.ordinary hi hτ)
  rw [a.stage hi hτ,← contact_site,p.period_diagram]
  cases w
  · exact site_same same.mirror _
  exact site_same same _

/-- Every split trajectory advances on a positive cell, including the last cell. -/
theorem boundary_advance (hi : i < a.grid.size) (pos : a.grid.cut i < a.grid.cut (i+1))
    (z : Cut) : p.curve w (a.grid.cut i) z < p.curve w (a.grid.cut (i+1)) z :=
  p.advance w z (a.grid.first.ge.trans (a.grid.mono (Nat.zero_le i))) pos
    ((a.grid.mono hi).trans a.grid.last.le)

variable {j : Fin (h.rows n τ).m}

private theorem contact_speed (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (kind : ((h.rows n τ).front j).kind = .contact) :
    ((h.rows n τ).front j).speed = 0 := by
  have ht := (h.slabPath_ordinary n (a.ordinary hi hτ)).1
  let path := h.slabPath n
  have valid := ((path.data τ (Ioo_subset_Icc_self ht)).certify fans.standard
    path.coeff path.room path.sub j).valid
  simp only [FrontConvergence.Front.Valid,kind] at valid
  exact valid.1

/-- The row representative and the forward cell coordinate need only
agree modulo one. For a fixed front the same translate works throughout
the cell, including in the reflected orientation. -/
private theorem contact_comparison (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i))
    (kind : ((h.rows n τ).front j).kind = .contact) (d : ℤ)
    (hz : z ∈ ({x,y} : Set Cut)) :
    let X := orient w ((h.rows n τ).front j).x + d
    X ≠ p.curve w τ z ∧
      (p.curve w τ z < X ↔ p.curve w (a.grid.cut (i+1)) z ≤ X) ∧
      (X < p.curve w τ z ↔ X ≤ p.curve w (a.grid.cut i) z) := by
  apply fixed_comparison (f := fun u => p.curve w u z) hτ
    (p.division.split_continuous w p.level t z) (a.boundary_advance hi (hτ.1.trans hτ.2) z)
  obtain ⟨m,cell,compare⟩ := order
  let c := p.division.cell m
  let labels : Cycle.GapRow ((c.f.F.withSpeeds c.f.v).move (τ-t-c.f.u)) c.f.x.entries
      (h.rows n τ) := by
    simpa only [add_sub_cancel] using c.physicalGapLabels (cell τ hτ) t fans
  let l := (labels.label j).val
  have speed : c.f.v l = 0 := (labels.speed j).symm.trans (a.contact_speed hi hτ kind)
  obtain ⟨b,eq⟩ := Cycle.Driver.End.Cell.row_pos_coord (c := c) labels (j,0)
  have eq' (u : ℝ) : ((h.rows n τ).front j).x = c.coord l (u-t) + b := by
    change LocalFans.pos _ (j,0) 0 = c.coord l (τ-t) + b at eq
    simpa only [LocalFans.pos,Int.cast_zero,add_zero,mul_zero,
      Cycle.Driver.End.Cell.coord,speed,zero_mul] using eq
  let shift := (if w then b else -b) + d
  have fixed (u : ℝ) :
      (if w then c.coord l (u-t) else -c.coord l (u-t)) + shift =
        orient w ((h.rows n τ).front j).x + d := by
    rw [eq' u]
    cases w <;> simp [orient,shift] <;> ring
  dsimp only [c] at fixed
  simpa only [fixed, Grid.cell] using compare z hz l (labels.label j).property shift

/-- No integer copy of an actual contact can coincide with either edge
at an interior observation. This includes contacts of zero strength. -/
theorem contact_ne (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i))
    (kind : ((h.rows n τ).front j).kind = .contact) (d : ℤ) :
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ x ∧
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ y :=
  ⟨(a.contact_comparison hi hτ order kind d (z := x) (by simp)).1,
    (a.contact_comparison hi hτ order kind d (z := y) (by simp)).1⟩

private theorem kind_of_contact {f : FrontConvergence.Front} (nz : RunInput.contact f ≠ 0) :
    f.kind = .contact := by
  cases hf : f.kind <;> simp_all [RunInput.contact]

/-- The nonzero summands are independent of both inclusion flags. -/
theorem contact_ne_of_ne_zero (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i))
    (nz : RunInput.contact ((h.rows n τ).front j) ≠ 0) (d : ℤ) :
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ x ∧
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ y :=
  a.contact_ne hi hτ order (kind_of_contact nz) d

variable {v δ : ℝ}

/-- A stationary front belongs to the closed transit window precisely
when it lies strictly inside the strip at the sample. -/
theorem contact_active_iff (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i)) (S : Strip a.grid v δ)
    (left : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) x)
    (right : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) y)
    (kind : ((h.rows n τ).front j).kind = .contact) (d : ℤ) :
    orient w ((h.rows n τ).front j).x + d ∈ Icc (S.L (i+1)) (S.R i) ↔
      orient w ((h.rows n τ).front j).x + d ∈ Ioo (p.curve w τ x) (p.curve w τ y) := by
  rw [mem_Icc,mem_Ioo,left (i+1) hi,right i hi.le]
  exact and_congr (a.contact_comparison hi hτ order kind d (z := x) (by simp)).2.1.symm
    (a.contact_comparison hi hτ order kind d (z := y) (by simp)).2.2.symm

variable {I : Piece}

/-- The stationary sum in Clock.Readout.contact, read on a single actual
row of this slot. Only agreement at the grid cuts is required of the strip. -/
theorem stationary_sum (a : p.Partition w I.1 I.2 E)
    (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w I.1 I.2 (a.grid.cell i)) (short : Short I)
    (S : Strip a.grid v δ)
    (left : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) I.1)
    (right : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) I.2) :
    (∑ q ∈ (a.clock.stationary S).active i, |(a.clock.stationary S).σ i q.1|) =
      ∑ j : Fin (h.rows n τ).m,
        if ∃ k : ℤ, orient w ((h.rows n τ).front j).x + k ∈
            Ioo (p.curve w τ I.1) (p.curve w τ I.2)
        then RunInput.contact ((h.rows n τ).front j) else 0 := by
  refine sum_at_sample a.clock S hi (fun j => orient w ((h.rows n τ).front j).x)
    (fun j => RunInput.contact ((h.rows n τ).front j)) ?_ (a.stage_site hi hτ) ?_ ?_
  · intro j
    unfold RunInput.contact
    split <;> first | exact le_rfl | exact abs_nonneg _
  · exact sub_le_iff_le_add'.mp (p.order w short τ).2.2.2
  · intro j nz d
    exact a.contact_active_iff hi hτ order S left right (kind_of_contact nz) d

end UnitRuns.Full.CutPair.Partition
end PeriodicEuler
end
end
