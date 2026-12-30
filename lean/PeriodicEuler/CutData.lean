-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutClock
public import PeriodicEuler.CutBreaks
public import PeriodicEuler.CutChoice
public import PeriodicEuler.CutFixed
public import PeriodicEuler.CutMoving
public import PeriodicEuler.CutCells
public import PeriodicEuler.CutPrincipal

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Width Localize
open Backward (Cut)
set_option autoImplicit false
namespace UnitRuns.Full

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k e : ℝ} {n : ℕ} {w : Bool} {x y : Cut} {E : Set ℝ}
    {h : Full s U t b k}

namespace CutPair
open GridRegular (orient)
open JointChoice (plan)
variable {p : h.CutPair n e} {I : Piece}

/-- Ordinary principal amount on the actual lifted row between the two
moving tips. The integer translate is chosen after orientation. -/
def amount (p : h.CutPair n e) (w : Bool) (I : Piece) (v : ℝ) :=
  ∑ j : Fin (h.rows n v).m,
    if ∃ k : ℤ, Backward.Inside (p.split w v I.1) (p.split w v I.2)
      (InitialBoundary.orient w ((h.rows n v).front j).x + k)
    then |(h.rows n v).weight w j| else 0

private theorem lift_iff (w : Bool) (x : ℝ) (P Q : ℝ → Prop)
    (agree : ∀ k : ℤ, P (x + k) ↔ Q (InitialBoundary.orient w (x + k))) :
    (∃ k : ℤ, P (x + k)) ↔ ∃ k : ℤ, Q (InitialBoundary.orient w x + k) := by
  rw [exists_congr agree]
  cases w
  · constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨-k,?_⟩ <;>
      simpa only [InitialBoundary.orient,Bool.false_eq_true,ite_false,Int.cast_neg,
        neg_add_rev,neg_neg,add_comm] using hk
  · rfl

private theorem orient_twice (w : Bool) (x : ℝ) :
    (if w then InitialBoundary.orient w x else -InitialBoundary.orient w x) = x := by
  cases w <;> simp [InitialBoundary.orient]


theorem SlotChoice.total {a : p.Partition w I.1 I.2 E} {i : ℕ} {τ V W : ℝ}
    (c : SlotChoice a i τ V W) (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i) :
    (orient base w c.d.p).toRow.Vw = p.amount w I τ := by
  have time := h.slabPath_ordinary n (a.ordinary hi hτ)
  have signed := ((h.slabPath n).data τ (Ioo_subset_Icc_self time.1)).signed
  rw [c.d.Vw_eq_sum base w signed,amount]
  refine Finset.sum_congr rfl fun j _ =>
    if_congr (lift_iff w ((h.rows n τ).front j).x _ _ ?_) rfl rfl
  intro k
  rw [← c.eligible,orient_twice]

namespace Partition
variable (a : p.Partition w I.1 I.2 E)

variable (data : ∀ i, a.Positive (I := I) i → PlacedSlot (I := I) a i)

def spatial (i : ℕ) : Width.Subflight :=
  if hi : a.Positive (I := I) i then (data i hi).choice.d.p
  else ⟨0,fun _ => base,fun _ => 0,fun _ => 0,fun _ => .nonphysical,fun _ => false⟩

theorem spatial_eq {i : ℕ} (hi : a.Positive (I := I) i) :
    a.spatial data i = (data i hi).choice.d.p :=
  dite_eq_left hi

def cells : p.Cells w I where
  cuts := E
  partition := a
  flight := a.spatial data
  atCuts := fun _ => ⟨0,fun _ => base,fun _ => .nonphysical⟩
  slot i hi pos := by
    rw [a.spatial_eq data ⟨hi,pos⟩]
    exact (data i ⟨hi,pos⟩).choice.slot
  ends i hi pos := by
    rw [a.spatial_eq data ⟨hi,pos⟩]
    exact (data i ⟨hi,pos⟩).choice.ends

variable (short : Short I)

include short in
theorem readout (S : Width.TransitRows.Strip a.grid s.chart.cMin
    (sSup (p.width w I '' Icc t p.finish)))
    (left : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) I.1)
    (right : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) I.2) :
    a.clock.Readout (P := Width.GridRegular.grid base w (a.cells data).grid)
      S (p.period w).travel := by
  constructor
  · intro i hi pos
    have ok : a.Positive (I := I) i := ⟨hi,pos⟩
    let f := data i ok
    change (orient base w (a.spatial data i)).V false = _
    rw [a.spatial_eq data ok]
    exact (f.choice.transverse (I := I) hi f.inside f.left.test f.right.test).1.trans
      (a.moving_total hi f.inside f.order short S left right).symm
  intro i hi pos
  have ok : a.Positive (I := I) i := ⟨hi,pos⟩
  let f := data i ok
  change (orient base w (a.spatial data i)).K = _
  rw [a.spatial_eq data ok]
  exact (f.choice.transverse (I := I) hi f.inside f.left.test f.right.test).2.trans
    (a.stationary_sum hi f.inside f.order short S left right).symm


theorem mass_bound {M : ℝ} (pos : 0 ≤ M)
    (cap : ∀ v ∈ Ioo t p.finish, ∀ j : Fin p.division.grid.size,
      v-t ∈ p.division.grid.cell j → p.amount w I v ≤ M)
    (v : ℝ) :
    ((GridRegular.grid base w (a.cells data).grid).row v).Vw ≤ M := by
  let P := GridRegular.grid base w (a.cells data).grid
  by_cases active : ∃ i < P.grid.size, v ∈ P.grid.cell i
  · obtain ⟨i,lt,hv⟩ := active
    rw [P.row_on lt hv]
    have ok : a.Positive (I := I) i := ⟨lt,hv.1.trans hv.2⟩
    let f := data i ok
    change (orient base w (a.spatial data i)).toRow.Vw ≤ _
    rw [a.spatial_eq data ok,f.choice.total (I := I) lt f.inside]
    obtain ⟨j,cell⟩ := a.forward_cell ok.1 ok.2
    exact cap f.time ⟨(a.grid.first.ge.trans (a.grid.mono (Nat.zero_le i))).trans_lt f.inside.1,
      f.inside.2.trans_le ((a.grid.mono ok.1).trans a.grid.last.le)⟩ j (cell f.time f.inside)
  rw [FlightGrid.row,dite_eq_right active]
  change (∑ _i ∈ Finset.range 0, _ ) ≤ M
  simpa only [Finset.range_zero,Finset.sum_empty] using pos

end Partition

/-- Short width estimate up to an incoming time layer. At a repeated
cut the row can be empty. The width integral still uses the physical
profile and the two actual endpoints on both adjacent closed slots. -/
theorem width_le (p : h.CutPair n e) (w : Bool) {B M d : ℝ} (hs : Short I)
    (ready : (plan s).ShortReady B b k) (near : p.finish ≤ t + (plan s).θ B)
    (pos : 0 ≤ M) (hd : 0 ≤ d)
    (tip : p.curve w p.finish I.2 - p.curve w p.finish I.1 ≤ (plan s).speed * d)
    (cap : ∀ v ∈ Ioo t p.finish, ∀ j : Fin p.division.grid.size,
      v-t ∈ p.division.grid.cell j → p.amount w I v ≤ M) :
    ∀ v ∈ Icc t p.finish, p.curve w v I.2 - p.curve w v I.1 ≤
      (plan s).L * (d + (plan s).θ B * (M + h.mesh.η n)) := by
  obtain ⟨E,fin,order⟩ := p.strip_breaks w I.1 I.2
  obtain ⟨a⟩ := p.partition w I.1 I.2 fin
  let data := fun i (ok : a.Positive (I := I) i) =>
    (a.placed hs i ok (order a i ok.1 ok.2)).some
  have read : (a.cells data).Reads hs :=
    a.readout data hs _ (fun _ _ => rfl) (fun _ _ => rfl)
  let z := (a.cells data).data read
  have slopes := s.slopes (h.slabCap n).unit (h.mesh.grid n).grid.positive.le
  rw [← h.slabFlight_eq n] at slopes
  intro v hv
  refine (p.width_bounds w hs hv).1.trans ((z.run.supD.1 ⟨v,hv,rfl⟩).trans ?_)
  refine (plan s).live_width ready z (le_max_left _ _) rfl rfl slopes.2
    (h.slabPath_mesh n).le (sub_le_iff_le_add'.mpr near) hd ?_
    (fun y _ => a.mass_bound data pos cap y)
  rw [mul_assoc]
  exact (p.width_bounds w hs (right_mem_Icc.mpr p.early.1.le)).2.trans
    (mul_le_mul_of_nonneg_left tip (plan s).weight_pos.le)

end CutPair
end UnitRuns.Full

end PeriodicEuler
end
end
