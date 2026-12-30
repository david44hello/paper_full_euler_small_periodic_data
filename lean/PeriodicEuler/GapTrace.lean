-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FanReadout

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
open RunInput Localize FrontConvergence

set_option autoImplicit false

namespace LocalFans

variable {p : Row} {u : Profile} {W : Flow} {z : ℝ}

/-- The integer copies used in the gap conditions are exactly the lifts
of the labelled circle point. -/
private theorem pos_iff (i : Fin p.m) (x : ℝ) :
    (x : Circle) = ((p.front i).x : Circle) ↔ ∃ k : ℤ, pos p (i,k) 0 = x := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [pos, mul_zero, add_zero, zsmul_eq_mul, mul_one, eq_sub_iff_add_eq']

/-- Minimize over one copy of each front in (y,y+1]. This gives the
strict successor even if y is itself a front. -/
private theorem successor (hm : p.m ≠ 0) (y : ℝ) :
    ∃ a : Lift p, y < pos p a 0 ∧ ∀ b, y < pos p b 0 → pos p a 0 ≤ pos p b 0 := by
  let q (i : Fin p.m) := liftAt y ((p.front i).x : Circle)
  have mem (i) : q i ∈ Ioc y (y+1) :=
    (AddCircle.equivIoc (1 : ℝ) y ((p.front i).x : Circle)).property
  have ne : (Finset.univ : Finset (Fin p.m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, least⟩ := Finset.exists_min_image _ q ne
  obtain ⟨k, hk⟩ := (pos_iff (p := p) i (q i)).mp (AddCircle.coe_equivIoc (a := y))
  refine ⟨(i,k), hk.symm ▸ (mem i).1, ?_⟩
  rintro ⟨j,l⟩ hl
  rw [hk]
  rcases le_total (y+1) (pos p (j,l) 0) with far | near
  · exact (mem i).2.trans far
  have he : (pos p (j,l) 0 : Circle) = ((p.front j).x : Circle) :=
    (pos_iff (p := p) j _).mpr ⟨l,rfl⟩
  refine (least j (Finset.mem_univ _)).trans_eq ?_
  unfold q liftAt
  rw [← he]
  exact AddCircle.equivIoc_coe_of_mem ⟨hl,near⟩

/-- The same label is next one period later. No separate periodicity
assumption is needed on a profile specified by the lifted gaps. -/
theorem InGaps.periodic (h : InGaps p 0 u) (empty : p.m = 0 → ∀ x, u x = u 0) :
    Function.Periodic u 1 := by
  intro x
  by_cases hm : p.m = 0
  · exact (empty hm _).trans (empty hm _).symm
  obtain ⟨⟨i,k⟩, hx, first⟩ := successor hm x
  have shift (j : Fin p.m) (l : ℤ) : pos p (j,l+1) 0 = pos p (j,l) 0 + 1 := by
    simp [pos, add_assoc]
  refine (h.left (i,k+1) _ (by rw [shift]; exact add_lt_add_left hx _) ?_).trans
    (h.left (i,k) _ hx first).symm
  rintro ⟨j,l⟩ hl
  have prev : pos p (j,l) 0 = pos p (j,l-1) 0 + 1 := by rw [← shift, sub_add_cancel]
  rw [prev] at hl
  rw [shift, prev]
  exact add_le_add_left (first _ (lt_of_add_lt_add_right hl)) _

private def cut (p : Row) (i : Fin p.m) := periodLift ((p.front i).x : Circle)

/-- Remove the least remaining cut in (y,x]. Before that cut the state
is the left state of its front. At the cut it is already the right state.
This sorts the cuts without making any assumption on the label order. -/
private theorem telescope (h : InGaps p 0 u) (hm : p.m ≠ 0)
    (inj : Function.Injective (cut p)) (g : State → ℝ) {x : ℝ} (hx : x ≤ 1)
    (s : Finset (Fin p.m)) {y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hs : ∀ i, i ∈ s ↔ cut p i ∈ Ioc y x) :
    g (u x) = g (u y) + ∑ i ∈ s, (g (p.front i).right - g (p.front i).left) := by
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    obtain ⟨a, hya, first⟩ := successor hm y
    have left := h.left a y hya first
    have least (i) (hi : i ∈ s) : pos p a 0 ≤ cut p i := by
      obtain ⟨k, hk⟩ := (pos_iff (p := p) i (cut p i)).mp (AddCircle.coe_equivIoc (a := 0))
      rw [← hk]
      exact first (i,k) (hk.symm ▸ ((hs i).mp hi).1)
    by_cases ha : pos p a 0 ≤ x
    · have he : (pos p a 0 : Circle) = ((p.front a.1).x : Circle) :=
        (pos_iff (p := p) a.1 _).mpr ⟨a.2,rfl⟩
      have hc : cut p a.1 = pos p a 0 := by
        rw [cut, ← he]
        exact AddCircle.equivIoc_coe_of_mem (a := 0)
          ⟨hy.trans_lt hya, by simpa using ha.trans hx⟩
      have mem : a.1 ∈ s := (hs _).mpr (hc.symm ▸ (show pos p a 0 ∈ Ioc y x from ⟨hya,ha⟩))
      have rem (i) : i ∈ s.erase a.1 ↔ cut p i ∈ Ioc (pos p a 0) x := by
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨ne,hi⟩
          exact ⟨(least i hi).lt_of_ne (fun e => ne (inj (e.symm.trans hc.symm))),
            ((hs i).mp hi).2⟩
        · rintro ⟨lo,hi⟩
          exact ⟨fun e => lo.ne (hc.symm.trans (congrArg (cut p) e.symm)),
            (hs i).mpr ⟨hya.trans lo,hi⟩⟩
      have tail := ih (s.erase a.1) (Finset.erase_ssubset mem) (hy.trans hya.le) ha rem
      have right := h.right a _ le_rfl fun _ hb => hb
      rw [tail, right, left, ← Finset.add_sum_erase _ _ mem]
      abel
    · have nil : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        ha ((least i hi).trans ((hs i).mp hi).2)
      have last := h.left a x (not_le.mp ha) fun b hb => first b (hyx.trans_lt hb)
      rw [nil, Finset.sum_empty, add_zero, last, left]

/-- The trace on the closed period, with the seam counted only at 1.
Only distinct circle positions and the gap states on the observed slice
are used. An empty row has to specify its single state. -/
theorem InGaps.trace (h : InGaps p 0 u)
    (distinct : Function.Injective (fun i => ((p.front i).x : Circle)))
    (empty : p.m = 0 → ∀ x, u x = u 0) (g : State → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    g (u x) = g (u 0) + EntropyStep.Jump.trace (p.jumps g) x := by
  simp only [EntropyStep.Jump.trace, Row.jumps, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  by_cases hm : p.m = 0
  · have : IsEmpty (Fin p.m) := by rw [hm]; infer_instance
    rw [empty hm x, Fintype.sum_empty, add_zero]
  have inj : Function.Injective (cut p) := by
    intro i j e
    apply distinct
    have coe (k) : (cut p k : Circle) = ((p.front k).x : Circle) :=
      AddCircle.coe_equivIoc (a := 0)
    exact (coe i).symm.trans ((congrArg (fun r : ℝ => (r : Circle)) e).trans (coe j))
  rw [← Finset.sum_filter]
  apply telescope h hm inj g hx.2 _ le_rfl hx.1
  intro i
  simp [cut, (periodLift_mem ((p.front i).x : Circle)).1]

/-- Including the seam closes the cycle for every scalar observable. -/
theorem InGaps.trace_one (h : InGaps p 0 u)
    (distinct : Function.Injective (fun i => ((p.front i).x : Circle)))
    (empty : p.m = 0 → ∀ x, u x = u 0) (g : State → ℝ) :
    EntropyStep.Jump.trace (p.jumps g) 1 = 0 := by
  have eq := h.trace distinct empty g 1 ⟨zero_le_one, le_rfl⟩
  have seam : u 1 = u 0 := by simpa only [zero_add] using h.periodic empty 0
  rw [seam] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

theorem Ordinary.periodic (o : Ordinary p W) : Function.Periodic (W 0) 1 :=
  o.states.self_of_nhds.periodic fun hm => (o.empty hm).self_of_nhds

/-- Ordinary observations supply all the gap conditions at elapsed time
zero. Representatives can come from any one half-open comparison window. -/
theorem Ordinary.trace (o : Ordinary p W) (hp : ∀ i, (p.front i).x ∈ Ico z (z+1)) :
    ∀ (g : State → ℝ) x, x ∈ Icc (0 : ℝ) 1 →
      g (W 0 x) = g (W 0 0) + EntropyStep.Jump.trace (p.jumps g) x := by
  apply o.states.self_of_nhds.trace _ (fun hm => (o.empty hm).self_of_nhds)
  intro i j he
  exact o.distinct ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hp i) (hp j)).mp he)

end LocalFans

/-- Fill the trace field from the actual ordinary motion of the row. -/
theorem FanReadout.RowData.ofOrdinary {G : Gas} {base : State} {L : LineSolver G base}
    {models : LineFans L} {Ω : Set State} {R c ε t : ℝ} {run : OneStep.Run} {p : Row}
    (ordinary : LocalFans.Ordinary p (fun h => run.profile (t+h)))
    (source : ∀ i, FanReadout.Source models R c ε (p.family i) (p.front i))
    (states : ∀ i, (p.front i).left ∈ Ω ∧ (p.front i).right ∈ Ω)
    (lifts : ∀ i, (p.front i).x ∈ Ico (start L) (start L + 1))
    (sound : ∑ i, (p.front i).sound = run.sound t)
    (contacts : ∑ i, contact (p.front i) = run.contacts t)
    (extra : ∑ i, (p.front i).extra ≤ ε) :
    FanReadout.RowData models Ω R c ε run t p := by
  refine ⟨source,states,lifts,sound,contacts,extra,?_⟩
  simpa only [add_zero] using ordinary.trace lifts

end PeriodicEuler
end
end
