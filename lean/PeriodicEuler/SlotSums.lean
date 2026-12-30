-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotAmounts
public import PeriodicEuler.SlotPrincipal
public import PeriodicEuler.SlotChoose

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open Localize Width Width.GridRegular
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint.SlotChoice

/-- When the orientation reverses, the translate of the oriented front
has the opposite integer from the physical lift. -/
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

/-- A hit is the unique physical lift of the principal rarefaction
specified by the end test. Both other amounts vanish there. -/
private theorem hit_zero {G : Gas} {r : RunInput.Row} {w : Bool} {f : Profile} {z v : ℝ}
    (inj : Function.Injective (fun q => LocalFans.pos r q 0))
    (test : RowEnd G r w f z v) (j : Fin r.m) (k : ℤ) (hit : (r.front j).x + k = z) :
    |r.weight (!w) j| = 0 ∧ RunInput.contact (r.front j) = 0 := by
  have atEnd : LocalFans.pos r (j,k) 0 = z := by
    simpa only [LocalFans.pos,mul_zero,add_zero] using hit
  rcases test with ⟨miss,_⟩ | ⟨q,hq,family,kind,_⟩
  · exact (miss _ atEnd).elim
  have eq : q = (j,k) := inj (hq.trans atEnd.symm)
  subst q
  change r.family j = w at family
  change Subflight.readKind (r.front j).kind = .rare at kind
  constructor
  · simp [RunInput.Row.weight,family]
  · cases hk : (r.front j).kind <;> simp [Subflight.readKind,RunInput.contact,hk] at kind ⊢

private theorem eligible_open {x y z : ℝ} {lo hi : Prop} (left : z ≠ x) (right : z ≠ y) :
    SlotSorted.Eligible x y lo hi z ↔ z ∈ Ioo x y :=
  ⟨fun h => ⟨h.1.1.lt_of_ne left.symm,h.1.2.lt_of_ne right⟩,
    fun h => ⟨Ioo_subset_Icc_self h,fun eq => (left eq).elim,fun eq => (right eq).elim⟩⟩

/-- A row amount vanishing at principal rarefactions is independent
of both endpoint flags, even when the endpoints coincide. -/
private theorem open_sum {G : Gas} {r : RunInput.Row} {w : Bool} {f : Profile} {x y v u : ℝ}
    (inj : Function.Injective (fun q => LocalFans.pos r q 0))
    (test₀ : RowEnd G r w f (if w then x else -x) v)
    (test₁ : RowEnd G r w f (if w then y else -y) u)
    (lo hi : Prop) (g : Fin r.m → ℝ)
    (zero : ∀ j, |r.weight (!w) j| = 0 → RunInput.contact (r.front j) = 0 → g j = 0) :
    (∑ j, if ∃ k : ℤ, SlotSorted.Eligible (if w then x else -y) (if w then y else -x)
      lo hi ((r.front j).x + k) then g j else 0) =
    ∑ j, if ∃ k : ℤ, InitialBoundary.orient w (r.front j).x + k ∈ Ioo x y then g j else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : g j = 0
  · simp [hz]
  refine if_congr (lift_iff w (r.front j).x _ _ ?_) rfl rfl
  intro k
  have miss {z s : ℝ} (test : RowEnd G r w f z s) : (r.front j).x + k ≠ z := by
    intro hit
    obtain ⟨sound,contact⟩ := hit_zero inj test j k hit
    exact hz (zero j sound contact)
  have left := miss test₀
  have right := miss test₁
  cases w
  · simp only [Bool.false_eq_true,ite_false,InitialBoundary.orient] at left right ⊢
    rw [eligible_open right left]
    simp only [mem_Ioo,neg_lt,lt_neg,and_comm]
  · exact eligible_open left right

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.EndPoint n e} {w : Bool} {I : Decay.Piece} {E : Set ℝ}
    {a : p.Partition w I.1 I.2 E} {i : ℕ} {τ V W : ℝ}
    (c : SlotChoice a i τ V W)

/-- The two principal amounts use the split cuts of the sampled row
and the stage of this slot in the strip clock. -/
theorem principal (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i) :
    let f := (orient base w c.d.p).toRow
    f.net = p.total w I (a.clock.stage i) id ∧
    f.Vw = p.total w I (a.clock.stage i) abs := by
  obtain ⟨l,cell⟩ := a.forward_cell hi (hτ.1.trans hτ.2)
  have time := h.slabPath_ordinary n (a.ordinary hi hτ)
  have signed := ((h.slabPath n).data τ (Ioo_subset_Icc_self time.1)).signed
  dsimp only
  rw [a.stage hi hτ,c.d.net_eq_sum base w signed,c.d.Vw_eq_sum base w signed,
    p.slotPrincipal w I l (cell τ hτ) id rfl,p.slotPrincipal w I l (cell τ hτ) abs abs_zero]
  constructor <;> refine Finset.sum_congr rfl fun j _ =>
    if_congr (lift_iff w ((h.rows n τ).front j).x _ _ ?_) rfl rfl
  all_goals
    intro k
    rw [← c.eligible,orient_twice]

/-- Read the other acoustic family and the contacts directly on the
open interval at the sample time. -/
theorem transverse (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (test₀ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ I.1 else -p.curve w τ I.1) (if w then V else -V))
    (test₁ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ I.2 else -p.curve w τ I.2) (if w then W else -W)) :
    (orient base w c.d.p).V false =
      (∑ j : Fin (h.rows n τ).m, if ∃ k : ℤ, InitialBoundary.orient w ((h.rows n τ).front j).x
        + k ∈ Ioo (p.curve w τ I.1) (p.curve w τ I.2) then |(h.rows n τ).weight (!w) j| else 0) ∧
    (orient base w c.d.p).K =
      ∑ j : Fin (h.rows n τ).m, if ∃ k : ℤ, InitialBoundary.orient w ((h.rows n τ).front j).x
        + k ∈ Ioo (p.curve w τ I.1) (p.curve w τ I.2) then RunInput.contact ((h.rows n τ).front j)
        else 0 := by
  have time := h.slabPath_ordinary n (a.ordinary hi hτ)
  have signed := ((h.slabPath n).data τ (Ioo_subset_Icc_self time.1)).signed
  have inj := LocalFans.lift_injective ((h.slabPath n).distinct time.1 time.2)
  rw [c.d.V_false_eq_sum base w signed,c.d.K_eq_sum base w]
  exact ⟨open_sum inj test₀ test₁ c.lo c.hi (fun j => |(h.rows n τ).weight (!w) j|)
      (fun _ sound _ => sound),
    open_sum inj test₀ test₁ c.lo c.hi (fun j => RunInput.contact ((h.rows n τ).front j))
      (fun _ _ contact => contact)⟩

end UnitRuns.Full.EndPoint.SlotChoice
end PeriodicEuler
end
end
