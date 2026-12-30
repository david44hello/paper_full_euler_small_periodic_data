-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotSorted

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
set_option autoImplicit false

namespace FanReadout

variable {G : Gas} {base : State} {L : Localize.LineSolver G base} {models : LineFans L}
    {R c ε : ℝ}

/-- The signed velocity law follows directly from the source of the front. -/
theorem Source.signed {w : Bool} {q : FrontConvergence.Front} (src : Source models R c ε w q)
    (zero : q.extra = 0) : RunInput.strength q = velocity q.right - velocity q.left := by
  cases src with
  | residual w x l r =>
    rw [extra_size, dist_eq_zero] at zero
    rw [extra_strength, zero]
    exact (sub_self _).symm
  | @wave f δ v edge _ _ _ =>
    rw [physical_strength]
    change _ = velocity f.right - velocity f.left
    obtain ⟨x,l,r,a,d⟩ := f
    change InitialFans.Edge G base δ l (a,d) r at edge
    cases edge with
    | shock _ h sign =>
      rcases sign with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [h]
    | rare _ _ h _ law =>
      rcases law with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [h]
    | stationary _ h => simp [h]

theorem RowData.signed {Ω : Set State} {r : OneStep.Run} {τ : ℝ} {row : RunInput.Row}
    (data : RowData models Ω R c ε r τ row) : RunInput.Signed row :=
  fun i => (data.source i).signed

end FanReadout

namespace Width.GridRegular.SlotSorted

variable {r : OneStep.Run} {τ x y u v : ℝ} {row : RunInput.Row} {lo hi : Prop}
    (d : SlotSorted r τ row x y u v lo hi)

/-- Forget the integer translate after selecting the lifts. Each eligible row
label occurs once, including when the slot occupies a whole period. -/
theorem sum_eligible (f : ℕ → ℝ) (g : Fin row.m → ℝ)
    (eq : ∀ i : Fin d.p.n, f i.val = g (d.e i).1) :
    ∑ j ∈ Finset.range d.p.n, f j =
      ∑ i, if (∃ k : ℤ, Eligible x y lo hi ((row.front i).x + k)) then g i else 0 := by
  rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (d.e i).1) ?_ (fun _ _ _ _ h => d.labels h) ?_
    (fun i _ => eq i)
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (d.e i).2, ?_⟩
    simpa only [LocalFans.pos, mul_zero, add_zero] using d.mem i
  · intro j hj
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨i,h⟩ := (d.eligible (j,k)).mp (by
      simpa only [LocalFans.pos, mul_zero, add_zero] using hk)
    exact ⟨i, Finset.mem_univ _, congrArg Prod.fst h⟩

/-- The velocity increment on the acoustic fronts in physical order. -/
private def acousticJump (p : Subflight) (i : ℕ) : ℝ :=
  match p.kind i with
  | .shock _ | .rare => p.velocityJump i
  | _ => 0

private theorem jump_eq (signed : RunInput.Signed row) (i : Fin d.p.n) :
    acousticJump d.p i.val = RunInput.strength (row.front (d.e i).1) := by
  unfold acousticJump Subflight.velocityJump
  rw [d.kind, d.left, d.right]
  cases hk : (row.front (d.e i).1).kind with
  | shock | rare =>
    exact (signed (d.e i).1 (by simp [FrontConvergence.Front.extra, hk])).symm
  | contact | nonphysical => simp [Subflight.readKind, RunInput.strength, hk]

private theorem net_sum (p : Subflight) (base : State) (w : Bool) :
    (orient base w p).toRow.net =
      ∑ j ∈ Finset.range p.n, if p.family j = w then acousticJump p j else 0 := by
  rw [Subflight.toRow_net]
  cases w
  · rw [show orient base false p = p.reflect base from rfl, Subflight.reflect_net]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hk : p.kind j <;> cases p.family j <;> simp [acousticJump, hk]
  · change p.net = _
    unfold Subflight.net
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hk : p.kind j <;> simp [Subflight.signedW, acousticJump, hk]

private theorem V_sum (w : Bool) (signed : RunInput.Signed row) :
    d.p.V w = ∑ i, if (∃ k : ℤ, Eligible x y lo hi ((row.front i).x + k))
      then |row.weight w i| else 0 := by
  unfold Subflight.V
  refine d.sum_eligible _ (fun i => |row.weight w i|) ?_
  intro i
  have sound : d.p.sound i.val = |acousticJump d.p i.val| := by
    unfold Subflight.sound acousticJump
    cases d.p.kind i.val <;> simp
  rw [d.family, sound, d.jump_eq signed]
  unfold RunInput.Row.weight
  split <;> simp

variable (base : State) (w : Bool)

theorem net_eq_sum (signed : RunInput.Signed row) :
    (orient base w d.p).toRow.net = ∑ i,
      if (∃ k : ℤ, Eligible x y lo hi ((row.front i).x + k)) then row.weight w i else 0 := by
  rw [net_sum]
  refine d.sum_eligible _ (row.weight w) ?_
  intro i
  rw [d.family, d.jump_eq signed]
  rfl

theorem Vw_eq_sum (signed : RunInput.Signed row) :
    (orient base w d.p).toRow.Vw = ∑ i,
      if (∃ k : ℤ, Eligible x y lo hi ((row.front i).x + k)) then |row.weight w i| else 0 := by
  rw [Subflight.toRow_Vw]
  refine Eq.trans ?_ (d.V_sum w signed)
  cases w
  · exact d.p.reflect_V base true
  · rfl

theorem V_false_eq_sum (signed : RunInput.Signed row) :
    (orient base w d.p).V false = ∑ i,
      if (∃ k : ℤ, Eligible x y lo hi ((row.front i).x + k)) then |row.weight (!w) i| else 0 := by
  refine Eq.trans ?_ (d.V_sum (!w) signed)
  cases w
  · exact d.p.reflect_V base false
  · rfl

theorem K_eq_sum :
    (orient base w d.p).K = ∑ i,
      if (∃ k : ℤ, Eligible x y lo hi ((row.front i).x + k))
        then RunInput.contact (row.front i) else 0 := by
  have eq : (orient base w d.p).K = d.p.K := by
    cases w
    · exact d.p.reflect_K base
    · rfl
  rw [eq, Subflight.K]
  refine d.sum_eligible _ (fun i => RunInput.contact (row.front i)) ?_
  intro i
  unfold Subflight.contact RunInput.contact
  rw [d.kind, d.left, d.right]
  cases (row.front (d.e i).1).kind <;> rfl

end Width.GridRegular.SlotSorted
end PeriodicEuler
end
end
