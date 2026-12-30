-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleClock
public import PeriodicEuler.CycleInitial

@[expose] public section
noncomputable section
open Set Metric Filter
namespace PeriodicEuler
namespace Cycle
open FreeFlight

variable {G : Gas} {b : State} {m : GasSolver G b}
namespace Clock

/-- The chronological path uses the strict inequalities at the sides
of each front, in addition to the basic perturbation tests used to
count the prefixes. -/
inductive Chosen (A : Clock m) (γ : ℝ) :
    ℕ → ℝ → Memory → Scene ℕ → Pending → Prop where
  | start : Chosen A γ 0 0 A.tracker.data A.scene ∅
  | fly {n : ℕ} {t d : ℝ} {x : Memory} {F : Scene ℕ} {v : Speed}
      (prev : Chosen A γ n t x F ∅)
      (tune : SafeAdjustment G A.c γ A.ε F x.entries v)
      (first : (F.withSpeeds v).First d) (within : t+d ≤ 1) :
      Chosen A γ n (t+d) x ((F.withSpeeds v).move d) ((F.withSpeeds v).arrivals d)
  | replace {n : ℕ} {t : ℝ} {x y : Memory} {F H : Scene ℕ} {s : Pending} {p : ℕ × ℕ}
      (prev : Chosen A γ n t x F s) (member : p ∈ s)
      (rule : A.tracker.solve t x F p y H) (loc : F.Local H (F.site p.1 0)) :
      Chosen A γ (n+1) t y H (s.erase p)

variable {A : Clock m} {γ t : ℝ} {F : Scene ℕ} {n : ℕ} {x : Memory} {s : Pending}

theorem Chosen.forget (h : A.Chosen γ n t x F s) : A.tracker.Prefix 1 n t x F s := by
  induction h with
  | start => exact .start
  | fly _ tune first term ih => exact .fly ih tune.adjustment first term
  | replace _ hp sol loc ih => exact .replace ih hp sol loc

def Ends (A : Clock m) (γ : ℝ) (n : ℕ) (x : Memory) (H : Scene ℕ) :=
  ∃ t F, A.Chosen γ n t x F ∅ ∧
    ((t = 1 ∧ H = F) ∨ (t < 1 ∧ ∃ v, SafeAdjustment G A.c γ A.ε F x.entries v ∧
      (F.withSpeeds v).Clear (1-t) ∧ H = (F.withSpeeds v).move (1-t)))

theorem Ends.finished {H : Scene ℕ} (h : A.Ends γ n x H) :
    A.tracker.Finished 1 n x H := by
  obtain ⟨t,F,run,ends⟩ := h
  refine ⟨t,F,run.forget,?_⟩
  rcases ends with endt|⟨ht,v,tune,clear,last⟩
  · exact .inl endt
  exact .inr ⟨ht,v,tune.adjustment,clear,last⟩

theorem Ends.row {H : Scene ℕ} (h : A.Ends γ n x H) (safe : A.SafeRow x H) :
    StateRow G b A.c A.ε H ∅ x.entries := by
  obtain ⟨t,F,run,⟨_,rfl⟩|⟨ht,v,tune,clear,rfl⟩⟩ := h
  · exact tight run.forget safe
  exact (tight run.forget safe).fly_clear tune.adjustment (sub_nonneg.mpr ht.le) clear

structure Margin (A : Clock m) (γ : ℝ) : Prop where
  pos : 0 < γ
  floor : γ ≤ m.M⁻¹
  speed : m.J + γ ≤ A.c

theorem Chosen.advance (prev : A.Chosen γ n t x F s) (margin : A.Margin γ)
    (safe : ∀ {n t x F p}, A.tracker.Prefix 1 n t x F p → A.SafeRow x F) :
    (∃ H, A.Ends γ n x H) ∨ ∃ t' y F' s', A.Chosen γ (n+1) t' y F' s' := by
  have next {t : ℝ} {F : Scene ℕ} {p : Pending}
      (h : A.Chosen γ n t x F p) (ne : p.Nonempty) :
      ∃ t' y H p', A.Chosen γ (n+1) t' y H p' := by
    obtain ⟨a,ha⟩ := ne
    obtain ⟨y,H,sol,loc⟩ := progress h.forget (safe h.forget) ha
    exact ⟨t,y,H,_,.replace h ha sol loc⟩
  rcases s.eq_empty_or_nonempty with rfl|members
  · rcases (prev.forget.clock zero_le_one).2.eq_or_lt with ht|ht
    · exact .inl ⟨F,t,F,prev,.inl ⟨ht,rfl⟩⟩
    have box := safe prev.forget
    obtain ⟨v,tune⟩ := (tight prev.forget box).safe_adjustment_box A.D (within box)
      margin.pos margin.floor margin.speed A.pos
    rcases (F.withSpeeds v).next_flight (sub_nonneg.mpr ht.le) with ⟨d,hd,first⟩ | no
    · exact .inr (next (.fly prev tune first (by linarith only [hd])) first.hit)
    exact .inl ⟨_,t,F,prev,.inr ⟨ht,v,tune,no,rfl⟩⟩
  exact .inr (next prev members)

namespace Book
variable {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ} {D R Δ : ℝ}
    {v : PrefixBook.Read Memory} {l : Finiteness.Limits}
    (z : Book A v plan j D R Δ)
    (scale : PrefixBook.Scale (plan.initialRoster j A.ε) l D R Δ A.ε A.θ)

include z scale in
theorem safe (prev : A.tracker.Prefix 1 n t x F s) : A.SafeRow x F :=
  z.row prev ((z.conclusion scale).prefixes prev).2.1

include z scale in
theorem finish (margin : A.Margin γ) :
    ∃ n ≤ l.allEvents (Finiteness.frontBound l D Δ A.θ), ∃ x F, A.Ends γ n x F ∧
      x.log.length = n ∧ A.SafeRow x F ∧ StateRow G b A.c A.ε F ∅ x.entries ∧
      PrefixBook.Bounds (v.book x) l D Δ A.ε A.θ := by
  let N := l.allEvents (Finiteness.frontBound l D Δ A.θ)
  have result := z.conclusion scale
  have bounded {n t x F s} (h : A.Chosen γ n t x F s) : n ≤ N := by
    obtain ⟨count,_,limit⟩ := result.prefixes h.forget
    exact count.ge.trans limit.events
  let counts := {n : ℕ | ∃ t x F s, A.Chosen γ n t x F s}
  have finite : counts.Finite := (finite_Iic N).subset (by
    rintro n ⟨t,x,F,s,run⟩
    exact bounded run)
  have first : counts.Nonempty := ⟨0,0,_,_,_,Chosen.start⟩
  obtain ⟨n,⟨t,x,F,s,prev⟩,last⟩ := Set.exists_max_image counts id finite first
  rcases prev.advance margin (fun h => z.safe scale h) with ⟨H,endpt⟩|more
  · refine ⟨n,bounded prev,x,H,endpt,(invariant prev.forget).1,?_,?_,
      (result.prefixes prev.forget).2.2⟩
    · obtain ⟨t,F,h,⟨_,rfl⟩|⟨_,_,_,_,rfl⟩⟩ := endpt <;> (have old := z.safe scale h.forget; exact old)
    apply endpt.row
    obtain ⟨t,F,h,⟨_,rfl⟩|⟨_,_,_,_,rfl⟩⟩ := endpt <;> (have old := z.safe scale h.forget; exact old)
  exact (Nat.not_succ_le_self n (last (n+1) more)).elim

end Book

end Clock
end Cycle
end PeriodicEuler
end
end
