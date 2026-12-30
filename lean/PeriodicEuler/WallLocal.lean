-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallCharge
public import PeriodicEuler.PoolPoint
public import PeriodicEuler.PassageTests

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open InitialBoundary (orient)
open Backward (Cut Inside)
open AssignedStrips (lo hi)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ}

namespace PoolFrame
variable (a : PoolFrame z b) (w : Bool) {E : Compete.End}
local notation "D" => a.q.charts w
local notation "M" => a.mesh w

variable {ι : Type} {v : Dense.Run ι} {J : Finset ι} {c : ℝ}
    (family : ι → Bool) (shape : ι → Compete.End)
    (g : SourceSplit.Survey z.drawing a.n c v J)
    (tag : ι) (A K C H : ℝ) {r : ι}

abbrev scene := a.q.surveyScene a.s a.hb a.mesh family shape g tag A K C H (fun _ => rfl)
local notation "S" => a.scene family shape g tag A K C H

/-- The clipped sample and the vertex time are the only arguments of the
transport test. A survey can use a different vertex numbering of its fans. -/
theorem local_of_valid (fam : family r = w) (valid : a.Valid w (shape r)) :
    (S).Local r w := by
  rcases valid.good.order.eq_or_lt with same|_
  · exact a.q.pool_point_local a.s w a.hb a.start a.small family shape g tag A K C H r
      fam valid.good same
  refine ⟨fam, valid.good, ?_⟩
  intro x hx lt away arr f hf
  let i : z.PrefixIndex a.s b := ⟨x,hx⟩
  have time : g.r.time x = (z.edit i).time := (g.time x hx).trans (a.stamp i).1
  have loc : (S).site x = (z.edit i).site := (a.stamp i).2
  change g.r.time x < _ at lt
  change g.r.time x < _ ∨ (S).site x ≠ _ at away
  rw [time] at lt
  rw [time,loc] at away
  change (shape r).Mem M w (a.clip (family r) (shape r) f)
    (a.position (family r) f (a.clip (family r) (shape r) f)) ↔
    (shape r).Mem M w (g.r.time x) ((S).site x)
  rw [fam,time,loc]
  exact a.through w valid i lt away arr hf

theorem same_sample (fam : family r = w) (x : ℕ) (hx : x < a.n) (l : Charge.Label) :
    (S).atLabel r x l = a.sample w (shape r) x l := by
  cases l with
  | none => exact Prod.ext (g.time x hx) rfl
  | some f =>
    change (a.clip (family r) (shape r) f,
      a.position (family r) f (a.clip (family r) (shape r) f)) = _
    rw [fam]
    rfl

theorem same_wall (x : ℕ) (hx : x < a.n) (r : ι) :
    (S).wall r x ↔ wall (z := z) (shape r) x := by
  change ((shape r).a < g.r.time x ∧ g.r.time x < (shape r).b ∧
    Int.fract (z.drawing.site x) = (shape r).site) ↔ _
  rw [g.time x hx]
  rfl

/-- Rereading a strip in any survey gives the same subset of labels
at every edit. This includes births and the two excluded ends. -/
theorem same_cut (fam : family r = w) (x : ℕ) (hx : x < a.n) :
    ((S).strip r w).cut x = (a.strip w (shape r)).cut x := by
  let i : z.PrefixIndex a.s b := ⟨x,hx⟩
  have hw := a.same_wall family shape g tag A K C H x hx r
  have time : g.r.time x = (z.edit i).time := (g.time x hx).trans (a.stamp i).1
  ext l
  refine Iff.trans ?_ (a.cut w i l (shape r)).symm
  by_cases bad : (S).wall r x
  · rw [(S).empty w (.inl bad)]
    exact iff_of_false (Finset.notMem_empty _) (fun h => h.2.2.1 (hw.mp bad))
  rcases lt_or_ge (g.r.time x) (shape r).b with lt|ge
  · rw [(S).cut hx lt bad l,a.same_sample w family shape g tag A K C H fam x hx,
      ← time,and_iff_right (mt hw.mpr bad),and_iff_right lt]
    rfl
  rw [(S).empty w (.inr ge)]
  simp only [Finset.notMem_empty,← time,ge.not_gt,false_and,and_false]

theorem reads (fam : family r = w) (valid : a.Valid w (shape r))
    (span : v.d r = (shape r).b - (shape r).a)
    (first : v.V r = a.initial w (shape r)) (cost : v.S r = a.source w (shape r)) :
    (S).Reads v r w := by
  refine ⟨a.local_of_valid w family shape g tag A K C H fam valid,span,?_,?_⟩
  · have eq : (S).keep r w = a.keep w (shape r) := by
      funext f
      change (shape r).Mem M w (a.clip (family r) (shape r) f)
        (a.position (family r) f (a.clip (family r) (shape r) f)) = _
      rw [fam]
      rfl
    rw [eq]
    exact first.symm
  rw [cost]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Charge.Strip.q,a.same_cut w family shape g tag A K C H fam x (Finset.mem_range.mp hx)]
  rfl

end PoolFrame
end Cycle.Driver.End

end PeriodicEuler
end
end
