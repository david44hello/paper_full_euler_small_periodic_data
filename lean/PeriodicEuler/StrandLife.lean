-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandGrid
public import PeriodicEuler.StrandOrder
public import PeriodicEuler.StrandNames

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Point Run)
open Cycle.SlabMoves
open StripMoves (segments mem_segments)
set_option autoImplicit false

namespace Strands.Book
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ}
    (a : Book σ n) {f g : AssignedStrips.Segment D} {P Q : Point → Prop} {i : ℕ}

theorem numbered :
    ∃ name : AssignedStrips.Segment D → ℕ, ∀ f g,
      name f = name g ↔ StrandPath a.hit f g ∨ StrandPath a.hit g f := by
  apply strand_names
  · intro f g k hg hk
    have m : k ∈ outgoing D f.top := mem_outgoing.mpr hk.1.symm
    rw [(a.paired hg.1 hg.2).2.1,Multiset.mem_singleton] at m
    exact m.symm
  intro f g k hf hg
  have m : g ∈ incoming D f.top := mem_incoming.mpr (hg.1.trans hf.1.symm)
  rw [(a.paired hf.1 hf.2).1,Multiset.mem_singleton] at m
  exact m.symm

/-- Leave odd numbers free for the two side observations. -/
def name (f : AssignedStrips.Segment D) := 2 * a.numbered.choose f

theorem name_iff : a.name f = a.name g ↔ StrandPath a.hit f g ∨ StrandPath a.hit g f := by
  rw [name,name,mul_right_inj' (by decide : (2:ℕ) ≠ 0)]
  exact a.numbered.choose_spec _ _

theorem same {α : Type*} (w : AssignedStrips.Segment D → α)
    (step : ∀ f g, StrandNext a.hit f g → w f = w g)
    (h : a.name f = a.name g) : w f = w g := by
  have flow {f g : AssignedStrips.Segment D} (path : StrandPath a.hit f g) : w f = w g := by
    induction path with
    | refl => rfl
    | tail _ j ih => exact ih.trans (step _ _ j)
  exact (a.name_iff.mp h).elim flow fun h => (flow h).symm

theorem path_bounds (path : StrandPath a.hit f g) :
    f = g ∨ (¬ a.hit f.top ∧ ¬ a.hit g.foot ∧ g.foot.level ≤ f.top.level) := by
  induction path with
  | refl => exact Or.inl rfl
  | @tail k l _ j ih =>
    right
    have eq := j.1
    have free : ¬ a.hit l.foot := eq ▸ j.2
    rcases ih with rfl | ⟨first,_,le⟩
    · exact ⟨j.2,free,(congrArg Point.level eq).ge⟩
    rw [← eq]
    exact ⟨first,j.2,(Nat.le_succ _).trans le⟩

theorem unique_level (h : a.name f = a.name g) (e : f.i.val = g.i.val) : f = g := by
  have aux {f g : AssignedStrips.Segment D} (p : StrandPath a.hit f g)
      (eq : f.i.val = g.i.val) : f = g := by
    refine (a.path_bounds p).resolve_right ?_
    intro c
    have : g.i.val+1 ≤ f.i.val := c.2.2
    omega
  exact (a.name_iff.mp h).elim (fun p => aux p e) (fun p => (aux p e.symm).symm)

theorem strength_eq (h : a.name f = a.name g) : σ f = σ g :=
  a.same σ (fun _ _ j => (a.paired j.1 j.2).2.2) h

def strength (j : ℕ) := if z : ∃ f, a.name f = j then σ z.choose else 0

@[simp] theorem strength_name (f : AssignedStrips.Segment D) : a.strength (a.name f) = σ f := by
  have z : ∃ g, a.name g = a.name f := ⟨f,rfl⟩
  rw [strength,dite_eq_left z]
  exact a.strength_eq z.choose_spec

def Cut (i : ℕ) (P : Point → Prop) := StrandCut (D := D) a.event i P

theorem cut_exists (i : ℕ) : ∃ P, a.Cut i P :=
  strand_cut a.event a.length a.inside a.sorted i

def cut (i : ℕ) := (a.cut_exists i).choose

theorem cut_spec (i : ℕ) : a.Cut i (a.cut i) := (a.cut_exists i).choose_spec

variable {a}

theorem Cut.mono (p : a.Cut i P) (f : AssignedStrips.Segment D) : P f.top → P f.foot :=
  p.2.2.1 _ _ (Nat.lt_succ_self _)

theorem Cut.transport (p : a.Cut i P) (path : StrandPath a.hit f g)
    (pg : P g.foot) (nf : ¬ P f.top) : f = g := by
  induction path with
  | refl => rfl
  | @tail k l _ j ih =>
    have top : P k.top := j.1.symm ▸ pg
    exact (nf ((ih (p.mono k top)).symm ▸ top)).elim

theorem Cut.unique (p : a.Cut i P) (hf : P f.foot ∧ ¬ P f.top)
    (hg : P g.foot ∧ ¬ P g.top) (same : a.name f = a.name g) : f = g :=
  (a.name_iff.mp same).elim (fun r => p.transport r hg.1 hf.2)
    (fun r => (p.transport r hf.1 hg.2).symm)

end Strands.Book

end PeriodicEuler
end
end
