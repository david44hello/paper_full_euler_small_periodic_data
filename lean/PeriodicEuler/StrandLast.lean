-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StrandStage
public import PeriodicEuler.StripProduct

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
open AssignedStrips (Point Run Joins owner)
open Cycle.SlabMoves
set_option autoImplicit false

namespace Strands.Book
variable {D : Run} {n : ℕ} {σ : AssignedStrips.Segment D → ℝ}
    (a : Book σ n) {f g : AssignedStrips.Segment D}

theorem last_exists (f : AssignedStrips.Segment D) :
    ∃ g, StrandPath a.hit f g ∧ (a.hit g.top ∨ g.top.level = 0) := by
  induction lev : f.top.level generalizing f with
  | zero => exact ⟨f, .refl, Or.inr lev⟩
  | succ k ih =>
    by_cases hit : a.hit f.top
    · exact ⟨f, .refl, Or.inl hit⟩
    have pos : 0 < f.top.level := lev.symm ▸ Nat.succ_pos k
    rcases a.away f.top pos f.i.isLt (not_exists.mp hit) with ⟨empty, _⟩ | ⟨_, g, _, out, _⟩
    · have hf : f ∈ incoming D f.top := mem_incoming.mpr rfl
      rw [empty] at hf
      exact (Multiset.notMem_zero f hf).elim
    have join : g.foot = f.top := mem_outgoing.mp (by rw [out]; simp)
    have next : StrandNext a.hit f g := ⟨join.symm, hit⟩
    have lower : g.top.level = k := Nat.succ.inj ((congrArg Point.level join).trans lev)
    obtain ⟨l, path, stop⟩ := ih g lower
    exact ⟨l, Relation.ReflTransGen.head next path, stop⟩

/-- The incoming segment at the first numbered edit on the strand, or
the terminal segment if the strand reaches the final boundary. -/
def last (f : AssignedStrips.Segment D) : AssignedStrips.Segment D := (a.last_exists f).choose

theorem path_last (f : AssignedStrips.Segment D) : StrandPath a.hit f (a.last f) :=
  (a.last_exists f).choose_spec.1

theorem last_stop (f : AssignedStrips.Segment D) : a.hit (a.last f).top ∨ (a.last f).top.level = 0 :=
  (a.last_exists f).choose_spec.2

theorem follows_last (f : AssignedStrips.Segment D) : StripProduct.Follows f (a.last f) := by
  have path := a.path_last f
  generalize a.last f = g at path ⊢
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih step.1

@[simp] theorem name_last (f : AssignedStrips.Segment D) : a.name (a.last f) = a.name f :=
  a.name_iff.mpr (Or.inr (a.path_last f))

theorem strength_last (f : AssignedStrips.Segment D) : σ (a.last f) = σ f :=
  a.strength_eq (a.name_last f)

@[simp] theorem owner_last (h : Joins D) (f : AssignedStrips.Segment D) :
    owner h (a.last f) = owner h f :=
  ((a.follows_last f).owner_eq h).symm

private theorem eq_of_stop (path : StrandPath a.hit f g) (stop : a.hit f.top ∨ f.top.level = 0) :
    f = g := by
  refine (a.path_bounds path).resolve_right ?_
  rintro ⟨free, _, le⟩
  rw [stop.resolve_left free] at le
  exact (Nat.succ_pos g.i.val).not_ge le

theorem last_of_hit (hit : a.hit f.top) : a.last f = f :=
  (a.eq_of_stop (a.path_last f) (Or.inl hit)).symm

theorem last_of_terminal (zero : f.top.level = 0) : a.last f = f :=
  (a.eq_of_stop (a.path_last f) (Or.inr zero)).symm

@[simp] theorem last_eq_iff : a.last f = a.last g ↔ a.name f = a.name g := by
  rw [← a.name_last f, ← a.name_last g, a.name_iff]
  constructor
  · intro eq
    rw [eq]
    exact Or.inl .refl
  rintro (path | path)
  · exact a.eq_of_stop path (a.last_stop f)
  exact (a.eq_of_stop path (a.last_stop g)).symm

/-- Mark a strand by its last segment. Unused names need no default segment. -/
def label (k : ℕ) : Option (AssignedStrips.Segment D) :=
  if z : ∃ f, a.name f = k then some (a.last z.choose) else none

@[simp] theorem label_name (f : AssignedStrips.Segment D) : a.label (a.name f) = some (a.last f) := by
  have z : ∃ g, a.name g = a.name f := ⟨f, rfl⟩
  rw [label, dite_eq_left z, a.last_eq_iff.mpr z.choose_spec]

theorem label_live {i k : ℕ} (hk : k ∈ a.live i) :
    ∃ f, a.label k = some f ∧ a.name f = k := by
  change k ∈ (a.live i).val at hk
  rw [a.live_eq (a.cut_spec i)] at hk
  obtain ⟨f, _, rfl⟩ := Multiset.mem_map.mp hk
  exact ⟨a.last f, a.label_name f, a.name_last f⟩

theorem label_inj {i j k l : ℕ} (hk : k ∈ a.live i) (hl : l ∈ a.live j)
    (eq : a.label k = a.label l) : k = l := by
  obtain ⟨f, hf, nf⟩ := a.label_live hk
  obtain ⟨g, hg, ng⟩ := a.label_live hl
  rw [hf, hg] at eq
  exact nf.symm.trans ((congrArg a.name (Option.some.inj eq)).trans ng)

end Strands.Book

end PeriodicEuler
end
end
