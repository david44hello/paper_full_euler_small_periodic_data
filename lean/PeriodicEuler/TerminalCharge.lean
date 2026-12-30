-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabSchedule

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace TerminalCharge
open AssignedStrips
open Cycle.SlabMoves
set_option autoImplicit false

variable {D : Run} {σ : AssignedStrips.Segment D → ℝ} {X : Point}

/-- A single integer label for each occurrence, independent of its
strength. A fan can contain many equal strengths at a common foot. -/
def code (D : Run) : AssignedStrips.Segment D ↪ ℕ :=
  let _ := Fintype.ofFinite (AssignedStrips.Segment D)
  ⟨fun f => (Fintype.equivFin _ f).val, Fin.val_injective.comp (Fintype.equivFin _).injective⟩

def extend {α : Type} (a : α) (f : AssignedStrips.Segment D → α) (j : ℕ) : α :=
  if hj : ∃ i, code D i = j then f hj.choose else a

theorem extend_code {α : Type} (a : α) (f : AssignedStrips.Segment D → α)
    (g : AssignedStrips.Segment D) :
    extend a f (code D g) = f g := by
  have h : ∃ i, code D i = code D g := ⟨g,rfl⟩
  rw [extend,dite_eq_left h,(code D).injective h.choose_spec]

def born (D : Run) (X : Point) : Finset (AssignedStrips.Segment D) :=
  let _ := Fintype.ofFinite (AssignedStrips.Segment D)
  Finset.univ.filter fun f => f.foot = X

theorem born_val : (born D X).val = outgoing D X := rfl

def fan (D : Run) (X : Point) := (born D X).map (code D)

theorem fan_sign
    (h : (∀ f ∈ outgoing D X, 0 ≤ σ f) ∨ (∀ f ∈ outgoing D X, σ f ≤ 0)) :
    (∀ i ∈ fan D X, 0 ≤ extend 0 σ i) ∨ (∀ i ∈ fan D X, extend 0 σ i ≤ 0) := by
  rcases h with h|h
  · left
    intro i hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hi
    rw [extend_code]
    exact h f (Finset.mem_val.mpr hf)
  right
  intro i hi
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hi
  rw [extend_code]
  exact h f (Finset.mem_val.mpr hf)

structure Site (σ : AssignedStrips.Segment D → ℝ) (X : Point) : Prop where
  sign : (∀ f ∈ outgoing D X, 0 ≤ σ f) ∨ (∀ f ∈ outgoing D X, σ f ≤ 0)

namespace Site
variable (a : Site σ X)

def vertex (a : Site σ X) : Charge.Vertex where
  incoming := (incoming D X).map σ
  fan := fan D X
  σ := extend 0 σ
  sign := fan_sign a.sign

theorem full (a : Site σ X) :
    a.vertex.fan.val.map a.vertex.σ = (outgoing D X).map σ := by
  change ((born D X).val.map (code D)).map (extend 0 σ) = _
  rw [Multiset.map_map,born_val]
  exact Multiset.map_congr rfl (fun f _ => extend_code _ _ _)

/-- An arrival has a single point for every incident front. At a
birth the upper point of the newborn segment determines its strip. -/
def tag (D : Run) (X : Point) : Charge.Label → Point
  | none => X
  | some i => extend (D := D) X AssignedStrips.Segment.top i

def chosen (a : Site σ X) (P : Point) :=
  a.vertex.labels.filter fun c => Below D (tag D X c) P

theorem inputs (P : Index D) (h : Joins D) :
    a.vertex.inputs (a.chosen P.val) = (StripMoves.restrict h P (incoming D X)).map σ := by
  have eq : StripMoves.restrict h P (incoming D X) =
      if Below D X P.val then incoming D X else 0 := by
    unfold StripMoves.restrict
    split
    · next yes =>
      exact Multiset.filter_eq_self.mpr fun f hf =>
        (owner_iff h f P).mpr ((mem_incoming.mp hf).symm ▸ yes)
    next no =>
      exact Multiset.filter_eq_nil.mpr fun f hf e =>
        no ((mem_incoming.mp hf) ▸ (owner_iff h f P).mp e)
  rw [eq]
  by_cases hx : a.vertex.incoming = 0
  · change (incoming D X).map σ = 0 at hx
    simp only [Charge.Vertex.inputs,vertex,hx,ite_self]
    split <;> simp [hx]
  simp only [Charge.Vertex.inputs,chosen,Charge.Vertex.labels,ite_eq_right hx,Finset.mem_filter,
    Finset.mem_singleton,true_and,tag]
  split <;> simp [vertex]

theorem outputs (P : Index D) (h : Joins D) :
    a.vertex.outputs (a.chosen P.val) = (StripMoves.restrict h P (outgoing D X)).map σ := by
  by_cases hx : a.vertex.incoming = 0
  · have keep : a.vertex.selected (a.chosen P.val) =
        ((born D X).filter (fun f => owner h f = P)).map (code D) := by
      ext i
      simp only [Charge.Vertex.selected,chosen,Charge.Vertex.labels,ite_eq_left hx,
        Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨hi,_,hb⟩
        obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hi
        rw [tag,extend_code] at hb
        exact Finset.mem_map.mpr ⟨_,Finset.mem_filter.mpr ⟨hf,(owner_iff h f P).mpr hb⟩,rfl⟩
      intro hi
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hf
      have incl : code D f ∈ a.vertex.fan := Finset.mem_map.mpr ⟨_,mem,rfl⟩
      exact ⟨incl,⟨_,incl,rfl⟩,by rw [tag,extend_code]; exact (owner_iff h f P).mp eq⟩
    rw [Charge.Vertex.outputs,keep,Finset.map_val,Multiset.map_map,Finset.filter_val,born_val]
    exact Multiset.map_congr rfl fun _ _ => extend_code _ _ _
  obtain ⟨f,hf⟩ := Multiset.exists_mem_of_ne_zero
    (show incoming D X ≠ 0 from fun he => hx (by simp [vertex,he]))
  have member (g : AssignedStrips.Segment D) (hg : g ∈ outgoing D X) :
      owner h g = P ↔ Below D X P.val := by
    have top := mem_incoming.mp hf
    rw [← owner_through h (top.trans (mem_outgoing.mp hg).symm),owner_iff,top]
  simp only [Charge.Vertex.outputs,Charge.Vertex.selected,ite_eq_right hx,chosen,
    Charge.Vertex.labels,Finset.mem_filter,Finset.mem_singleton,true_and,tag]
  unfold StripMoves.restrict
  split
  · next yes =>
    rw [Multiset.filter_eq_self.mpr (fun g hg => (member g hg).mpr yes)]
    exact a.full
  next no =>
    rw [Multiset.filter_eq_nil.mpr (fun g hg e => no ((member g hg).mp e))]
    rfl

theorem charge (P : Index D) (h : Joins D) :
    a.vertex.charge (a.chosen P.val) =
      |((StripMoves.restrict h P (outgoing D X)).map σ).sum -
        ((StripMoves.restrict h P (incoming D X)).map σ).sum| := by
  rw [Charge.Vertex.charge,Charge.Vertex.change,a.outputs P h,a.inputs P h]

end Site
end TerminalCharge

end PeriodicEuler
end
end
