-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTransit
public import PeriodicEuler.CycleUnique

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings

variable {G : Gas} {base : State} {m : GasSolver G base}
  {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}

namespace Driver.End
variable {z : d.End} {k : Family} {t u r σ y w : ℝ} {l b : List Leg}

theorem Follows.positive (p : z.Follows k σ t y l) : ∀ a ∈ l, 0 ≤ a.length :=
  fun a ha => (p.valid a ha).1

theorem Follows.duration (p : z.Follows k σ t y l) : 0 ≤ Leg.duration l :=
  List.sum_nonneg fun a ha => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact p.positive q hq

private theorem translate (eq : Int.fract y = Int.fract w) (v : ℝ) :
    Int.fract (y+v) = Int.fract (w+v) := by
  rw [Int.fract_eq_fract] at eq ⊢
  rw [add_sub_add_right_eq_sub]
  exact eq

theorem Follows.shift (p : z.Follows k σ t y l) (eq : Int.fract y = Int.fract w) :
    z.Follows k σ t w l := by
  induction p generalizing w with
  | nil => exact .nil _ _
  | cons run tune time land member side site _ ih =>
    exact .cons run tune time land member side (site.trans eq) (ih (translate eq _))

theorem Follows.append (p : z.Follows k σ t y l)
    (q : z.Follows k σ (t + Leg.duration l) (y + Leg.displacement l (Leg.duration l)) b) :
    z.Follows k σ t y (l++b) := by
  induction p with
  | nil => simpa [Leg.duration,Leg.displacement] using q
  | @cons t y l n x F δ v i run tune time land member side site tail ih =>
    refine .cons run tune time land member side site (ih ?_)
    have len : Leg.duration (⟨δ,v i⟩::l) = δ + Leg.duration l := by
      simp [Leg.duration]
    rw [len,Leg.displacement,min_eq_right (le_add_of_nonneg_right tail.duration),
      add_sub_cancel_left,max_eq_right tail.duration,← add_assoc,← add_assoc] at q
    exact q

/-- One trajectory on the circle, given arbitrary real representatives
at each end. Intermediate mixed edits leave the signed strength fixed. -/
def Reaches (z : d.End) (k : Family) (t u : ℝ) (a b : Front) : Prop :=
  ∃ l, z.Follows k a.σ t a.x l ∧ t + Leg.duration l = u ∧ a.σ = b.σ ∧
    Int.fract (a.x + Leg.displacement l (Leg.duration l)) = Int.fract b.x

variable {a f g : Front}

theorem Reaches.refl : z.Reaches k t t a a :=
  ⟨[],.nil _ _,by simp [Leg.duration],rfl,by simp [Leg.displacement]⟩

theorem Follows.stop (p : z.Follows k σ t y l) (v : ℝ) (hv : Leg.duration l ≤ v) :
    Leg.displacement l v = Leg.displacement l (Leg.duration l) := by
  induction p generalizing v with
  | nil => rfl
  | @cons t y l n x F δ v' i _ _ _ _ _ _ _ tail ih =>
    have len : Leg.duration (⟨δ,v' i⟩::l) = δ + Leg.duration l := by simp [Leg.duration]
    rw [len] at hv ⊢
    have le := le_add_of_nonneg_right (a := δ) tail.duration
    have enough := le_sub_iff_add_le'.mpr hv
    rw [Leg.displacement,Leg.displacement,min_eq_right le,min_eq_right (le.trans hv),
      add_sub_cancel_left,max_eq_right tail.duration,max_eq_right (tail.duration.trans enough),
      ih _ enough]

theorem Reaches.trans (p : z.Reaches k t u a f) (q : z.Reaches k u r f g) :
    z.Reaches k t r a g := by
  obtain ⟨l,p,rfl,hσ,hl⟩ := p
  obtain ⟨b,q,rfl,hσ',hb⟩ := q
  have follow := p.append ((hσ.symm ▸ q : z.Follows k a.σ _ _ _).shift hl.symm)
  have sum := Leg.join (l := l) (r := b) follow.positive _ follow.duration
  refine ⟨l++b,follow,by rw [sum.1,add_assoc],hσ.trans hσ',?_⟩
  rw [sum.2.1,sum.1,add_sub_cancel_left,max_eq_right q.duration]
  rw [p.stop _ (le_add_of_nonneg_right q.duration),← add_assoc]
  exact (translate hl _).trans hb

/-- Assemble an actual track on the covering line. -/
theorem Reaches.track (p : z.Reaches k t u a f) :
    ∃ b : Track, z.Piecewise k t (u-t) b ∧
      (snapshot 0 b).rep = a.rep ∧ (snapshot (u-t) b).rep = f.rep := by
  obtain ⟨l,h,rfl,sign,last⟩ := p
  rw [add_sub_cancel_left]
  let b : Track := ⟨fun s => a.x + Leg.displacement l s,a.σ⟩
  have zero : Leg.displacement l 0 = 0 :=
    (Leg.join (l := []) (r := l) h.positive 0 le_rfl).2.2
  have start : b.x 0 = a.x := by simp [b,zero]
  refine ⟨b,⟨l,?_,rfl,?_⟩,?_,?_⟩
  · rw [start]; exact h
  · intro s _
    rw [start]
  · simp [Front.rep,snapshot,b,zero]
  simp only [Front.rep,snapshot,b,last,sign]

/-- Physical lists are compared up to a cut. The travel relation is
kept on each individual occurrence, even for repeated strengths. -/
def Connects (z : d.End) (k : Family) (t u : ℝ) (l r : List Front) : Prop :=
  ∃ n : ℕ, List.Forall₂ (z.Reaches k t u) ((l.map Front.rep).rotate n) (r.map Front.rep)

namespace Connects
variable {L M N : List Front}

theorem of_cyclic (h : PrefixLink.CrossingGeometry.Cyclic L M) : z.Connects k t t L M := by
  obtain ⟨n,eq⟩ := h
  refine ⟨n,?_⟩
  rw [eq]
  clear eq
  induction M with
  | nil => exact .nil
  | cons _ _ ih => exact .cons Reaches.refl ih

theorem refl : z.Connects k t t L L := of_cyclic ⟨0,by simp⟩

private theorem rotated {α : Type*} {R : α → α → Prop} {a b : List α}
    (p : List.Forall₂ R a b) (n : ℕ) : List.Forall₂ R (a.rotate n) (b.rotate n) := by
  rw [List.rotate_eq_drop_append_take_mod,List.rotate_eq_drop_append_take_mod,p.length_eq]
  exact List.rel_append (List.forall₂_drop _ p) (List.forall₂_take _ p)

theorem trans (p : z.Connects k t u L M) (q : z.Connects k u r M N) :
    z.Connects k t r L N := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  refine ⟨i+j,?_⟩
  rw [← List.rotate_rotate]
  have first := rotated hi j
  clear hi
  generalize (M.map Front.rep).rotate j = l at first hj
  generalize ((L.map Front.rep).rotate i).rotate j = a at first ⊢
  generalize N.map Front.rep = b at hj ⊢
  induction first generalizing b with
  | nil => cases hj; exact .nil
  | cons step _ ih =>
    cases hj with
    | cons q next => exact .cons (step.trans q) (ih _ next)

theorem tracks (p : z.Connects k t u L M) :
    ∃ tr : List Track, PrefixLink.CrossingGeometry.Cyclic L (tr.map (snapshot 0)) ∧
      PrefixLink.CrossingGeometry.Cyclic (tr.map (snapshot (u-t))) M ∧
      ∀ f ∈ tr, z.Piecewise k t (u-t) f := by
  have build {l r : List Front} (h : List.Forall₂ (z.Reaches k t u) l r) :
      ∃ tr : List Track, (tr.map (snapshot 0)).map Front.rep = l.map Front.rep ∧
        (tr.map (snapshot (u-t))).map Front.rep = r.map Front.rep ∧
        ∀ f ∈ tr, z.Piecewise k t (u-t) f := by
    induction h with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons step _ ih =>
      obtain ⟨a,ha,first,last⟩ := step.track
      obtain ⟨tr,b,c,d'⟩ := ih
      exact ⟨a::tr,by simp only [List.map_cons,first,b],by simp only [List.map_cons,last,c],
        fun f hf => (List.mem_cons.mp hf).elim (fun e => e.symm ▸ ha) (d' f)⟩
  have eq (l : List Front) : (l.map Front.rep).map Front.rep = l.map Front.rep := by
    simp only [List.map_map,Function.comp_def,Front.rep,Int.fract_fract]
    rfl
  obtain ⟨i,row⟩ := p
  obtain ⟨tr,h₀,h₁,h⟩ := build row
  refine ⟨tr,⟨i,?_⟩,⟨0,?_⟩,h⟩
  · rw [h₀,List.map_rotate,eq]
  rw [List.rotate_zero,h₁,eq]

end Connects
end Driver.End
end Cycle

end PeriodicEuler
end
end
