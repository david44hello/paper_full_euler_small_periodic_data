-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CyclePassing
public import PeriodicEuler.CyclePiece

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle.Driver.End.Passes
open Crossings PrefixLink.CrossingGeometry

variable {G : Gas} {base : State} {m : GasSolver G base} {U : Profile}
  {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}
  {z : d.End} {k : Family} {t u r : ℝ} {L M N : List Front}

/-- With the cuts aligned, join each occurrence and retain the ordered
snapshots throughout both closed intervals. -/
private theorem join_aligned {xs ys : List Track}
    (pairs : List.Forall₂ (fun f g => (snapshot (u-t) f).rep = (snapshot 0 g).rep) xs ys)
    (p : ∀ f ∈ xs, z.Piecewise k t (u-t) f)
    (q : ∀ g ∈ ys, z.Piecewise k u (r-u) g) :
    ∃ tr : List Track, (∀ h ∈ tr, z.Piecewise k t (r-t) h) ∧
      (∀ a ∈ Icc t u, (tr.map (snapshot (a-t))).map Front.rep =
        (xs.map (snapshot (a-t))).map Front.rep) ∧
      (∀ a ∈ Icc u r, (tr.map (snapshot (a-t))).map Front.rep =
        (ys.map (snapshot (a-u))).map Front.rep) := by
  induction pairs with
  | nil => exact ⟨[],by simp,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons eq _ ih =>
    simp only [List.forall_mem_cons] at p q
    obtain ⟨h,ph,hl,hr⟩ := Piecewise.join p.1 q.1 eq
    obtain ⟨tr,legs,left,right⟩ := ih p.2 q.2
    refine ⟨h::tr,List.forall_mem_cons.mpr ⟨ph,legs⟩,?_,?_⟩
    · intro a ha
      simp only [List.map_cons,hl a ha,left a ha]
    intro a ha
    simp only [List.map_cons,hr a ha,right a ha]

/-- Concatenate passes at a common roster. The first pass supplies the
observation at the joining time whenever that time is in the new interval. -/
theorem trans (p : z.Passes k t u L M) (q : z.Passes k u r M N) :
    z.Passes k t r L N := by
  obtain ⟨tu,xs,⟨i,first⟩,⟨b,arrive⟩,px,ox⟩ := p
  obtain ⟨ur,ys,⟨c,depart⟩,last,py,oy⟩ := q
  have pairs : (((xs.rotate (b+c)).map (snapshot (u-t))).map Front.rep) =
      (ys.map (snapshot 0)).map Front.rep := by
    rw [List.map_rotate,List.map_rotate,← List.rotate_rotate,arrive,depart]
  rw [← List.forall₂_eq_eq_eq] at pairs
  simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at pairs
  obtain ⟨tr,legs,left,right⟩ := join_aligned pairs
    (fun f hf => px f (List.mem_rotate.mp hf)) py
  refine ⟨tu.trans ur,tr,⟨i+(b+c),?_⟩,?_,legs,?_⟩
  · have start := left t ⟨le_rfl,tu⟩
    rw [sub_self] at start
    rw [start,List.map_rotate,List.map_rotate,← List.rotate_rotate,first]
  · obtain ⟨n,hn⟩ := last
    exact ⟨n,by rw [right r ⟨ur,le_rfl⟩,hn]⟩
  intro a ha ht events D models R s
  rcases le_or_gt a u with au|ua
  · rw [Same,left a ⟨ha.1.le,au⟩,List.map_rotate,List.map_rotate]
    exact List.Perm.trans (ox a ⟨ha.1,au⟩ ht events models R s) (List.rotate_perm _ _).symm
  rw [Same,right a ⟨ua.le,ha.2⟩]
  exact oy a ⟨ua,ha.2⟩ ht events models R s

end Cycle.Driver.End.Passes
end PeriodicEuler
end
end
