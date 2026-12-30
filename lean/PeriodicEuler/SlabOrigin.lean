-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabEndpoint
public import PeriodicEuler.SlabSpeeds
public import PeriodicEuler.SlabWord

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open PrefixLink.CrossingGeometry
set_option autoImplicit false

/-- At the ends of a positive flight, the first and last positions may
coincide modulo one but cannot do so at both ends. -/
def Wrapped (x y : Speed) (i k : ℕ) : Prop :=
  x i ≤ x k + 1 ∧ y i ≤ y k + 1 ∧ (x i ≠ x k + 1 ∨ y i ≠ y k + 1)

theorem wrapped {l : List ℕ} {x y : Speed} (h : l.Pairwise (fun i j =>
    x i ≤ x j ∧ x j ≤ x i + 1 ∧ y i ≤ y j ∧ y j ≤ y i + 1 ∧
    (x i ≠ x j ∨ y i ≠ y j) ∧ (x j ≠ x i+1 ∨ y j ≠ y i+1))) :
    ∀ i ∈ l, ∀ j ∈ l, Wrapped x y i j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    intro i hi j hj
    rcases List.mem_cons.mp hi with rfl|mi <;> rcases List.mem_cons.mp hj with rfl|mj
    · exact ⟨by linarith,by linarith,.inl (by linarith)⟩
    · obtain ⟨p,_,q,_⟩ := head j mj
      exact ⟨by linarith,by linarith,.inl (by linarith)⟩
    · obtain ⟨_,p,_,q,_,ne⟩ := head i mi
      exact ⟨p,q,ne⟩
    exact ih tail i mi j mj

theorem mem_word {G : Gas} {f : Data} {w : Bool} {x v : Speed}
    {l : List ℕ} {g : Backward.Front} :
    g ∈ word f G w x v l ↔ ∃ i ∈ l, (f i).backward G w (x i) (v i) = g := by
  cases w <;> simp [word]

theorem seam {G : Gas} {f : Data} {w : Bool} {x v : Speed} {l : List ℕ} {T : ℝ}
    (h : ∀ i ∈ l, ∀ j ∈ l, Wrapped x (fun i => x i - v i*T) i j) :
    ∀ g ∈ word f G w x v l, ∀ a ∈ word f G w x v l,
      g.x ≤ a.x + 1 ∧ g.pos T ≤ a.pos T + 1 ∧
      (g.x ≠ a.x + 1 ∨ g.pos T ≠ a.pos T + 1) := by
  intro g hg a ha
  obtain ⟨i,hi,rfl⟩ := mem_word.mp hg
  obtain ⟨j,hj,rfl⟩ := mem_word.mp ha
  cases w
  · obtain ⟨u,z,ne⟩ := h j hj i hi
    simp only [Entry.backward,Bool.false_eq_true,ite_false,Backward.Front.pos]
    refine ⟨by linarith only [u],by linarith only [z],?_⟩
    rcases ne with ne | ne
    · exact .inl (fun eq => ne (by linarith only [eq]))
    exact .inr (fun eq => ne (by linarith only [eq]))
  exact h i hi j hj

namespace Driver.End.FlightAt
variable {G : Gas} {base : State} {m : GasSolver G base} {initial : Profile}
    {plan : Sampling.Plan m.F initial} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {t : ℝ} (f : z.FlightAt t)
    (cut : d.A.Endpoint (initial ((plan.grid j).grid.cut 0)) f.x f.F ∅)

def atCut (r : ℝ) : Speed := fun i => cut.lift i + f.v i * r

def period (w : Bool) (r : ℝ) :=
  word f.x.entries G w (f.atCut cut r) f.v cut.word

theorem wordData (start : initial ((plan.grid j).grid.cut 0) ∈ closedBall base d.R)
    (w : Bool) {l r : ℝ} (hl : 0 ≤ l) (lt : l < r) (hr : r ≤ f.Δ) :
    let fs := f.period cut w r
    Backward.Diagram (G.soundSpeed cut.cut) (r-l) fs ∧
    Backward.Bounded (G.soundSpeed cut.cut) m.J fs ∧
    Backward.far (G.soundSpeed cut.cut) fs = G.soundSpeed cut.cut ∧
    ∀ g ∈ fs, ∀ a ∈ fs, g.x ≤ a.x + 1 ∧ g.pos (r-l) ≤ a.pos (r-l) + 1 ∧
      (g.x ≠ a.x + 1 ∨ g.pos (r-l) ≠ a.pos (r-l) + 1) := by
  have mem (i : ℕ) (hi : i ∈ cut.word) : i ∈ f.F.labels :=
    cut.order.labels ▸ List.mem_toFinset.mpr hi
  have bw : (fun i => f.atCut cut r i - f.v i*(r-l)) = f.atCut cut l := by
    funext i
    unfold atCut
    ring
  have order := f.subflight_pairs cut hl lt hr
  have ord : cut.word.Pairwise (fun i j => f.atCut cut r i ≤ f.atCut cut r j ∧
      f.atCut cut r i - f.v i*(r-l) ≤ f.atCut cut r j - f.v j*(r-l) ∧
      (f.atCut cut r i ≠ f.atCut cut r j ∨
        f.atCut cut r i - f.v i*(r-l) ≠ f.atCut cut r j - f.v j*(r-l))) := by
    refine order.imp fun {i j} h => ?_
    rw [congrFun bw i,congrFun bw j]
    exact ⟨h.2.2.1,h.1,h.2.2.2.2.1.symm⟩
  have fit (i : ℕ) (hi : i ∈ cut.word) :
      ((f.x.entries i).backward G w (f.atCut cut r i) (f.v i)).Speeds :=
    Entry.backward_speeds (f.tune.fits i (mem i hi)) (f.live_sound i (mem i hi)).1.1
      (f.live_sound i (mem i hi)).2.1 w _
  have absLe {a : State} (ha : G.soundSpeed a ∈ Ioo 0 d.A.c ∧ G.soundSpeed a ≤ m.J) :
      |G.soundSpeed a| ≤ m.J := (abs_of_pos ha.1.1).le.trans ha.2
  obtain ⟨dg,bd,last⟩ := cut.chain.backward w (absLe (f.cut_sound cut start)) fit
    (fun i hi => ⟨absLe (f.live_sound i (mem i hi)).1,absLe (f.live_sound i (mem i hi)).2⟩) ord
  refine ⟨dg,bd,last,seam ?_⟩
  rw [bw]
  intro i hi j hj
  obtain ⟨u,v,ne⟩ := wrapped order i hi j hj
  exact ⟨v,u,ne.symm⟩

end Driver.End.FlightAt
end Cycle

end PeriodicEuler
end
end
