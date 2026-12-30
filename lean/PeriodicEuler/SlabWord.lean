-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleFlight
public import PeriodicEuler.Backward

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle FreeFlight PrefixLink.CrossingGeometry
open Backward (Diagram Bounded)
open scoped Classical

def Cycle.Entry.backward (e : Entry) (G : Gas) (w : Bool) (x v : ℝ) : Backward.Front where
  x := if w then x else -x
  v := if w then v else -v
  left := G.soundSpeed (if w then e.left else e.right)
  right := G.soundSpeed (if w then e.right else e.left)
  kind := match e.kind with
    | none => .transverse
    | some a => if a.1 = (if w then Family.fast else Family.slow) then
                  (if a.2 < 0 then .shock else .rare)
                else .transverse

def Cycle.word (f : Data) (G : Gas) (w : Bool) (x v : Speed) (l : List ℕ) :=
  (if w then l.reverse else l).map fun i => (f i).backward G w (x i) (v i)

private def wordFront (f : Data) (G : Gas) (w : Bool) (x v : Speed) (i : ℕ) :
    Backward.Front :=
  (f i).backward G w (x i) (v i)

private def wordOrdered (x v : Speed) (T : ℝ) (i j : ℕ) : Prop :=
  x i ≤ x j ∧ x i - v i*T ≤ x j - v j*T ∧
    (x i ≠ x j ∨ x i - v i*T ≠ x j - v j*T)

private def wordBelow (T : ℝ) (g h : Backward.Front) : Prop :=
  g.x ≤ h.x ∧ g.pos T ≤ h.pos T ∧ (g.x ≠ h.x ∨ g.pos T ≠ h.pos T)

private theorem word_add {c T : ℝ} {h : Backward.Front} {fs : List Backward.Front}
    (tail : Backward.Diagram c T fs) (adj : Backward.far c fs = h.left)
    (speed : h.Speeds) (ord : ∀ g ∈ fs, wordBelow T g h) :
    Backward.Diagram c T (h :: fs) := by
  exact Backward.Diagram.add tail adj speed
    (fun g hg => (ord g hg).1)
    (fun g hg => (ord g hg).2.1)
    (fun g hg => (ord g hg).2.2)

private theorem word_extend {c T : ℝ} {g : Backward.Front} {fs : List Backward.Front}
    (hd : Backward.Diagram g.right T fs) (hc : c = g.left)
    (hg : g.Speeds) (ho : ∀ h ∈ fs, wordBelow T g h) :
    Backward.Diagram c T (fs ++ [g]) ∧
    Backward.far c (fs ++ [g]) = Backward.far g.right fs := by
  induction hd with
  | empty =>
      refine ⟨?_, rfl⟩
      change Backward.Diagram c T [g]
      exact word_add Backward.Diagram.empty hc hg (by simp)
  | @add h hs tail adj speed start finish distinct ih =>
      obtain ⟨d, e⟩ := ih (fun k hk => ho k (List.mem_cons.mpr (Or.inr hk)))
      refine ⟨word_add (h := h) d (e.trans adj) speed ?_, rfl⟩
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact ⟨start k hk, finish k hk, distinct k hk⟩
      · rw [List.mem_singleton.mp hk]
        exact ho h (by simp)

private theorem word_reflect {f : Data} {G : Gas} {x v : Speed} {T : ℝ} {i j : ℕ}
    (h : wordOrdered x v T i j) :
    wordBelow T (wordFront f G false x v j) (wordFront f G false x v i) := by
  have hp (k : ℕ) :
      (wordFront f G false x v k).pos T = -(x k - v k*T) := by
    change -(x k) - (-(v k))*T = -(x k - v k*T)
    ring
  have hn {p q : ℝ} (hne : p ≠ q) : -q ≠ -p := by
    intro he
    apply hne
    linarith only [he]
  unfold wordBelow
  rw [hp j, hp i]
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨neg_le_neg h₁, neg_le_neg h₂, ?_⟩
  rcases h₃ with h₃ | h₃
  · exact Or.inl (hn h₃)
  · exact Or.inr (hn h₃)

private theorem word_true {f : Data} {a b : State} {l : List ℕ} {G : Gas}
    {x v : Speed} {T : ℝ} (chain : Cycle.Chain f a l b)
    (fit : ∀ i ∈ l, (wordFront f G true x v i).Speeds)
    (ord : l.Pairwise (wordOrdered x v T)) :
    Backward.Diagram (G.soundSpeed a) T (l.reverse.map (wordFront f G true x v)) ∧
    Backward.far (G.soundSpeed a) (l.reverse.map (wordFront f G true x v)) =
      G.soundSpeed b := by
  induction chain with
  | nil a =>
      exact ⟨Backward.Diagram.empty, rfl⟩
  | @cons i s r tail ih =>
      obtain ⟨ho, hs⟩ := List.pairwise_cons.mp ord
      obtain ⟨d, e⟩ := ih
        (fun j hj => fit j (List.mem_cons.mpr (Or.inr hj))) hs
      have edge : ∀ g ∈ s.reverse.map (wordFront f G true x v),
          wordBelow T (wordFront f G true x v i) g := by
        intro g hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        exact ho j (List.mem_reverse.mp hj)
      obtain ⟨d', e'⟩ := word_extend
        (c := G.soundSpeed (f i).left)
        (g := wordFront f G true x v i)
        d rfl (fit i (by simp)) edge
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      exact ⟨d', e'.trans e⟩

private theorem word_false {f : Data} {a b : State} {l : List ℕ} {G : Gas}
    {x v : Speed} {T : ℝ} (chain : Cycle.Chain f a l b)
    (fit : ∀ i ∈ l, (wordFront f G false x v i).Speeds)
    (ord : l.Pairwise (wordOrdered x v T)) :
    Backward.Diagram (G.soundSpeed b) T (l.map (wordFront f G false x v)) ∧
    Backward.far (G.soundSpeed b) (l.map (wordFront f G false x v)) =
      G.soundSpeed a := by
  induction chain with
  | nil a =>
      exact ⟨Backward.Diagram.empty, rfl⟩
  | @cons i s r tail ih =>
      obtain ⟨ho, hs⟩ := List.pairwise_cons.mp ord
      obtain ⟨d, e⟩ := ih
        (fun j hj => fit j (List.mem_cons.mpr (Or.inr hj))) hs
      refine ⟨word_add (h := wordFront f G false x v i)
        d e (fit i (by simp)) ?_, rfl⟩
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      exact word_reflect (f := f) (G := G) (ho j hj)

private theorem word_rare_bound {g : Backward.Front} {M : ℝ}
    (hs : g.Speeds) (hl : |g.left| ≤ M) (hr : |g.right| ≤ M)
    (hk : g.kind = .rare) : |g.v| ≤ M := by
  simp only [Backward.Front.Speeds, hk] at hs
  exact abs_le.mpr
    ⟨(abs_le.mp hl).1.trans hs.1.le, hs.2.le.trans (abs_le.mp hr).2⟩

private theorem word_bounded {f : Data} {a : State} {l : List ℕ} {G : Gas}
    {x v : Speed} {M : ℝ} (w : Bool)
    (base : |G.soundSpeed a| ≤ M)
    (fit : ∀ i ∈ l, ((f i).backward G w (x i) (v i)).Speeds)
    (small : ∀ i ∈ l, |G.soundSpeed (f i).left| ≤ M ∧ |G.soundSpeed (f i).right| ≤ M) :
    Backward.Bounded (G.soundSpeed a) M (word f G w x v l) := by
  refine ⟨base, ?_⟩
  intro g hg
  unfold Cycle.word at hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' : i ∈ l := by
    cases w <;> simpa using hi
  have bounds :
      |((f i).backward G w (x i) (v i)).left| ≤ M ∧
      |((f i).backward G w (x i) (v i)).right| ≤ M := by
    cases w
    · exact ⟨(small i hi').2, (small i hi').1⟩
    · exact small i hi'
  exact ⟨bounds.2, word_rare_bound (fit i hi') bounds.1 bounds.2⟩

/-- A cyclic state chain yields the actual diagram in both orientations. -/
theorem Cycle.Chain.backward {f : Data} {a : State} {l : List ℕ} {G : Gas}
    {x v : Speed} {T M : ℝ} (w : Bool) (chain : Chain f a l a)
    (base : |G.soundSpeed a| ≤ M)
    (fit : ∀ i ∈ l, ((f i).backward G w (x i) (v i)).Speeds)
    (small : ∀ i ∈ l, |G.soundSpeed (f i).left| ≤ M ∧ |G.soundSpeed (f i).right| ≤ M)
    (ord : l.Pairwise (fun i j => x i ≤ x j ∧ x i - v i*T ≤ x j - v j*T ∧
      (x i ≠ x j ∨ x i - v i*T ≠ x j - v j*T))) :
    Backward.Diagram (G.soundSpeed a) T (word f G w x v l) ∧
    Bounded (G.soundSpeed a) M (word f G w x v l) ∧ Backward.far (G.soundSpeed a) (word f G w x v l) = G.soundSpeed a := by
  have hd :
      Backward.Diagram (G.soundSpeed a) T (word f G w x v l) ∧
      Backward.far (G.soundSpeed a) (word f G w x v l) = G.soundSpeed a := by
    cases w
    · exact word_false (G := G) (x := x) (v := v) (T := T) chain fit ord
    · exact word_true (G := G) (x := x) (v := v) (T := T) chain fit ord
  exact ⟨hd.1, word_bounded (f := f) (a := a) (G := G) (x := x) (v := v)
    w base fit small, hd.2⟩

end PeriodicEuler
end
end
