-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FirstStep
public import PeriodicEuler.FanReadout

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle

open FreeFlight PrefixLink.CrossingGeometry

/-! Physical and residual labels on one moving circle. A representative
of the circular order may be cut inside a single packet, so the last
coordinate is allowed to equal the first plus one. At an unresolved
site the faster front is first. Resolved packets are ordered by the
nominal speeds of their next flight. -/

abbrev Pending := Finset (ℕ × ℕ)
abbrev Speed := ℕ → ℝ

structure Entry where
  left : State
  right : State
  kind : Option (Family × ℝ)

def Entry.strength (f : Entry) : ℝ :=
  match f.kind with
  | none => dist f.left f.right
  | some a => a.2

def Entry.nominal (G : Gas) (c : ℝ) (f : Entry) : ℝ :=
  match f.kind with
  | none => c
  | some a => LaunchSpeeds.Front.nominal G ⟨0,f.left,f.right,a⟩

def Entry.Legal (G : Gas) (b : State) (ε : ℝ) (f : Entry) : Prop :=
  match f.kind with
  | none => f.left ≠ f.right
  | some a => InitialFans.Edge G b (2*ε) f.left a f.right

def Entry.Fits (G : Gas) (c v : ℝ) (f : Entry) : Prop :=
  match f.kind with
  | none => v = c
  | some a => LaunchSpeeds.Front.Fits G ⟨0,f.left,f.right,a⟩ v

abbrev Data := ℕ → Entry

def nominal (G : Gas) (c : ℝ) (f : Data) : Speed := fun i => (f i).nominal G c

/-- This path is linear in space. The cyclic word has the same state
at both ends. -/
inductive Chain (f : Data) : State → List ℕ → State → Prop where
  | nil (l : State) : Chain f l [] l
  | cons {i : ℕ} {s : List ℕ} {r : State} (tail : Chain f (f i).right s r) :
    Chain f (f i).left (i::s) r

variable {f g : Data} {a b c : State} {l r : List ℕ}

theorem Chain.append (h : Chain f a l b) (k : Chain f b r c) : Chain f a (l++r) c := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem Chain.split (h : Chain f a (l++r) b) : ∃ m, Chain f a l m ∧ Chain f m r b := by
  induction l generalizing a with
  | nil => exact ⟨a,.nil _,h⟩
  | cons i l ih =>
    cases h with
    | cons tail =>
      obtain ⟨m,first,last⟩ := ih tail
      exact ⟨m,.cons first,last⟩

theorem Chain.congr (h : Chain f a l b) (eq : ∀ i ∈ l, g i = f i) : Chain g a l b := by
  induction h with
  | nil => exact .nil _
  | @cons i s r _ ih =>
    have sub : ∀ j ∈ s, g j = f j := fun j hj => eq j (List.mem_cons_of_mem _ hj)
    have out := ih sub
    have e := eq i List.mem_cons_self
    rw [← e] at out ⊢
    exact .cons out

def Tied (v : Speed) (p : Pending) (i j : ℕ) : Prop :=
  (i,j) ∈ p ∨ ((j,i) ∉ p ∧ v i < v j)

structure Before (v x : Speed) (p : Pending) (i j : ℕ) : Prop where
  left : x i ≤ x j
  right : x j ≤ x i + 1
  tie : x i = x j → Tied v p i j
  seam : x j = x i + 1 → Tied v p j i

/-- The linear representatives, their circular order and the pending
pairs. The auxiliary x coordinates can differ from F.x by integers. -/
structure Order (F : Scene ℕ) (v : Speed) (p : Pending) (x : Speed) (l : List ℕ) : Prop where
  unique : l.Nodup
  labels : l.toFinset = F.labels
  site : ∀ i ∈ l, Int.fract (x i) = F.site i 0
  pairs : l.Pairwise (Before v x p)

def Cyclic (F : Scene ℕ) (v : Speed) (p : Pending) (f : Data) : Prop :=
  ∃ x l a, Order F v p x l ∧ Chain f a l a

structure StateRow (G : Gas) (b : State) (c ε : ℝ) (F : Scene ℕ) (p : Pending)
    (f : Data) : Prop where
  cyclic : Cyclic F (nominal G c f) p f
  legal : ∀ i ∈ F.labels, (f i).Legal G b ε
  strength : ∀ i ∈ F.labels, F.σ i = (f i).strength

def Inside (Ω : Set State) (F : Scene ℕ) (f : Data) :=
  ∀ i ∈ F.labels, (f i).left ∈ Ω ∧ (f i).right ∈ Ω

/-- All bystanders retain their complete physical records. The list
of outgoing names need not agree with any particular allocation order. -/
def splice (f g : Data) (new : List ℕ) : Data :=
  fun i => if i ∈ new then g i else f i

def replace (F : Scene ℕ) (p : ℕ × ℕ) (new : List ℕ) (v σ : Speed) : Scene ℕ where
  labels := ((F.labels.erase p.1).erase p.2) ∪ new.toFinset
  x i := if i ∈ new then F.x p.1 else F.x i
  speed i := if i ∈ new then v i else F.speed i
  σ i := if i ∈ new then σ i else F.σ i

structure Packet (G : Gas) (b : State) (c ε : ℝ) (F : Scene ℕ) (f : Data)
    (p : ℕ × ℕ) (g : Data) (new : List ℕ) : Prop where
  fresh : ∀ i ∈ new, i ∉ F.labels
  unique : new.Nodup
  chain : Chain g (f p.1).left new (f p.2).right
  legal : ∀ i ∈ new, (g i).Legal G b ε
  ordered : new.Pairwise (fun i j => nominal G c g i < nominal G c g j)

def result (G : Gas) (c : ℝ) (F : Scene ℕ) (p : ℕ × ℕ) (g : Data) (new : List ℕ) :=
  replace F p new (nominal G c g) (fun i => (g i).strength)

end Cycle
end PeriodicEuler
end
end
