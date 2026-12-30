-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagRows

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings
open Finiteness TransverseGeneration LocalGeneration BornTags.History

namespace TagRows

/-- Use the same signed relative speed margins for all rows of a
prefix, including its possibly unfinished last flight. -/
structure Band where
  v : ℝ
  J : ℝ
  pos : 0 < v
  cap : v ≤ J

def Band.lo (b : Band) : Family → ℝ
  | .fast => b.v
  | .slow => -b.J
  | .contact => 0

def Band.hi (b : Band) : Family → ℝ
  | .fast => b.J
  | .slow => -b.v
  | .contact => 0

abbrev Names := ℕ → Family
abbrev Label := ℕ → ℕ

/-- At time T every path is specified at least up to T. -/
structure Bound (b : Band) (fam : Names) (N : ℕ) (T : ℝ) (l : List Lane) : Prop where
  limit : ∀ a ∈ l, a.1 < N
  moves : ∀ a ∈ l, Diagram.Moves (b.lo (fam a.1)) (b.hi (fam a.1)) T a.2

/-- Extension of the active row by a period of motion. -/
def Extends (T : ℝ) (l r : List Lane) : Prop :=
  ∀ a ∈ Icc (0:ℝ) T, sample a r = sample a l

/-- Interpret all amplitudes at once. This yields a label for every
physical occurrence, including multiple equal strengths. -/
def Live (F : Scene ℕ) (f : Data) (id : Label) (fam : Names) :=
  ∀ i ∈ F.labels, ∀ a, (f i).kind = some a → fam (id i) = a.1

def Static (a : List Mark) : List Lane :=
  a.map fun z => (z.1,⟨fun _ => z.2.x,z.2.σ⟩)

def exchange (old fresh : Label) (e : Ticket) : Label :=
  fun i => if i ∈ e.names then fresh i else old i

/-- A shift in circular cut changes neither the initial roster nor
the signed labels at a point. -/
def Rot (l r : List Mark) := List.IsRotated l r

def markCount (d : Diagram) (ε : ℝ) := pointer d ε (firstRow d)

def tags (d : Diagram) (ε : ℝ) (q : Marking) (i : ℕ) : Tags :=
  ⟨(q.parents i).1,(q.parents i).2,markCount d ε i⟩

def gen (d : Diagram) (ε : ℝ) (q : Marking) :=
  (sequential d ε (fun _ => firstRow d) q.parents).gen

def onSite (d : Diagram) (q : Marking) (ε : ℝ) (i : ℕ) : Prop :=
  let pre := sample (d.dt i) (q.row i)
  let post := sample 0 (q.row (i+1))
  let x := d.site i
  Rot (remove x pre) (remove x post) ∧
  packet x pre = (tags d ε q i).incoming (d.event i) ∧
  packet x post = (tags d ε q i).outgoing (gen d ε q i) ε (d.event i)

variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {z : Memory}

structure Scheme (A : Clock m) (z : Memory) where
  reel : Reel A z
  init : Family → List Front
  band : Band

namespace Scheme
variable (g : Scheme A z)

def d := g.reel.d g.init (fun _ _ => [])
def count := markCount g.d A.ε

/-- The mixed encounter is attached to the physical row that is
active at its time and to the exact signed label passing the ray. -/
def witness (q : Marking) (i : ℕ) (e : Ticket) :=
  let p := Ticket.rayStamp z e g.d
  ∃ a ∈ sample p.offset (q.row p.row), a.1 = q.partner i ∧
    e.before.site e.pair.2 0 = a.2.x ∧
    (e.trace e.pair.2).kind = some (q.family a.1,a.2.σ)

structure Tables (q : Marking) (x : Memory) (t : ℝ) : Prop where
  initial : measure (sample 0 (q.row 0)) = firstRow g.d
  bound : ∀ i ≤ x.size, Bound g.band q.family (g.count x.size)
    (TurnCount.span g.d x.size t i) (q.row i)
  launch : ∀ i ≤ x.size, ∀ k, List.IsRotated ((g.d.stage i k).map Front.rep)
    (project (sample 0 (q.row i)) q.family k)
  arrive : ∀ i, ∀ hi : i < z.size, i < x.size → ∀ k,
    List.IsRotated (project (sample (g.d.dt i) (q.row i)) q.family k)
      (((g.reel.cut i hi).inputs k).map Front.rep)
  sites : ∀ i < x.size, onSite g.d q A.ε i
  mixed : ∀ i, ∀ hi : i < (Ticket.mixed x).length, g.witness q i (Ticket.mixed x)[i]

/-- The open row ends at the current scene, regardless of which cut
has been chosen to read it. -/
structure StateAt (x : Memory) (F : Scene ℕ) (s : Pending) (t : ℝ) where
  q : Marking
  label : Label
  tables : g.Tables q x t
  live : Live F x.entries label q.family
  small : ∀ i ∈ F.labels, (x.entries i).kind.isSome → label i < g.count x.size
  row : ∀ {y l}, Order F (nominal G A.c x.entries) s y l →
    Rot (sample (t-g.d.time x.size) (q.row x.size)) (showRow F x.entries l label)

end Scheme
end TagRows
end Cycle

end PeriodicEuler
end
end
