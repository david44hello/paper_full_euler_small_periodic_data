-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleBook

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings
open Finiteness TransverseGeneration

namespace TagRows
abbrev Mark := ℕ × Front
abbrev Lane := ℕ × Track

/-- Read a scene in spatial order. Each physical occurrence retains its
generation label and the original sign, and its position is reduced
to the standard representative on the circle. -/
def showRow (F : Scene ℕ) (f : Data) (l : List ℕ) (id : ℕ → ℕ) : List Mark :=
  l.filterMap fun i => (f i).kind.map fun a =>
    (id i, ⟨Int.fract (F.x i),a.2⟩)

def measure (l : List Mark) : Roster := ↑(l.map fun z => (z.1,z.2.σ))

def project (l : List Mark) (fam : ℕ → Family) (k : Family) : List Front :=
  (l.filter (fun z => decide (fam z.1 = k))).map Prod.snd

def sample (t : ℝ) (l : List Lane) : List Mark :=
  l.map fun z => (z.1,(snapshot t z.2).rep)

def remove (x : ℝ) (l : List Mark) := l.filter fun z => !(atSite x z.2)
def packet (x : ℝ) (l : List Mark) := measure (l.filter fun z => atSite x z.2)
def Signed (f : Data) (l : List ℕ) (id : ℕ → ℕ) : Roster :=
  ↑(l.filterMap fun i => (f i).kind.map fun a => (id i,a.2))

def Located (f : Data) (l : List ℕ) (id : ℕ → ℕ) (fam : ℕ → Family) :=
  ∀ i ∈ l, ∀ a, (f i).kind = some a → fam (id i) = a.1

variable {F : Scene ℕ} {l r : List ℕ} {f : Data} {id : ℕ → ℕ}

theorem read : measure (showRow F f l id) = Signed f l id := by
  simp [measure,showRow,Signed,List.map_filterMap,Function.comp_def]

theorem cons {i : ℕ} {a : Family × ℝ} (hi : (f i).kind = some a) :
    showRow F f (i::l) id = (id i,⟨Int.fract (F.x i),a.2⟩) :: showRow F f l id := by
  simp [showRow,hi]

theorem append : showRow F f (l++r) id = showRow F f l id ++ showRow F f r id :=
  List.filterMap_append

theorem rotated (rot : ∃ n, l.rotate n = r) :
    ∃ n, (showRow F f l id).rotate n = showRow F f r id := by
  obtain ⟨a,b,rfl,rfl⟩ := split_rotation rot
  rw [append,append]
  exact ⟨_,List.rotate_append_length_eq _ _⟩

end TagRows
end Cycle

end PeriodicEuler
end
end
