-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleCut
public import PeriodicEuler.SliceRotate

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace PrefixLink.CrossingGeometry
open Crossings
variable {l r : List Front}

private theorem filt_rep (l : List Front) (x : ℝ) :
    (l.map Front.rep).filter (atSite x) = (l.filter (atSite x)).map Front.rep := by
  simp only [List.filter_map,Function.comp_def,atSite,Front.rep,Int.fract_fract]
  rfl

theorem Cyclic.local_eq (h : Cyclic l r) (x : ℝ) :
    (↑(localSigns x l) : Multiset ℝ) = ↑(localSigns x r) := by
  have perm := (h.same.filter (atSite x)).map Front.σ
  rw [filt_rep,filt_rep,List.map_map,List.map_map] at perm
  exact Multiset.coe_eq_coe.mpr perm

theorem Cyclic.off (h : Cyclic l r) (x : ℝ) : Cyclic (away x l) (away x r) := by
  let p := fun f => !(atSite x f)
  have eq (z : List Front) : (away x z).map Front.rep = (z.map Front.rep).filter p := by
    simp only [p,away,List.filter_map,Function.comp_def,atSite,Front.rep,Int.fract_fract]
  obtain ⟨a,b,u,v⟩ := PeriodicEuler.Cycle.split_rotation h
  unfold Cyclic
  rw [eq,eq,u,v,List.filter_append,List.filter_append]
  exact ⟨_,List.rotate_append_length_eq _ _⟩

end PrefixLink.CrossingGeometry

namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry

variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {x : Memory} {F : Scene ℕ} {n i j : ℕ} {t : ℝ} {s : Pending}

/-- Retain the actual cut of every physical edit of an arbitrary prefix. -/
structure Reel (A : Clock m) (x : Memory) where
  tape : Tape A x
  cut : ∀ i, ∀ hi : i < x.size, Ticket.Cut A (x.atStep i hi)

def Clock.reel (p : A.tracker.Prefix 1 n t x F s) : Reel A x where
  tape := tape p
  cut i hi := (cuts p _ (List.mem_filter.mp (List.get_mem (Ticket.steps x) ⟨i,hi⟩)).1).some

namespace Reel
variable (r : Reel A x) (init : Family → List Crossings.Front)
    (tr : ℕ → Family → List Crossings.Track)

/-- The scene at stage zero is the sample. Each following scene is read
from the actual splice preceding that stage. -/
def stages : ℕ → Family → List Crossings.Front
  | 0 => init
  | i+1 => if hi : i < x.size then (r.cut i hi).outputs else fun _ => []

def d := r.tape.diagram (r.stages init) tr

theorem post (hi : i < x.size) : (r.d init tr).stage (i+1) = (r.cut i hi).outputs := by
  change r.stages init (i+1) = _
  rw [stages,dite_eq_left hi]

structure Fits : Prop where
  launch : ∀ i < x.size, ∀ p, PrefixLink.CrossingGeometry.Cyclic
    ((r.d init tr).stage i p) ((r.d init tr).start i p)
  arrive : ∀ i, ∀ hi : i < x.size, ∀ p, PrefixLink.CrossingGeometry.Cyclic
    ((r.d init tr).finish i p) ((r.cut i hi).inputs p)

variable {r init tr}
namespace Fits
variable (f : r.Fits init tr)
include f

theorem layout : (r.d init tr).Layout x.size := by
  apply r.tape.layout f.launch
  intro i hi p
  have other := (f.arrive i hi p).off ((r.d init tr).site i)
  have site : (r.d init tr).site i = _ := r.tape.site hi
  rw [site,(r.cut i hi).unchanged (r.tape.valid_at hi).1] at other
  change PrefixLink.CrossingGeometry.Cyclic (away
    ((r.d init tr).site i) ((r.d init tr).finish i p))
    (away ((r.d init tr).site i)
      ((r.d init tr).stage (i+1) p))
  rwa [site,r.post init tr hi]

theorem before (hi : i < x.size) (p : Family) :
    (r.d init tr).input i p = MeetingRule.input (r.tape.meeting i hi).first
      (r.tape.meeting i hi).next p := by
  have site : (r.d init tr).site i = _ := r.tape.site hi
  unfold Diagram.input Diagram.change
  dsimp only
  rw [(f.arrive i hi p).local_eq,site]
  exact ((r.cut i hi).packets (r.tape.valid_at hi).1 (r.tape.pair hi) p).1

omit f in
theorem after (hi : i < x.size) (p : Family) :
    (r.d init tr).output i p = ↑(Physical.family (x.atStep i hi).packet
      (x.atStep i hi).names p) := by
  have site : (r.d init tr).site i = _ := r.tape.site hi
  unfold Diagram.output Diagram.change
  dsimp only
  rw [r.post init tr hi,site]
  exact ((r.cut i hi).packets (r.tape.valid_at hi).1 (r.tape.pair hi) p).2

def log (f : r.Fits init tr) : BinaryChoice.Log A.D.p (r.d init tr) x.size :=
  r.tape.log (fun _ hi => f.before hi) (fun _ hi => after hi)

end Fits
end Reel
end Cycle

end PeriodicEuler
end
end
