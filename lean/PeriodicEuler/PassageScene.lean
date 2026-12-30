-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageRows
public import PeriodicEuler.PoolRecord
public import PeriodicEuler.PoolOccurrence

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize PrefixLink.CrossingGeometry
open SourceSplit (Survey)
set_option autoImplicit false

namespace Cycle.Driver.End
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} {ι : Type} {v : Dense.Run ι} {J : Finset ι} {c : ℝ}

theorem prefix_layout (z : d.End) (s b : ℝ) :
    z.drawing.Layout ((z.physicalRun s).stage (s+b)).val := by
  have full : z.drawing.Layout z.data.size := z.tracks.layout
  have n := z.stage_le_encounters s (s+b)
  exact ⟨full.zero,fun i hi => full.forward i (hi.trans_le n),
    fun pos => full.later (pos.trans_le n),(full.time_le n le_rfl).trans full.horizon,
    fun i hi l hl => full.distinct i (hi.trans_le n) l (hl.trans_le n),
    fun i hi => full.launch i (hi.trans_le n),
    fun i hi => full.unchanged i (hi.trans_le n)⟩

namespace Division
variable (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b)

def packetBook (w : Bool) := (q.pool_record s w hb).choose

theorem packet_live (w : Bool) :
    (q.packetBook s hb w).live = (q.strandBook s w hb).live :=
  (q.pool_record s w hb).choose_spec.2.1

theorem packet_strength (w : Bool) :
    (q.packetBook s hb w).σ = (q.strandBook s w hb).strength :=
  (q.pool_record s w hb).choose_spec.2.2.1

theorem packet_dir (w : Bool) : (q.packetBook s hb w).family = StripSampling.family w :=
  (q.pool_record s w hb).choose_spec.1

variable (mesh : Bool → Compete.Mesh) (speed : ∀ w, (mesh w).M = m.J)
    (family : ι → Bool) (shape : ι → Compete.End)
    (a : Survey z.drawing ((z.physicalRun s).stage (s+b)).val c v J)
    (tag : ι) (A K C H : ℝ)

abbrev surveyWindow := a.window (z.prefix_layout s b) tag A K C H

theorem edit_stamp (i : z.PrefixIndex s b) :
    a.r.time i = (z.edit i).time ∧ Int.fract (z.drawing.site i) = (z.edit i).site := by
  have hit : z.drawing.point i = (z.edit i).point := (z.tracks.clock (z.toIndex i).isLt).1
  exact ⟨(a.time i i.isLt).trans (congrArg Prod.fst hit),congrArg Prod.snd hit⟩

/-- The physical diagram and both oriented books share a single
clock. Contact creation is excluded from the list of contact hits. -/
def surveyScene (speed : ∀ w, (mesh w).M = m.J) :
    Compete.Scene (surveyWindow s a tag A K C H) where
  s := 0
  D := z.drawing
  layout := z.prefix_layout s b
  time i hi := by rw [zero_add]; exact a.time i hi
  event _ _ := rfl
  primary _ _ := rfl
  book := q.packetBook s hb
  direction := q.packet_dir s hb
  mesh := mesh
  tag := family
  shape := shape
  top w := q.occTop s w hb
  position w := q.occPosition s w hb
  arrives w i hi g hg := by
    change g ∈ (q.packetBook s hb w).live i \ (q.packetBook s hb w).live (i+1) at hg
    rw [q.packet_live] at hg
    let u : z.PrefixIndex s b := ⟨i,hi⟩
    obtain ⟨clock,site⟩ := edit_stamp s a u
    change _ = a.r.time u ∧ _ = Int.fract (z.drawing.site u)
    change q.occTop s w hb g = a.r.time u ∧
      q.occPosition s w hb g (a.r.time u) = Int.fract (z.drawing.site u)
    rw [clock,site]
    exact q.occ_arrives s w hb u g hg
  departs w i hi g hg := by
    change g ∈ (q.packetBook s hb w).live (i+1) \ (q.packetBook s hb w).live i at hg
    rw [q.packet_live] at hg
    let u : z.PrefixIndex s b := ⟨i,hi⟩
    obtain ⟨clock,site⟩ := edit_stamp s a u
    have h := q.occ_departs s w hb u g hg
    rw [← clock,← site,← speed w] at h
    exact h
  contact := id
  hit x _ i hi := by
    have lt : i < ((z.physicalRun s).stage (s+b)).val :=
      Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    obtain ⟨loc,hk⟩ := (a.hit (z.prefix_layout s b) tag A K C H _ lt x).mp hi
    have live := z.contact_live (lt.trans_le (z.stage_le_encounters _ _)) hk
    exact ⟨loc,live.1,live.2.1⟩

end Division
end Cycle.Driver.End

end PeriodicEuler
end
end
