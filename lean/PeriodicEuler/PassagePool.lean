-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageScene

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

namespace Division
open Compete (Scene End)
variable (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b)
    (mesh : Bool → Compete.Mesh) (family : ι → Bool) (shape : ι → Compete.End)
    (a : Survey z.drawing ((z.physicalRun s).stage (s+b)).val c v J)
    (tag : ι) (A K C H : ℝ) (speed : ∀ w, (mesh w).M = m.J)

local notation "W" => surveyWindow s a tag A K C H
local notation "S" => q.surveyScene s hb mesh family shape a tag A K C H speed

/-- A finite set of dates suffices for all point and contact comparisons.
The incoming section is shared by every edit made at that date. -/
structure Provides {w : SourceSplit.Window ι ℝ} (d : Scene w) (v : Dense.Run ι) : Prop where
  accepts : d.Accepts v
  point : ∀ i < w.n, ∀ f,
    ∃ j, d.shape j = End.point (d.site i) (w.r.time i) ∧ d.Reads v j f
  segment : ∀ l ∈ w.contacts, ∀ i ∈ w.hits l, ∀ k ∈ w.hits l, w.r.time i < w.r.time k →
    ∀ f, ∃ j, d.shape j = ⟨l,w.r.time i,w.r.time k⟩ ∧ d.Reads v j f

theorem listed (p : ℝ × ℕ) (j : ι) (pos : 0 < (W).length p j) : (S).Listed p j := by
  refine z.contact_listed S (z.stage_le_encounters _ _) (fun _ _ => rfl)
    (fun i hi => a.hit (z.prefix_layout s b) tag A K C H i hi p.1) ?_
  obtain ⟨i,hit,_,_,lo,_⟩ := a.tips (z.prefix_layout s b) tag A K C H p j pos
  exact ⟨i,hit,lo.le⟩

theorem competition (hc : 0 < c) (supply : Provides S v) : (S).Pool v J := by
  refine ⟨supply.accepts,a.sections (z.prefix_layout s b) tag A K C H hc S rfl,
    fun p _ j _ => q.listed s hb mesh family shape a tag A K C H speed p j,?_,?_,?_⟩
  · intro p hp j _ pos f
    obtain ⟨i,hit,k,hit',lo,hi⟩ := a.tips (z.prefix_layout s b) tag A K C H p j pos
    have lt : (W).r.time i < (W).r.time k :=
      lo.trans_lt ((sub_pos.mp ((lt_max_iff.mp pos).resolve_right (lt_irrefl _))).trans_eq hi.symm)
    obtain ⟨u,eq,read⟩ := supply.segment p.1 (Finset.mem_product.mp hp).1 i hit k hit' lt f
    refine ⟨u,eq.trans ?_,read⟩
    rw [lo,hi]
    rfl
  · exact fun i hi f _ _ => supply.point i hi f
  intro i hi _ f g hg
  obtain ⟨u,eq,read⟩ := supply.point i hi f
  refine ⟨u,read,?_,?_,?_⟩
  · rw [eq]
    exact ⟨le_rfl,fun _ _ lt => lt⟩
  · rw [eq]; rfl
  rw [eq]
  exact ((S).arrives f i hi g hg).2

end Division
end Cycle.Driver.End

end PeriodicEuler
end
end
