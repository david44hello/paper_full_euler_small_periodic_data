-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageTests

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace SelectedFrames
open Localize JointChoice UnitRuns
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}
    {L : LineInput G base} {fans : LineModels L.toLineSolver}


/-- A short dense family containing all interval targets of this
orientation, and a family containing all terminal targets on the
observation interval. Each disjoint collection has its own finite
comparison diagram on the original driver. -/
structure Families (s : SoundChoice m fans) : Prop where
  intervals : ∀ {U : Flow} {t e b k B : ℝ} (h : Full s U t b k) (n : ℕ)
    (p : h.EndPoint n e) (ready : (plan s).Ready B b k), e ∈ Ioo t (t+(plan s).θ B) →
    ∀ z, ∃ a : h.FamilyData ready.basic n, Nonempty (p.IntervalTags a.run) ∧
      h.Allocated n a.run (congrArg Dense.Scale.ε a.same) z
  terminals : ∀ {U : Flow} {t b k B : ℝ} (h : Full s U t b k)
    (ready : (plan s).Ready B b k) (n : ℕ), ∃ a : h.FamilyData ready.basic n,
    ∀ v ∈ Ioo t (t + (plan s).θ B), ∀ f : (h.driver n).endState.FlightAt (v-t),
      let q := h.division n (Ioo_subset_Ioc_self f.ordinary.1)
      ∀ w, Nonempty (q.Assigned t f.ordinary w a.run)

theorem Families.sources {s : SoundChoice m fans} (g : Families s) : SourceTests s := by
  constructor
  · intro U t e b k B h n p ready near z good clear
    obtain ⟨a,⟨tags⟩,rows⟩ := g.intervals h n p ready near z
    exact ⟨tags.build clear ready a.same a.tests rows⟩
  intro U t b k B h ready n
  obtain ⟨a,labels⟩ := g.terminals h ready n
  exact ⟨a.ι,ℝ,a.run,a.same,a.tests,labels⟩

def ShortFamilies (gas : G.Regular base) (line : LineTheory G base) : Prop :=
  ∃ r₁ > (0:ℝ), ∀ r (hr : 0 < r), r ≤ r₁ → r ≤ gas.solver.frozenBox.radius →
    Families (SoundChoice.choose gas.solver (line.fans r hr)).boost

theorem ShortFamilies.sources {gas : G.Regular base} {line : LineTheory G base}
    (g : ShortFamilies gas line) : SourceConstruction gas line := by
  obtain ⟨r,pos,test⟩ := g
  exact ⟨r,pos,fun u hu small box => (test u hu small box).sources⟩

end SelectedFrames

variable {G : Gas} {base : State}

/-- Joint conclusion from the two disjoint short families.
The acoustic frame, marked terminal histories, contact lists and
the two endpoint readings are proved for the actual mesh. -/
theorem periodic_from_short_families (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (families : SelectedFrames.ShortFamilies gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ :=
  periodic_from_sources gas line slice families.sources

end PeriodicEuler
end
end
