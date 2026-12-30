-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LocalTheory
public import PeriodicEuler.SliceListing

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize FrontConvergence Budget MeasureTheory
open scoped Topology
set_option autoImplicit false

variable {G : Gas} {base : State} {R C : ℝ}

open EntropySlice

/-- Interior form of the BV input. The graph enumeration, both
measurability properties and absolute summability in space-time are
supplied to this implication. Only the state chart itself is used.
Observables have compactly supported tests in the time variable. -/
def InteriorBV : Prop :=
  ∀ (U : Flow) (V : Set State) (H K : ℝ), IsCompact V → 0 < H →
    Slab U H K → (∀ t ∈ Icc 0 H, PeriodBV (U t)) → (∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) →
    Measurable (fun p : ↥(Icc (0:ℝ) H) × ℝ => U p.1 p.2) →
    Measurable (fun p : ↥(Icc (0:ℝ) H) × ℝ => Function.leftLim (U p.1) p.2) →
    ∀ C : Curves, (∀ t ∈ Icc 0 H, C.Covers U t) →
      (∀ t n, (t,n) ∈ C.active → t ∈ Icc 0 H) →
      (∀ᵐ z ∂C.measure 0 H, U z.1 z.2 ≠ Function.leftLim (U z.1) z.2) →
      Integrable (fun z => dist (U z.1 z.2) (Function.leftLim (U z.1) z.2)) (C.measure 0 H) →
        ∃ speed D, Interior U V H C speed D

theorem InteriorBV.cylinder (src : InteriorBV) : CylinderSlicing := by
  intro U V H K compact pos sl bv inside F smooth
  obtain ⟨C,cover,domain,jump,total⟩ := graphs_of_slab pos sl bv
  obtain ⟨speed,D,h⟩ := src U V H K compact pos sl bv inside (sl.measurable bv)
    (sl.measurable_leftLim bv) C cover domain jump total
  refine ⟨C,speed,(ae_restrict_mem measurableSet_Icc).mono cover,?_⟩
  intro s t hs hst ht
  exact ⟨_,Subset.rfl,h.chain pos sl bv inside compact hs hst ht smooth⟩

/-- All the estimates on one periodic solution. The line error formula,
finite algorithm, jump enumeration, traces at each time cut and the
smooth change of state are deductions from the stated hypotheses. -/
theorem periodic_from_background (gas : G.Regular base) (semigroup : StandardLine G base)
    (bv : InteriorBV) :
    let line := StandardLine.theory gas semigroup
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ :=
  periodic_data gas (StandardLine.theory gas semigroup) bv.cylinder

theorem existence_from_background (gas : G.Regular base) (semigroup : StandardLine G base)
    (bv : InteriorBV) : CombinedClaim G base :=
  periodic_existence gas (StandardLine.theory gas semigroup) bv.cylinder

end PeriodicEuler
end
end
