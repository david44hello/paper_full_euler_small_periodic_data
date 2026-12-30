-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasSolver
public import PeriodicEuler.Example

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PeriodicEuler

def PureContact (u : Profile) : Prop :=
  (∀ x, velocity (u x) = velocity (u 0)) ∧ (∀ x, pressure (u x) = pressure (u 0))

variable {G : Gas} {base : State} {u : Profile} {m : GasSolver G base}

theorem GasSolver.zero_sound (m : GasSolver G base)
    (hu : PeriodBV u) (inside : ∀ x, u x ∈ closedBall base m.radius) :
    (m.F.measurements u).1.total = 0 ↔ PureContact u := by
  have h := m.estimates.solver.onProfile m.estimates.nonneg hu inside
  have lower (x) := m.estimates.solver.lower _ (inside x)
  have jumps : m.F.PressureJumps u m.J :=
    fun x _ => m.estimates.solver.pressure _
      (SolverEstimates.traces isClosed_closedBall hu inside x) _ (inside x)
  constructor
  · rw [h.measurements_eq]
    intro eq
    change h.waves.total = 0 at eq
    obtain ⟨hv,hp⟩ := h.acoustic_varLe m.one lower jumps
    rw [eq,mul_zero] at hv hp
    exact ⟨fun x => dist_le_zero.mp (hv.osc (hu.1.comp velocity) x 0),
      fun x => dist_le_zero.mp (hp.osc (hu.1.comp pressure) x 0)⟩
  rintro ⟨hv,hp⟩
  let C := max 1 (max m.box.D (max m.box.M m.box.slope))
  have hc : 1 ≤ C := le_max_left _ _
  have fits : m.box.fits C := by unfold MeasuredBox.fits C; grind
  have e := m.box.exact (U := fun _ => u) (t := 0) fits hu
    (fun x => closedBall_subset_closedBall m.inside (inside x))
  have cap : (m.F.measurements u).1.total ≤ 2*C*0 := e.exactSound hc le_rfl 0
    (by simp [Function.comp_def,hv,VarLe,variation_const])
    (by simp [Function.comp_def,hp,VarLe,variation_const])
  rw [mul_zero] at cap
  exact le_antisymm cap (add_nonneg measureReal_nonneg measureReal_nonneg)

theorem PureContact.solution {V : Set State} {L : ℝ} (contact : PureContact u)
    (chart : ChartBounds G V L) (valid : ∀ x, InChart G (u x))
    (hu : PeriodBV u) (inside : ∀ x, u x ∈ V) : EntropySolution G u (fun _ => u) := by
  have lip : LipschitzOnWith ⟨L,chart.positive.le⟩ (Budget.conserved G) V :=
    LipschitzOnWith.of_dist_le_mul chart.forward
  have bv : BoundedVariationOn (Budget.conserved G ∘ u) (Icc 0 1) :=
    lip.comp_boundedVariationOn (fun x _ => inside x) hu.2.2
  have vol := LipschitzWith.prod_fst.comp_boundedVariationOn bv
  have en := LipschitzWith.prod_snd.comp_boundedVariationOn
    (LipschitzWith.prod_snd.comp_boundedVariationOn bv)
  exact contact_solution hu contact.1 contact.2 valid
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (vol.intervalIntegrable (by rw [uIcc_of_le zero_le_one])))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (en.intervalIntegrable (by rw [uIcc_of_le zero_le_one])))

/-- The full conclusions on the entire zero-sound class, including
discontinuous and nonconstant entropies. No line or strip input occurs. -/
theorem Gas.Regular.stationary_class (gas : G.Regular base) :
    ∃ d > 0, ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
      ((gas.solver.F.measurements u).1.total = 0 ↔ PureContact u) ∧
      ((gas.solver.F.measurements u).1.total = 0 →
        GlobalBound G u (fun _ => u) δ ∧ LongTime (fun _ => u) 1) := by
  obtain ⟨V,hV,L,chart⟩ := gas.exists_chartBounds
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨min r gas.solver.radius,lt_min hr gas.solver.positive,?_⟩
  intro δ hd u hu
  have inside (x) : u x ∈ closedBall base gas.solver.radius :=
    (hu.2.1 x).trans (hd.trans (min_le_right _ _))
  have iff := gas.solver.zero_sound hu.1 inside
  refine ⟨iff,fun zero => ?_⟩
  have h := iff.mp zero
  have valid (x) := (gas.solver.estimates.regular _ (inside x)).at_base
  have actual := h.solution chart valid hu.1
    (fun x => sub (mem_closedBall.mpr ((hu.2.1 x).trans (hd.trans (min_le_left _ _)))))
  exact ⟨stationary_global actual hu.2.2,contact_long hu.1 h.1 h.2 zero_le_one⟩

/-- The nonconstant example can be taken arbitrarily small and its
acoustic mass vanishes for the solver constructed from the gas law. -/
theorem arbitrarily_small_contacts {ε : ℝ} (he : 0 < ε) :
    ∃ u : Profile, Small expGasBase u ε ∧ u (1/4) ≠ u 0 ∧
      (expGas_regular.solver.F.measurements u).1.total = 0 ∧
      EntropySolution expGas u (fun _ => u) ∧ LongTime (fun _ => u) 1 := by
  obtain ⟨d,hd,h⟩ := expGas_regular.stationary_class
  let a := min d ε / (2 * Real.pi)
  have ha : 0 < a := by unfold a; positivity
  have small := contactProfile_small ha.le
  have size : a * (2 * Real.pi) = min d ε := div_mul_cancel₀ _ (by positivity)
  rw [size] at small
  obtain ⟨eq,conclusion⟩ := h _ (min_le_left _ _) _ small
  have zero := eq.mpr ⟨fun _ => Eq.refl (0 : ℝ),fun _ => Eq.refl (Real.exp (-1))⟩
  obtain ⟨global,long⟩ := conclusion zero
  exact ⟨_,⟨small.1,fun x => (small.2.1 x).trans (min_le_right _ _),
    small.2.2.weaken (min_le_right _ _)⟩,contactProfile_nonconstant ha,zero,global.1,long⟩

end PeriodicEuler
end
end
