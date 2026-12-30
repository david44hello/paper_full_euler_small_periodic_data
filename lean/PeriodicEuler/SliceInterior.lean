-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SliceFactor
public import PeriodicEuler.SlicePairing
public import PeriodicEuler.SliceBox
public import PeriodicEuler.SliceAverage
public import PeriodicEuler.SliceCutoff
public import PeriodicEuler.SliceLift
public import PeriodicEuler.SliceRestrict
public import PeriodicEuler.SliceNoAtoms

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory
open scoped Topology
namespace EntropySlice
set_option autoImplicit false

variable {U : Flow} {V : Set State} {H K s t : ℝ}
    {C : Curves} {speed : ScalarField} {D : StateDiffuse}

def StateDiffuse.part (D : StateDiffuse) (f g : State → ℝ) (z : Site) :=
  fderiv ℝ f (D.value z) (D.dt z) + fderiv ℝ g (D.value z) (D.dx z)

def CompactTime (φ : ScalarField) (H : ℝ) :=
  ∃ A : Set ℝ, IsCompact A ∧ A ⊆ Ioo 0 H ∧ ∀ r ∉ A, ∀ x, φ r x = 0

/-- Distributional form on the interior only. The state, its precise
values and its two diffuse derivatives are independent of the observables.
No time boundary terms or Euler laws are part of this statement. -/
structure Interior (U : Flow) (V : Set State) (H : ℝ)
    (C : Curves) (speed : ScalarField) (D : StateDiffuse) : Prop where
  singular : D.μ ⟂ₘ C.measure 0 H
  inside : ∀ᵐ z ∂D.μ, D.value z ∈ V
  formula : ∀ f g : State → ℝ,
    (∀ y ∈ V, ContDiffAt ℝ 1 f y) → (∀ y ∈ V, ContDiffAt ℝ 1 g y) →
    let u := field U f
    let v := field U g
    Integrable (D.part f g) D.μ ∧ Integrable (normal speed u v) (C.measure 0 H) ∧
      ∀ φ, Test φ → CompactTime φ H → -weakIntegral u v φ H =
        (∫ z, φ z.1 z.2 * D.part f g z ∂D.μ) +
        (∫ z, φ z.1 z.2 * normal speed u v z ∂C.measure 0 H)

def inTime (s t : ℝ) := {z : Site | z.1 ∈ Ioo s t}

theorem Curves.restrict_open (C : Curves) (hs : 0 ≤ s) (ht : t ≤ H) :
    C.measure s t = (C.measure 0 H).restrict (inTime s t) := by
  rw [C.restrict_time hs ht]
  apply Measure.restrict_congr_set
  have away (r : ℝ) : ∀ᵐ z ∂C.measure 0 H, z.1 ≠ r := by
    rw [ae_iff]
    simpa only [not_not] using C.null_time 0 H r
  filter_upwards [away s,away t] with z h₁ h₂
  exact (show z.1 ∈ Icc s t ↔ z.1 ∈ Ioo s t from
    ⟨fun h => ⟨h.1.lt_of_ne h₁.symm,h.2.lt_of_ne h₂⟩,fun h => Ioo_subset_Icc_self h⟩)

variable (src : Interior U V H C speed D) (pos : 0 < H) (sl : Slab U H K)
    (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t)) (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V)
    (compact : IsCompact V) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H)

include src pos sl bv inside compact hs hst ht in
theorem Interior.cut {f g : State → ℝ}
    (hf : ∀ y ∈ V, ContDiffAt ℝ 1 f y) (hg : ∀ y ∈ V, ContDiffAt ℝ 1 g y)
    (φ : ScalarField) (test : Test φ) :
    action (field U f) (field U g) φ t - action (field U f) (field U g) φ s =
      (∫ z in inTime s t, φ z.1 z.2 * D.part f g z ∂D.μ) +
      (∫ z, φ z.1 z.2 * normal speed (field U f) (field U g) z ∂C.measure s t) := by
  obtain ⟨di,ji,eq⟩ := src.formula f g hf hg
  obtain ⟨c⟩ := TimeCut.exists_cut hs hst ht
  have meas := sl.measurable bv
  obtain ⟨bu,slices⟩ := Slab.field_box inside compact hf meas
  have bg := (Slab.field_box inside compact hg meas).1
  have ac := sl.pairing_ac pos bv inside compact hf test
  rw [action_eq pos bu bg test ac hs hst ht,C.restrict_open hs ht]
  have left := c.time_limit hs hst ht (actionRate_integrable pos bu bg test ac)
  have right := (c.site_limit hs hst ht di test).add (c.site_limit hs hst ht ji test)
  refine tendsto_nhds_unique left (right.congr' (Eventually.of_forall fun n => ?_))
  obtain ⟨A,hA,sub,away⟩ := c.support n
  have zero := away 0 (fun bad => (lt_irrefl _) (sub bad).1)
  have last := away H (fun bad => (lt_irrefl _) (sub bad).2)
  have support : CompactTime (fun r x => c.η n r * φ r x) H :=
    ⟨A,hA,sub,fun r hr x => by simp only [away r hr,zero_mul]⟩
  exact (eq _ (factor_test test (c.smooth n)) support).symm.trans
    (factor_eq pos bu bg slices test ac (c.smooth n) zero last)

def StateDiffuse.window (D : StateDiffuse) (s t : ℝ) : StateDiffuse :=
  { D with μ := D.μ.restrict (inTime s t) }

include src pos sl bv inside compact hs hst ht in
theorem Interior.chain {F : State → Variables} (hf : ∀ y ∈ V, ContDiffAt ℝ 1 F y) :
    BVChain (fun r x => F (U r x)) C speed ((D.window s t).lift V F) s t := by
  have belongs : ∀ᵐ z ∂D.μ.restrict (inTime s t), D.value z ∈ V := ae_restrict_of_ae src.inside
  constructor
  · rw [C.restrict_open hs ht]
    exact src.singular.mono Measure.restrict_le_self Measure.restrict_le_self
  · exact belongs.mono fun z hz => mem_image_of_mem F hz
  intro f g sf sg
  have c₁ := compose_smooth hf sf
  have c₂ := compose_smooth hf sg
  obtain ⟨di,ji,_⟩ := src.formula _ _ c₁ c₂
  have same : ((D.window s t).lift V F).part f g =ᵐ[D.μ.restrict (inTime s t)]
      D.part (f ∘ F) (g ∘ F) :=
    belongs.mono fun _ hz => (D.window s t).lift_part hz hf sf sg
  refine ⟨(di.mono_measure Measure.restrict_le_self).congr same.symm,?_,?_⟩
  · rw [C.restrict_open hs ht]
    exact ji.mono_measure Measure.restrict_le_self
  intro φ test
  refine (src.cut pos sl bv inside compact hs hst ht c₁ c₂ φ test).trans ?_
  exact congrArg (· + _) (integral_congr_ae (same.symm.mono fun z hz => congrArg (_ * ·) hz))

end EntropySlice

end PeriodicEuler
end
end
