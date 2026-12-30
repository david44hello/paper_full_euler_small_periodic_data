-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RectangleSite
public import PeriodicEuler.SliceProjection
public import PeriodicEuler.Background

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory EntropySlice
open scoped Topology ENNReal
namespace RectBV
set_option autoImplicit false

variable {D : Data} {U : Flow} {V : Set State} {H K : ℝ}

/-- Uniform bounds on spatial sections and the distributional time
derivative suffice for all subsequent uses of BV. -/
def TimeBound (U : Flow) (H M : ℝ) :=
  ∀ i a b, 0 ≤ a → a ≤ b → b ≤ H → timeTest (field U (coord i)) a b (M * (b-a))

theorem Domain.of_slab (pos : 0 < H) (compact : IsCompact V)
    (sl : Slab U H K) (bv : ∀ t ∈ Icc 0 H, PeriodBV (U t))
    (inside : ∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) (time : TimeBound U H (2*K)) :
    Domain U V H := by
  refine ⟨pos,compact,fun t ht x _ => inside t ht x,sl.measurable bv,⟨2*K,?_⟩,
    ⟨_,fun i => time i 0 H le_rfl pos.le le_rfl⟩⟩
  intro t ht
  simpa only [Nat.cast_ofNat] using Localize.variation_Icc (bv t ht).1 (sl.tv t ht)
    (a := 0) (b := 2) (n := 2) (by norm_num)

theorem Data.Split.jump_projection (s : D.Split U V H) (pos : 0 < H)
    (nn : 0 ≤ K) (time : TimeBound U H K) (i : Fin 3) :
    (D.length.withDensity (D.weight i)).map Prod.fst ≪ volume := by
  apply null_time_projection pos nn
  · apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mpr
    exact (withDensity_absolutelyContinuous _ _).ae_le (s.jumps.mono fun _ hz => hz.1.1)
  intro a b ha hab hb
  rw [Measure.map_apply measurable_fst measurableSet_Ioo]
  exact s.time i a b _ ha hab hb (time i a b ha hab hb)

/-- For each slab the derivative data are chosen on the cover before
any test, lift, observation time or interval is specified. -/
theorem Theory.cylinder_of_bounds (theory : Theory)
    (bound : ∀ (U : Flow) (V : Set State) (H K : ℝ), IsCompact V → 0 < H →
      Slab U H K → (∀ t ∈ Icc 0 H, PeriodBV (U t)) →
      (∀ t ∈ Icc 0 H, ∀ x, U t x ∈ V) → TimeBound U H (2*K)) :
    InteriorBV := by
  intro U V H K compact pos sl bv inside _ _ C cover _ _ _
  have test := bound U V H K compact pos sl bv inside
  have dom := Domain.of_slab pos compact sl bv inside test
  obtain ⟨D,s⟩ := theory _ _ _ dom
  have ac := s.jump_projection pos (mul_nonneg (by norm_num) sl.nonneg) test
  exact ⟨D.speed,D.periodicPart,s.interior dom inside bv cover (s.transverse ac)⟩

end RectBV

end PeriodicEuler
end
end
