-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace EntropySlice

/-- Precise state values and the two diffuse derivative densities with
respect to a common control measure. -/
structure StateDiffuse where
  μ : Measure Site
  value : Site → State
  dt : Site → State
  dx : Site → State

/-- Change variables at each site while keeping the control measure. -/
def StateDiffuse.lift (D : StateDiffuse) (V : Set State) (f : State → Variables) : Diffuse where
  μ := D.μ
  value := f ∘ D.value
  dt := fun z => fderiv ℝ f (D.value z) (D.dt z)
  dx := fun z => fderiv ℝ f (D.value z) (D.dx z)
  range := f '' V

variable {V : Set State} {f : State → Variables} {g h : Observable}

theorem compose_smooth (hf : ∀ y ∈ V, ContDiffAt ℝ 1 f y) (hg : SmoothOn (f '' V) g) :
    ∀ y ∈ V, ContDiffAt ℝ 1 (g ∘ f) y := by
  intro y hy
  exact (hg (f y) (mem_image_of_mem f hy)).comp y (hf y hy)

/-- The diffuse divergence after lifting equals the state derivatives
of the two composed observables applied to the original densities. -/
theorem StateDiffuse.lift_part (D : StateDiffuse) {z : Site} (hz : D.value z ∈ V)
    (hf : ∀ y ∈ V, ContDiffAt ℝ 1 f y) (hg : SmoothOn (f '' V) g) (hh : SmoothOn (f '' V) h) :
    (D.lift V f).part g h z =
      fderiv ℝ (g ∘ f) (D.value z) (D.dt z) + fderiv ℝ (h ∘ f) (D.value z) (D.dx z) := by
  have hmem := mem_image_of_mem f hz
  have df := (hf _ hz).differentiableAt (by simp)
  rw [fderiv_comp (D.value z) ((hg _ hmem).differentiableAt (by simp)) df,
      fderiv_comp (D.value z) ((hh _ hmem).differentiableAt (by simp)) df]
  rfl

end EntropySlice
end PeriodicEuler
end
end
