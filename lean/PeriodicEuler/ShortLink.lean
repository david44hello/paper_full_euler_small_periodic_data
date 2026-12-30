-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Accounting
public import PeriodicEuler.SourceSplit
public import PeriodicEuler.Sampling

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace ShortLink

set_option autoImplicit false

/-! Lemmas 4.4 and 4.8. The dense strips and the initial shocks use the
same two sampled measures, at twice the threshold of the exact slice. -/

theorem sum_amount (X : WaveMass) (J : Finset Arc)
    (hj : (J : Set Arc).PairwiseDisjoint Arc.carrier) :
    ∑ j ∈ J, X.amount j ≤ X.size :=
  sum_measureReal_le_measureReal_univ (fun j _ => j.measurable) hj

/-- Use the full circle arcs, including singletons for the ends of fans.
The two values true and false correspond to w and z respectively. -/
def arcSample (Y : Waves) : Dense.Sample Arc Circle where
  I := Arc.carrier
  len := Arc.length
  x f := WaveMass.amount (if f then Y.w else Y.z)
  nonneg _ _ := measureReal_nonneg
  support := by
    intro f j hj
    by_contra h
    simp [WaveMass.amount, Set.not_nonempty_iff_eq_empty.mp h] at hj
  mass f := ⟨_, sum_amount (if f then Y.w else Y.z)⟩

theorem arcSample_CC (Y : Waves) (B : ℝ) : (arcSample Y).CC B = Y.clusters B := rfl

/-- Physical source windows and the initial cross-sections of one
approximation. Both need only be supplied on eligible families. -/
structure Strips {ι : Type*} (ℓ : Type*) (u : Dense.Run ι) (Y : Waves) where
  window : Finset ι → SourceSplit.Window ι ℓ
  account : ∀ J, u.Eligible J → (window J).Accounting u J
  place : ∀ J, u.Eligible J → (window J).Placement u J
  constants : ∀ J, u.Eligible J → (window J).Constants u
  compete : ∀ J, u.Eligible J → (window J).Competitors u J
  sections : ∀ J, u.Eligible J → Nonempty (Dense.Sections u (arcSample Y) (u.initial J))

theorem Strips.dense {ι ℓ : Type*} {u : Dense.Run ι} {Y : Waves} (d : Strips ℓ u Y) :
    u.W ≤ 864 * Y.clusters (2 * u.B) := by
  rw [← arcSample_CC]
  exact Dense.Run.dense_strips
    (SourceSplit.sourceData d.window d.account d.place d.constants d.compete) d.sections

/-- Signed acoustic measures of a profile, before taking variation. -/
structure Sounds where
  w : SignedMeasure Circle
  z : SignedMeasure Circle

def Sounds.waves (μ : Sounds) : Waves :=
  ⟨Sampling.Part.variation.mass μ.w, Sampling.Part.variation.mass μ.z⟩

def Sampled (μ ν : Sounds) (D : WaveMass) (C ε : ℝ) : Prop :=
  ∃ p : Sampling.Mesh Circle, p.Sample μ.w ν.w D C ε ∧ p.Sample μ.z ν.z D C ε

variable {D : WaveMass} {C ε : ℝ}

/-- The period estimate gives a uniform mass cap for mesh sizes at
most one. Each of the two ends of an arc can cut two sides of a cell. -/
def restartCoeff (D : WaveMass) (C : ℝ) (X : WaveMass) :=
  3 * (C * D.size + 4) * (X.size + C * D.size) ^ 2

theorem restart_family {p : Sampling.Mesh Circle} {μ ν : SignedMeasure Circle}
    (h : p.Sample μ ν D C ε) (hC : 0 ≤ C) (he : 0 ≤ ε) (hs : ε ≤ 1) (B : ℝ) :
    concentration (Sampling.Part.variation.mass μ) (2 * B) ≤
      concentration (Sampling.Part.variation.mass ν) B +
        restartCoeff D C (Sampling.Part.variation.mass ν) * ε := by
  let X := Sampling.Part.variation.mass μ
  let Y := Sampling.Part.variation.mass ν
  have cap : X.size ≤ Y.size + C * D.size :=
    (h.restart_bounds hC he hs .variation).1
  have arcs (j : Arc) : X.amount j ≤ Y.amount j + (C * D.size + 4) * ε :=
    (h.arc hC he j).variation
  have hd : 0 ≤ D.size := measureReal_nonneg
  have bound := restart_cubeConcentration_le (I := Arc.carrier) (d := Arc.length)
    (B := 2 * B) (x := X.amount) (y := Y.amount)
    (show 0 ≤ (C * D.size + 4) * ε by positivity)
    (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    (fun J hj => (sum_amount X J hj).trans cap) (sum_amount Y) arcs
  rw [show 2 * B / 2 = B by ring] at bound
  exact bound.trans (add_le_add le_rfl (le_of_eq (by unfold restartCoeff; ring)))

def Sounds.restartCoeff (ν : Sounds) (D : WaveMass) (C : ℝ) :=
  ShortLink.restartCoeff D C ν.waves.w + ShortLink.restartCoeff D C ν.waves.z

theorem Sampled.clusters {μ ν : Sounds} (h : Sampled μ ν D C ε)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hs : ε ≤ 1) (B : ℝ) :
    μ.waves.clusters (2 * B) ≤ ν.waves.clusters B + ν.restartCoeff D C * ε := by
  obtain ⟨_, hw, hz⟩ := h
  rw [Sounds.restartCoeff, add_mul, Waves.clusters, Waves.clusters, add_add_add_comm]
  exact add_le_add (restart_family hw hC he hs B) (restart_family hz hC he hs B)

end ShortLink

open ShortLink

/-- Construct the short history of Accounting from the approximating
flows and their dense runs. The local entropy histories remain explicit.
The mesh, strip supremum and sampled concentration in those histories
are also the ones used in the two finite estimates. -/
def ShortRuns.ofStrips {U : Flow} {W : ℝ → Waves} {s θ B H C : ℝ}
    {k : EntropyStep.Factors} {D : WaveMass} {μ : Profile → Sounds}
    {V : ℕ → Flow} {ι ℓ : ℕ → Type*} {u : ∀ n, Dense.Run (ι n)}
    (hd : 864 ≤ k.dense) (hH : k.coeff ≤ H)
    (bv : ∀ t ∈ Icc s (s + θ), PeriodBV (U t))
    (continuous : ∀ t ∈ Ioc s (s + θ), Tendsto (fun a =>
      eLpNorm (field U entropy a - field U entropy t) 1 (volume.restrict (Icc (0 : ℝ) 1)))
        (𝓝[<] t) (𝓝 0))
    (periodic : ∀ t ∈ Icc s (s + θ), ∀ n, Function.Periodic (V n t) 1)
    (convergence : ∀ t ∈ Icc s (s + θ), TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
      (fun n => V n t) atTop (U t))
    (fine : Tendsto (fun n => (u n).ε) atTop (𝓝 0))
    (strips : ∀ᶠ n in atTop, (u n).B = B ∧ Nonempty (Strips (ℓ n) (u n) (μ (V n s)).waves))
    (exactW : W s = (μ (U s)).waves) (hC : 0 ≤ C)
    (sampling : ∀ᶠ n in atTop, Sampled (μ (V n s)) (μ (U s)) D C (u n).ε)
    (runs : ∀ᵐ t : ℝ, t ∈ Ioo s (s + θ) → ∀ᶠ n in atTop,
      Nonempty (EntropyStep.Run k (u n).ε (u n).W ((μ (V n s)).waves.clusters (2 * B))
        (field (V n) entropy t - field (V n) entropy s))) :
    ShortRuns U W s θ B H where
  k := k
  V := V
  mesh n := (u n).ε
  budget n := (u n).W
  sample n := (μ (V n s)).waves.clusters (2 * B)
  err n := (μ (U s)).restartCoeff D C * (u n).ε
  coeff := hH
  bv := bv
  continuous := continuous
  periodic := periodic
  convergence := convergence
  fine := fine
  positive := Eventually.of_forall fun n => (u n).he.le
  dense := by
    filter_upwards [strips] with n hn
    obtain ⟨hb, ⟨d⟩⟩ := hn
    have h := d.dense
    rw [hb] at h
    exact h.trans (mul_le_mul_of_nonneg_right hd ((μ (V n s)).waves.bound _).1)
  small := by simpa using fine.const_mul ((μ (U s)).restartCoeff D C)
  sampled := by
    filter_upwards [sampling] with n hn
    rw [clusterSize, exactW]
    exact hn.clusters hC (u n).he.le (u n).he' B
  runs := runs

end PeriodicEuler
end
end
