-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LongWindow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace LongChoice
open CompressionLink (Constants)
open Sampling (Part)

set_option autoImplicit false

/-! Numerical choices for the proof of Theorem 4.1. The two bounds fixed
before B concern the backward rarefaction estimate and the forward
partition. The step count, short density and short estimate may all
depend on B. -/

/-- The numerical fields at one lag, with a lower bound on the common
coefficient used for the width, decay and weight in the forward runs. -/
structure Data (c : Constants) (F B τ P X Y κ a : ℝ) where
  scale : c.Small B κ
  factor : c.coeff ≤ P
  mesh : Compression.Scale
  threshold : mesh.B = B
  K : mesh.K = X
  A : mesh.A = Y
  time : mesh.τ = τ
  coefficients : MeshLink.Parameters mesh
  lag : coefficients.a = a
  width : c.threshold * κ ≤ mesh.ρ
  cell : 8 * c.H ≤ mesh.density / 2
  large : F ≤ coefficients.H

section
variable {c : Constants} {F B τ P X Y κ a : ℝ}

/-- One bound suffices for the last three fields of ForwardPartition.Control. -/
def forwardBound (lo C W : ℝ) : ℝ :=
  max (2 * (1 + C)^2) (max ((4 / lo + 3) * (1 + C)) W)

theorem Data.control (d : Data c F B τ P X Y κ a) {lo C W : ℝ}
    (h : forwardBound lo C W ≤ F) :
    2 * (1 + C)^2 ≤ d.coefficients.H ∧
    (4 / lo + 3) * (1 + C) ≤ d.coefficients.H ∧ W ≤ d.coefficients.H := by
  simpa only [forwardBound, max_le_iff] using h.trans d.large

/-- Only the good endpoints and the two families of runs remain. -/
def Data.direction {w : LongWindow.Window} {r V : ℝ} {g : Set ℝ}
    {μ ω : SignedMeasure Circle} (d : Data c F w.B τ P X Y w.κ (r - w.t))
    (good : Dense g) (backward : BackJoin.Families w.W w.B w.a w.k w.T w.t c μ g)
    (forward : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
      (∀ j ∈ J, w.B * j.length ≤ WaveMass.amount (Part.variation.mass μ) j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : δ ∈ Ioc 0 (d.mesh.τ ^ 2),
        LongWindow.Available w μ ω J (MeshLink.accuracy d.coefficients δ hδ) c V) :
    LongWindow.Direction w τ P X Y r μ ω V where
  const := c
  g := g
  good := good
  scale := d.scale
  factor := d.factor
  backward := backward
  mesh := d.mesh
  B := d.threshold
  K := d.K
  A := d.A
  time := d.time
  coefficients := d.coefficients
  lag := d.lag
  width := d.width
  cell := d.cell
  forward := forward

end

/-- The backward bound controls c.H. The forward bound may be taken
to be forwardBound lo C W. The cap is any prescribed upper bound on τ. -/
structure Plan where
  back : ℝ
  front : ℝ
  cap : ℝ
  positive : 0 < cap

namespace Plan

variable (p : Plan) {c : Constants} {B b P : ℝ}

def H := max 1 p.front
def C := 4 * p.H ^ 2
def K := 8 * p.C
def A := 2 * p.H
def C₄ := 32 * p.C
def C₅ := 3 * (5 * p.C ^ 2 + 1) * p.C₄
def τ (b : ℝ) := p.C₄ / b

/-- Enlarge the paper's cutoff to impose the additional cap on τ. -/
def B₀ := max 1 (max (p.C₄ / p.cap) (max (2 * p.C₄)
  (max (8 * (8 * p.back)) (2 * p.C₅ * (8 * p.back)))))

theorem one : 1 ≤ p.B₀ := le_max_left _ _
theorem one_H : 1 ≤ p.H := le_max_left _ _
theorem one_C : 1 ≤ p.C := by
  unfold C
  linarith only [show 1 ≤ p.H ^ 2 from one_le_pow₀ p.one_H]
theorem C₄_pos : 0 < p.C₄ := by
  unfold C₄
  linarith only [p.one_C]

theorem time (hb : p.B₀ ≤ b) :
    0 < p.τ b ∧ 2 * p.τ b ≤ 1 ∧ p.τ b ≤ p.cap := by
  have pos := zero_lt_one.trans_le (p.one.trans hb)
  simp only [B₀, max_le_iff] at hb
  obtain ⟨_,cap,short,_⟩ := hb
  unfold τ
  refine ⟨div_pos p.C₄_pos pos, ?_, (div_le_iff₀' pos).mpr ((div_le_iff₀ p.positive).mp cap)⟩
  rwa [← mul_div_assoc, div_le_iff₀ pos, one_mul]

theorem sign (hP : c.coeff ≤ P) : 0 ≤ sourceFactor p.K p.A * P := by
  have hC := zero_lt_one.trans_le p.one_C
  have hH := zero_lt_one.trans_le p.one_H
  have hp := c.longCoeff_nonneg.trans (c.longCoeff_le.trans hP)
  unfold sourceFactor K A
  positivity

private theorem cell_bound (hb : p.B₀ ≤ b) (hc : c.H ≤ p.back) :
    2 * p.C₅ * (8 * c.H) ≤ b := by
  have h₄ := p.C₄_pos
  have h₅ : 0 < p.C₅ := by unfold C₅; positivity
  have h : 2 * p.C₅ * (8 * p.back) ≤ b := by
    simp only [B₀, max_le_iff] at hb
    exact hb.2.2.2.2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num))
    (by positivity)).trans h

private theorem eventually_width (D E : ℝ) :
    ∀ᶠ k in 𝓝[≥] (0 : ℝ), D * k * E ≤ 1 := by
  have ht : Tendsto (fun k : ℝ => D * k * E) (𝓝[≥] 0) (𝓝 0) := by
    have h : Tendsto (fun k : ℝ => k) (𝓝[≥] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h.const_mul D).mul_const E
  exact ht.eventually (eventually_le_nhds zero_lt_one)

/-- Use b = B for the paper's τ = C₄ / B, or b = B₀ for a single
time scale valid for all larger B. The choice of κ is uniform in the
lag and includes κ = 0. Only c.H is constrained by the plan. -/
theorem eventually (hb : p.B₀ ≤ b) (hB : b ≤ B) (hc : c.H ≤ p.back)
    (hP : c.coeff ≤ P) :
    ∀ᶠ k in 𝓝[≥] (0 : ℝ), ∀ a ∈ Icc (p.τ b) (2 * p.τ b),
      Nonempty (Data c p.front B (p.τ b) P p.K p.A k a) := by
  obtain ⟨ht,hs,_⟩ := p.time hb
  have short : p.τ b ≤ 1 := by linarith only [ht, hs]
  have pos := zero_lt_one.trans_le (p.one.trans hb)
  have prod : b * p.τ b = p.C₄ := mul_div_cancel₀ _ pos.ne'
  filter_upwards [c.eventually_small B,
    eventually_width c.threshold (p.C * (p.K + 1) + p.K),
    eventually_width c.threshold (p.C * (16 * p.A + 1))] with k small sy sx
  let q : Compression.Scale := {
    C := p.C, K := p.K, A := p.A, B := b, τ := p.τ b
    ρ := c.threshold * k, ζ := 0, ε := 0
    hC := p.one_C, hK := le_rfl
    hA := by unfold A; linarith only [p.one_H]
    hτ := ht, short := short, hB := prod.ge
    hρ := mul_nonneg c.threshold_nonneg small.nonneg
    smallY := sy, smallX := sx
    hζ := le_rfl, mesh := by simpa using ht.le
    hε := le_rfl, netErr := by simp
    widthErr := by simp }
  have cell := CompressionLink.cellTest_of_large (c := c) q prod (p.cell_bound hb hc)
  let m : Compression.Scale := { q with
    B := B, hB := q.hB.trans (mul_le_mul_of_nonneg_right hB ht.le) }
  intro a ha
  let u : MeshLink.Parameters m := {
    H := p.H, e := 0, a := a, one := p.one_H, nonneg := le_rfl
    lower := ha.1, upper := ha.2, short := ha.2.trans hs
    width := le_rfl, oscillation := le_rfl
    fine := by rw [mul_zero]; exact mul_nonneg m.hτ.le m.hε }
  -- Start at the coarsest permitted positive mesh. Later refinements
  -- preserve H, the lag, the width test and the cell density.
  have hδ : m.τ ^ 2 ∈ Ioc (0 : ℝ) (m.τ ^ 2) := ⟨pow_pos ht _, le_rfl⟩
  exact ⟨⟨small, hP, MeshLink.scale m _ hδ, rfl, rfl, rfl, rfl,
    MeshLink.accuracy u _ hδ, rfl, le_rfl, cell, le_max_right _ _⟩⟩

/-- A closed interval of admissible κ, for use with uniform cap bounds. -/
theorem choose (hb : p.B₀ ≤ b) (hB : b ≤ B) (hc : c.H ≤ p.back)
    (hP : c.coeff ≤ P) :
    ∃ κ₀ > (0 : ℝ), ∀ k ∈ Icc 0 κ₀, ∀ a ∈ Icc (p.τ b) (2 * p.τ b),
      Nonempty (Data c p.front B (p.τ b) P p.K p.A k a) := by
  obtain ⟨d,hd,h⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (p.eventually hb hB hc hP)
  exact ⟨d / 2, half_pos hd, fun _ hk => h ⟨hk.1, hk.2.trans_lt (half_lt_self hd)⟩⟩

end Plan

/-- Choose the absolute constants, then B, then the short-step constants
and the common loss coefficient. The extra cap can be arbitrarily small. -/
theorem choose (R F : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ B₀ ≥ (1 : ℝ), ∃ C₄ K A : ℝ, ∀ B ≥ B₀,
      let τ := C₄ / B
      0 < τ ∧ 2 * τ ≤ 1 ∧ τ ≤ T ∧
      ∀ c : Constants, c.H ≤ R → ∃ P : ℝ, c.coeff ≤ P ∧ 0 ≤ sourceFactor K A * P ∧
        ∃ κ₀ > (0 : ℝ), ∀ k ∈ Icc 0 κ₀, ∀ a ∈ Icc τ (2 * τ),
          Nonempty (Data c F B τ P K A k a) := by
  let p : Plan := ⟨R, F, T, hT⟩
  refine ⟨p.B₀, p.one, p.C₄, p.K, p.A, fun B hb => ?_⟩
  obtain ⟨ht,hs,hcap⟩ := p.time hb
  exact ⟨ht, hs, hcap, fun c hc =>
    ⟨c.coeff, le_rfl, p.sign (c := c) le_rfl, p.choose hb le_rfl hc le_rfl⟩⟩

/-- For fixed short-step constants the lag interval and all three
coefficients can be fixed once for every B above the cutoff. -/
theorem choose_fixed (c : Constants) (F : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ B₀ ≥ (1 : ℝ), ∃ τ K A P : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ τ ≤ T ∧
      c.coeff ≤ P ∧ 0 ≤ sourceFactor K A * P ∧
      ∀ B ≥ B₀, ∃ κ₀ > (0 : ℝ), ∀ k ∈ Icc 0 κ₀, ∀ a ∈ Icc τ (2 * τ),
        Nonempty (Data c F B τ P K A k a) := by
  let p : Plan := ⟨c.H, F, T, hT⟩
  obtain ⟨ht,hs,hcap⟩ := p.time (b := p.B₀) le_rfl
  exact ⟨p.B₀, p.one, p.τ p.B₀, p.K, p.A, c.coeff, ht,
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr hs, hcap, le_rfl,
    p.sign (c := c) le_rfl, fun _ hb => p.choose le_rfl hb le_rfl le_rfl⟩

end LongChoice
end PeriodicEuler
end
end
