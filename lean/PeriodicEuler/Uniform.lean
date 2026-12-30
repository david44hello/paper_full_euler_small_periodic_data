-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Construction

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PeriodicEuler

/-- The constants from the local solver, gas law, and strip constructions,
before selecting the continuation radius. -/
structure LocalScales extends Parameters where
  L : ℝ
  M : ℝ
  ρ : ℝ
  R : ℝ
  c₁ : ℝ
  J : ℝ
  r₀ : ℝ
  domain : Set State
  hL : 0 < L
  hM : 0 < M
  hρ : 0 < ρ
  hR : 0 < R
  solver : 1 ≤ c₁
  hr₀ : 0 < r₀
  product : 0 ≤ sourceFactor X Y * P

def LocalScales.large (p : LocalScales) : ℝ :=
  max 1 (max p.J (max (p.total + p.D)
    (max p.H (max (Sound.constant p.M) (OneStep.coefficient p.c₁)))))

/-- A uniform choice can be made after fixing all the local constants.
The neighbouring cluster contribution is small enough at every cap below r. -/
theorem LocalScales.choose (p : LocalScales) (L : ℝ) :
    ∃ q : Uniform, q.domain = p.domain ∧ q.chart = L ∧
    q.toParameters = p.toParameters ∧ q.L = p.L ∧ q.C = p.large ∧
    q.M = p.M ∧ q.ρ = p.ρ ∧ q.R = p.R ∧ q.c₁ = p.c₁ ∧
    q.d₀ = q.r ∧ q.r ≤ p.r₀ ∧ p.J ≤ q.C ∧
    ∀ a k : ℝ, 0 ≤ a → 0 ≤ k → a + k ≤ q.r →
      0 ≤ sourceFactor q.X q.Y * q.error a k ∧
      6 * (sourceFactor q.X q.Y * q.error a k) ≤ 1 := by
  let C := p.large
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hJ : p.J ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₁ : p.total + p.D ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : p.H ≤ C := by unfold C large; grind
  have h₃ : Sound.constant p.M ≤ C := by unfold C large; grind
  have h₄ : OneStep.coefficient p.c₁ ≤ C := by unfold C large; grind
  let η := Sound.etaMax p.ρ
  have he : 0 < η := Sound.etaMax_pos p.hρ
  have hT := tailRadius_pos hC (show 0 ≤ 4*C from by positivity) he
    (by norm_num : (0:ℝ) < 1/2)
  let H := sourceFactor p.X p.Y * p.P
  have hH : 0 ≤ H := p.product
  let condition (x : ℝ) := x ≤ p.r₀ ∧ x ≤ 1/2 ∧ 4*C*x ≤ 1 ∧
      x ≤ tailRadius C (4*C) η (1/2) ∧ 5*x ≤ p.R ∧
      132*p.c₁*x ≤ 1 ∧ L^2*(1+C)*(x+x) ≤ p.R ∧ 6*(H*x^3) ≤ 1
  have small {f : ℝ → ℝ} {b : ℝ} (hf : ContinuousAt f 0) (hb : f 0 < b) :
      ∀ᶠ x in 𝓝 (0:ℝ), f x ≤ b :=
    (hf.tendsto.eventually_lt_const hb).mono (fun _ h => h.le)
  have hcond : ∀ᶠ x in 𝓝[>] (0:ℝ), condition x := by
    have hR := p.hR
    have hr := p.hr₀
    have hh : ∀ᶠ x in 𝓝 (0:ℝ), condition x := by
      unfold condition
      simp only [eventually_and]
      repeat' apply And.intro
      all_goals
        apply small
        · fun_prop
        · norm_num [hR,hr,hT]
    exact hh.filter_mono nhdsWithin_le_nhds
  obtain ⟨r,⟨hr₀,hhalf,hs,ht,hR,hsmall,hnear,hprod⟩,hr⟩ :=
    (hcond.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin)).exists
  have hr' : 0 < r := hr
  let q : Uniform := {
    toScales := {
      toParameters := p.toParameters
      L := p.L, C := C, η₀ := η, r := r, M := p.M, ρ := p.ρ
      hL := p.hL, hC := hC, he := he, hr := hr', hM := p.hM, hρ := p.hρ
      absorb := h₁, step := h₂, sound := h₃, admissible := le_rfl, half := hhalf
      small := hs, radius := ht }
    d₀ := r, R := p.R, c₁ := p.c₁, chart := L, domain := p.domain
    initial := hr', smallData := by linarith, solver := p.solver, gain := h₄
    localRadius := hR, smallStep := hsmall, near := hnear }
  refine ⟨q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hr₀,hJ,?_⟩
  intro a k ha hk hsum
  change a+k ≤ r at hsum
  have ha' : a ≤ 1 := by linarith
  have hle : k + a^2 ≤ r := by nlinarith
  change 0 ≤ sourceFactor p.X p.Y * (p.P * (k+a^2)^3) ∧
    6 * (sourceFactor p.X p.Y * (p.P * (k+a^2)^3)) ≤ 1
  rw [← mul_assoc]
  exact ⟨mul_nonneg hH (by positivity), (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 3) hH)
    (by norm_num : (0:ℝ) ≤ 6)).trans hprod⟩

/-- The chart bounds can be derived from the regular gas law. The construction
is required only inside a sufficiently small neighbourhood of the base. -/
theorem combined_from_construction {G : Gas} {base : State} (hG : G.Regular base)
    (build : ∀ V ∈ 𝓝 base, ∀ L : ℝ, ChartBounds G V L → ∃ p : Uniform,
      p.domain ⊆ V ∧ base ∈ p.domain ∧ p.chart = L ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ p.d₀ → ∀ u, Small base u δ →
        ∃ U W K, Nonempty (Construction G base p δ u U W K)) :
    CombinedClaim G base := by
  obtain ⟨V,hV,L,hc⟩ := hG.exists_chartBounds
  obtain ⟨p,hsub,hb,hl,inputs⟩ := build V hV L hc
  have hp : ChartBounds G p.domain p.chart := by
    rw [hl]
    exact ⟨hc.positive,fun x hx y hy => hc.forward x (hsub hx) y (hsub hy),
      fun x hx y hy => hc.backward x (hsub hx) y (hsub hy)⟩
  apply combined_from_trajectories hG hp hb
  intro δ hd hd' u hu
  obtain ⟨U,W,K,⟨h⟩⟩ := inputs _ hd hd' _ hu
  exact ⟨U,W,K,h.trajectory hp hu⟩

end PeriodicEuler
end
end
