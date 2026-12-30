-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortHistories
public import PeriodicEuler.LocalTheory

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PeriodicEuler
open Localize JointChoice
set_option autoImplicit false

variable {G : Gas} {base : State}

/-- The initial slice qualifies for a short step. At any reached slice
only its two measured masses have to be checked. The neighbourhood,
wave threshold, time numerator and entropy coefficient are all fixed
before choosing the density threshold. -/
def ShortEntropyOn (L : LineInput G base) (F : RiemannSolver) (δ ε c₀ C : ℝ) : Prop :=
  ∀ u : Profile, Small base u δ → ∀ U S, MaximalFlow L u U S →
    soundMass (F.W U) 0 + F.K U 0 ≤ ε ∧
    ∀ t ∈ S, soundMass (F.W U) t + F.K U t ≤ ε →
      ∀ B ≥ (1:ℝ), Icc t (t + c₀ / B) ⊆ S ∧
        ∀ v ∈ Icc t (t + c₀ / B),
          VarLe (field U entropy v - field U entropy t) (C * clusterSize (F.W U) B t)

/-- A chart for the conserved mean controls the state at a restart.
First choose the wave threshold for all reached slices, then shrink
the data ball once to ensure that the initial slice qualifies as well. -/
theorem short_entropy_of_chart (m : GasSolver G base) (L : LineInput G base)
    (fans : LineModels L.toLineSolver) (err : Sound.Formula L.toLineSolver)
    {V : Set State} {A r : ℝ} (chart : ChartBounds G V A)
    (hr : 0 < r) (sub : closedBall base r ⊆ V) (inside : r ≤ m.radius)
    (states : LineRange L (closedBall base r)) :
    let s := (SoundChoice.choose m fans).boost
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ L.smallRadius ∧ 0 < ε ∧
      ShortEntropyOn L m.F δ ε (plan s).c₀ (plan s).H := by
  intro s
  obtain ⟨b,hb,step⟩ := Launch.short_step m fans err
  let γ := min r (radius s / (2*(A^2+1)))
  have positive := radius_pos s
  have hγ : 0 < γ := lt_min hr (by positivity)
  have domain : γ ≤ r := min_le_left _ _
  have le : γ ≤ radius s / (2*(A^2+1)) := min_le_right _ _
  have bound := (le_div_iff₀ (by positivity)).mp le
  have size : γ ≤ radius s := by
    linarith only [bound,hγ,mul_nonneg hγ.le (sq_nonneg A)]
  have fit : A^2*(γ+γ) ≤ radius s := by linarith only [bound,hγ]
  let ε := min b (cap m γ)
  have he : 0 < ε := lt_min hb (cap_pos m hγ)
  obtain ⟨K,hK,initial⟩ := Cycle.Scale.initial_linear m
  have hp := zero_lt_one.trans_le hK
  let δ := min γ (min 1 (ε / (2*K)))
  have hd : 0 < δ := lt_min hγ (lt_min zero_lt_one (by positivity))
  have small : δ ≤ γ := min_le_left _ _
  have one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have cost : 2*K*δ ≤ ε :=
    (le_div_iff₀' (by positivity : 0 < 2*K)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,ε,hd,small.trans (size.trans (min_le_right _ _)),he,?_⟩
  intro u hu U S mx
  have init (z : ℝ) : u z ∈ closedBall base r :=
    mem_closedBall.mpr ((hu.2.1 z).trans (small.trans domain))
  constructor
  · have h₀ : Small base (U 0) δ := mx.graph.initial.symm ▸ hu
    have mem (z : ℝ) : U 0 z ∈ closedBall base m.radius := by
      rw [mx.graph.initial]
      exact closedBall_subset_closedBall inside (init z)
    obtain ⟨a,k⟩ := initial one h₀ mem
    exact (add_le_add a k).trans (by linarith only [cost])
  intro t ht mass
  have start : Launch s U t :=
    launch s chart hr sub inside mx (hu.mono small) (mx.range states init) size fit
      (mx.graph.nonneg ht) (mx.regular t ht) (mass.trans (min_le_right _ _))
  have both : WaveBounds (soundMass (m.F.W U)) (m.F.K U) b b t := by
    have total : soundMass (m.F.W U) t + m.F.K U t ≤ b := mass.trans (min_le_left _ _)
    exact ⟨(le_add_of_nonneg_right (m.F.K_nonneg U t)).trans total,
      (le_add_of_nonneg_left (soundMass_nonneg _ _)).trans total⟩
  intro B hB
  refine ⟨?_,step U t start both B hB⟩
  intro v hv
  have short : v ∈ Icc t (t+1) :=
    ⟨hv.1,hv.2.trans (add_le_add_right ((plan s).time hB).2.1 _)⟩
  exact (mx.domain v).mp (start.valid v short).1

/-- The standalone short estimate holds on every sufficiently small
choice of the line neighbourhood and for every maximal trajectory.
This result uses neither slicing nor any long-time cluster estimate. -/
theorem short_entropy_uniform (gas : G.Regular base) (line : LineTheory G base) :
    ∃ r₀ > (0:ℝ), r₀ ≤ gas.solver.frozenBox.radius ∧
      ∀ r (hr : 0 < r), r ≤ r₀ →
        ∃ δ ε c₀ C : ℝ, 0 < δ ∧ δ ≤ (line.solver r hr).smallRadius ∧
          0 < ε ∧ 0 < c₀ ∧ 0 < C ∧
          ShortEntropyOn (line.solver r hr) gas.solver.F δ ε c₀ C := by
  obtain ⟨V,hV,A,chart⟩ := gas.exists_chartBounds
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let m := gas.solver
  refine ⟨min R m.frozenBox.radius,lt_min hR m.frozenBox.positive,min_le_right _ _,?_⟩
  intro r hr le
  have inner : closedBall base r ⊆ V :=
    (closedBall_subset_closedBall (le.trans (min_le_left _ _))).trans sub
  have inside := (le.trans (min_le_right _ _)).trans m.frozenBox.inside
  obtain ⟨K,hK,law⟩ := line.error r hr
  let s := (SoundChoice.choose m (line.fans r hr)).boost
  obtain ⟨δ,ε,hd,small,he,run⟩ := short_entropy_of_chart m (line.solver r hr)
    (line.fans r hr) ⟨K,hK,law⟩ chart hr inner inside (line.confined r hr)
  exact ⟨δ,ε,(plan s).c₀,(plan s).H,hd,small,he,(plan s).c₀_pos,(plan s).H_pos,run⟩

/-- Lemma 4.8. A single maximal solution works for every density
threshold, every reached start with small wave bounds and every time
of the closed step. The same bounds apply at the initial time. -/
theorem standalone_short (gas : G.Regular base) (semigroup : StandardLine G base) :
    let line := StandardLine.theory gas semigroup
    let F := gas.solver.F
    ∃ r₀ > (0:ℝ), r₀ ≤ gas.solver.frozenBox.radius ∧
      ∀ r (hr : 0 < r), r ≤ r₀ →
        ∃ δ ε c₀ C : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < c₀ ∧ 0 < C ∧
          ∀ u : Profile, Small base u δ →
            ∃ U S, MaximalFlow (line.solver r hr) u U S ∧
              soundMass (F.W U) 0 + F.K U 0 ≤ ε ∧
              ∀ t ∈ S, ∀ a k : ℝ, a+k ≤ ε →
                WaveBounds (soundMass (F.W U)) (F.K U) a k t →
                ∀ B ≥ (1:ℝ), Icc t (t + c₀ / B) ⊆ S ∧
                  ∀ v ∈ Icc t (t + c₀ / B),
                    VarLe (field U entropy v - field U entropy t)
                      (C * clusterSize (F.W U) B t) := by
  intro line F
  obtain ⟨r₀,pos,box,all⟩ := short_entropy_uniform gas line
  refine ⟨r₀,pos,box,?_⟩
  intro r hr le
  obtain ⟨δ,ε,c₀,C,hd,small,he,hc,hC,steps⟩ := all r hr le
  refine ⟨δ,ε,c₀,C,hd,he,hc,hC,?_⟩
  intro u hu
  obtain ⟨U,S,mx⟩ := (line.solver r hr).maximal hu small
  obtain ⟨initial,run⟩ := steps u hu U S mx
  refine ⟨U,S,mx,initial,?_⟩
  intro t ht a k size caps
  exact run t ht ((add_le_add caps.1 caps.2).trans size)

end PeriodicEuler
end
end
