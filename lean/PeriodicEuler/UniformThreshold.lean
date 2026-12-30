-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasUnit

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Classical
namespace PeriodicEuler

set_option autoImplicit false

/-! Lemma 2.5. The common initial count uses the variation cap for the
three coordinates and the two wave caps for the signed sampling mesh. -/

variable {G : Gas} {base : State} {m : GasSolver G base}
    {u : Profile} {δ α κ ε θ : ℝ} {j : ℕ}

/-- One set of counting limits for all profiles with these caps. -/
def TurnCount.uniformLimits (δ α κ Δ C ε : ℝ) : Finiteness.Limits :=
  Finiteness.Limits.mesh (3 * (5 + 4 * (3*δ + (α+κ)))) (α+1) Δ (TurnCount.turns C) ε

namespace Sampling.Plan
variable {F : RiemannSolver} (plan : Plan F u)

/-- The mass used to count grid nodes and the sound mass used to split
the initial fans are both bounded before the plan is chosen. -/
theorem uniform_masses (variation : VarLe u δ)
    (sound : (F.measurements u).1.total ≤ α) (contacts : (F.measurements u).2 ≤ κ) :
    (combined plan.exact).real univ ≤ 3*δ + (α+κ) ∧ (packet plan.exact).sound ≤ α := by
  rw [combined, measureReal_add_apply]
  refine ⟨add_le_add (plan.exact.bv.stateVariation_univ_le variation) ?_, ?_⟩
  · change plan.W.size ≤ α+κ
    rw [StripSampling.control_size]
    exact add_le_add sound contacts
  · rw [plan.exact.measurements_eq] at sound
    exact sound

/-- A pointwise seed, including at an early index if its mesh is already fine. -/
theorem uniform_seed (C Δ : ℝ) (variation : VarLe u δ)
    (sound : (F.measurements u).1.total ≤ α) (contacts : (F.measurements u).2 ≤ κ)
    (mesh : plan.η j ≤ 1) (accuracy : PrefixLink.samplingError plan.W plan.coeff (plan.η j) ≤ 1) :
    PrefixBook.Seed (TurnCount.uniformLimits δ α κ Δ C (plan.η j)) C Δ (plan.η j)
      (plan.initialRoster j (plan.η j)) := by
  have pos := (plan.grid j).grid.positive
  refine ⟨pos, ⟨_, _, Δ, le_rfl, rfl⟩, plan.initial_nodup j _, ?_⟩
  obtain ⟨mass, acoustic⟩ := plan.uniform_masses variation sound contacts
  have count := (plan.grid j).card_le mesh mass
  rw [(plan.grid j).card] at count
  have sampled : (packet (plan.sampled j)).sound ≤ α+1 := by
    unfold PrefixLink.Measures.sound at acoustic ⊢
    unfold PrefixLink.samplingError WaveMass.size at accuracy
    linarith only [(plan.signed j).w.period.variation, (plan.signed j).z.period.variation,
      accuracy, acoustic]
  have bound := (plan.initial_count j pos).trans (add_le_add
    (mul_le_mul_of_nonneg_left count (by norm_num : (0:ℝ) ≤ 3))
    (div_le_div_of_nonneg_right sampled pos.le))
  rw [← mul_div_assoc] at bound
  unfold TurnCount.uniformLimits Finiteness.Limits.mesh
  exact_mod_cast bound.trans (Nat.le_ceil _)

end Sampling.Plan

/-- Choose one positive function of the tolerance. For each positive
tolerance the generation cutoff works for every smaller threshold. -/
theorem Finiteness.uniform_threshold (l : ℝ → Finiteness.Limits) {C : ℝ} (hc : 0 ≤ C) :
    ∃ θ₀ : ℝ → ℝ, (∀ ε > 0, 0 < θ₀ ε) ∧ ∀ ε > 0, ∃ g : ℕ,
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ ε → Finiteness.Choice (l ε) C ε θ g := by
  have point (ε : ℝ) : ∃ t : ℝ, 0 < t ∧ (0 < ε → ∃ g : ℕ,
      ∀ θ : ℝ, 0 < θ → θ ≤ t → Finiteness.Choice (l ε) C ε θ g) := by
    by_cases he : 0 < ε
    · obtain ⟨g,t,ht,h⟩ := Finiteness.threshold (l ε) hc he
      exact ⟨t,ht,fun _ => ⟨g,h⟩⟩
    exact ⟨1,one_pos,fun h => (he h).elim⟩
  choose θ₀ spec using point
  exact ⟨θ₀,fun ε _ => (spec ε).1,fun ε => (spec ε).2⟩

namespace Cycle.Scale

variable (p : Scale m)

/-- A common upper bound on the mesh tolerance controls the sampling
error as well as the launch, speed and state restrictions. -/
theorem uniform_mesh (strict : p.c + m.J < p.C) (ha : 0 < α) (κ : ℝ) :
    ∃ ε₀ > (0 : ℝ), ∀ {u : Profile} (plan : Sampling.Plan m.F u),
      plan.coeff = 2*m.L*m.K^2 →
      (m.F.measurements u).1.total ≤ α → (m.F.measurements u).2 ≤ κ →
      ∀ j, plan.η j ≤ ε₀ →
        plan.η j ≤ 1 ∧ plan.η j ≤ p.γ / 2 ∧ p.c + m.J + plan.η j ≤ p.C ∧
        p.H * plan.η j ≤ p.R / 8 ∧
        PrefixLink.samplingError plan.W plan.coeff (plan.η j) ≤ min 1 (α^2 / 2) := by
  have linear : Tendsto (fun ε : ℝ => 2 * (2*m.L*m.K^2 * ε * (α+κ))) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [mul_zero,zero_mul] using
      (((h.const_mul (2*m.L*m.K^2)).mul_const (α+κ)).const_mul 2)
  have near : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 ∧ ε < p.γ/2 ∧ ε < p.C - (p.c + m.J) ∧
      ε < p.Δ ∧ 2 * (2*m.L*m.K^2 * ε * (α+κ)) < min 1 (α^2 / 2) := by
    filter_upwards [gt_mem_nhds zero_lt_one,gt_mem_nhds (half_pos p.gap),
      gt_mem_nhds (sub_pos.mpr strict),gt_mem_nhds p.mass,
      linear.eventually (gt_mem_nhds (lt_min zero_lt_one (by positivity : 0 < α^2 / 2)))]
      with ε mesh tiny speed size accuracy
    exact ⟨mesh,tiny,speed,size,accuracy⟩
  obtain ⟨ε₀,pos,fit⟩ := nhds_basis_closedBall.mem_iff.mp near
  refine ⟨ε₀,pos,?_⟩
  intro u plan coeff sound contacts j fine
  have he := (plan.grid j).grid.positive
  have mem : plan.η j ∈ closedBall (0 : ℝ) ε₀ := by
    rwa [mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos he]
  obtain ⟨mesh,tiny,speed,size,accuracy⟩ := fit mem
  refine ⟨mesh.le,tiny.le,by linarith only [speed],
    (mul_le_mul_of_nonneg_left size.le (zero_le_one.trans p.small.one)).trans p.state,?_⟩
  rw [← coeff] at accuracy
  rw [PrefixLink.samplingError,StripSampling.control_size]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add sound contacts) (mul_nonneg plan.nonneg he.le))
    (by norm_num)) accuracy.le

/-- The actual driver accepts any certified counting limits. The terminal
history and all prefix estimates are read from this same driver. -/
theorem tracked_of_scale (cost : (p.c+2) * max m.J m.K ≤ p.H)
    (plan : Sampling.Plan m.F u) (close : ∀ x, u x ∈ closedBall base p.launchBall)
    (scale : OneStep.Scale α κ (64*p.C^2))
    (sound : (m.F.measurements u).1.total ≤ α) (contacts : (m.F.measurements u).2 ≤ κ)
    (size : 2*α + (2*κ + α^2) ≤ p.Δ)
    (mesh : plan.η j ≤ 1) (tiny : plan.η j ≤ p.γ / 2)
    (speed : p.c + m.J + plan.η j ≤ p.C)
    (accuracy : PrefixLink.samplingError plan.W plan.coeff (plan.η j) ≤ α^2 / 2)
    {l : Finiteness.Limits}
    (sc : PrefixBook.Scale (plan.initialRoster j (plan.η j)) l p.H p.R p.Δ (plan.η j) θ) :
    ∃ d : Driver m plan j, TrackedUnit p θ d ∧ d.l = l ∧ d.D = p.H ∧ d.Δ = p.Δ := by
  obtain ⟨s,init,_⟩ := p.D.of_profile.choose_spec.2 (U := u)
    (fun x => closedBall_subset_closedBall (min_le_left _ _) (close x)) plan j _
    (plan.grid j).grid.positive
  let w := p.allowance init sc.positive scale le_rfl sound contacts accuracy size
  have room := p.room_of_anchor cost init w mesh
    (closedBall_subset_closedBall (min_le_right _ _) (close _))
  let A := launch p.D p.B plan j init p.upper sc.positive
  have margin : A.Margin p.γ := ⟨p.gap,p.floor,p.excess⟩
  have cap : p.γ ≤ m.J :=
    p.floor.trans ((FanReadout.sound_floor m (mem_closedBall_self m.positive.le)).trans
      (p.D.bounds.sound base (mem_closedBall_self p.D.positive.le)).2)
  have ok : w.Available p.R := w.available room margin tiny cap speed
  let d := ok.driver room rfl margin sc
  have sub : p.launchBall ≤ p.R := (min_le_right _ _).trans (by linarith only [p.room.1])
  have anchor : u ((plan.grid j).grid.cut 0) ∈ closedBall base d.R :=
    closedBall_subset_closedBall sub (close _)
  refine ⟨d,?_,rfl,rfl,rfl⟩
  refine ⟨rfl,rfl,rfl,d.mesh,rfl,rfl,ok.prefixErrors room rfl margin sc d.endState,
    ⟨_,_,d.endState.history,d.endState.endTime⟩,d.endState.tracks.layout,
    (Clock.invariant d.endState.history.forget).1.trans_le d.endState.count,?_,
    d.endState.physicalRun_start,fun s => d.endState.timeline_periodic s d.endState.fallback,
    fun s => d.endState.timeline_ball s anchor,d.endState.tracked_history⟩
  intro n t x F q prev
  obtain ⟨length,_,bounds⟩ := (d.script.conclusion d.scale).prefixes prev
  exact ⟨length.ge.trans bounds.events,bounds⟩

end Cycle.Scale

/-- Lemma 2.5 for the gas solver. Fix the mesh tolerance and the function
of ε before the initial profile, the sequence of tolerances and the null
set. At every sufficiently fine index, all positive thresholds up to the
common cutoff give tracked units with the same numerical event bounds. -/
theorem Gas.Regular.tracked_unit_on_uniform (gas : G.Regular base) :
    let m := gas.solver
    ∃ p : Cycle.Scale m, ∃ δ > (0 : ℝ), ∃ α κ : ℝ,
      OneStep.Scale α κ (64*p.C^2) ∧ 2*α + (2*κ + α^2) ≤ p.Δ ∧
      ∃ ε₀ > (0 : ℝ), ∃ θ₀ : ℝ → ℝ, (∀ ε > 0, 0 < θ₀ ε) ∧
      ∀ u : Profile, Small base u δ →
        (m.F.measurements u).1.total ≤ α ∧ (m.F.measurements u).2 ≤ κ ∧
        ∀ {η : ℕ → ℝ}, (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
        ∀ {bad : Set Circle}, volume bad = 0 →
          ∃ plan : Sampling.Plan m.F u, Cycle.TrackedSamples p η bad plan ∧
            ∀ j, η j ≤ ε₀ → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ (η j) →
              ∃ d : Cycle.Driver m plan j, Cycle.TrackedUnit p θ d ∧
                d.l = TurnCount.uniformLimits δ α κ p.Δ p.H (η j) ∧
                d.D = p.H ∧ d.Δ = p.Δ := by
  let m := gas.solver
  obtain ⟨p,cost,strict⟩ := Cycle.Scale.unit_scale m
  obtain ⟨δ,hd,α,κ,scale,size,small⟩ := p.small_caps
  obtain ⟨ε₀,he,fine⟩ := p.uniform_mesh strict scale.pos κ
  let l := TurnCount.uniformLimits δ α κ p.Δ p.H
  obtain ⟨θ₀,positive,choice⟩ :=
    Finiteness.uniform_threshold l (zero_le_one.trans p.small.one)
  refine ⟨p,δ,hd,α,κ,scale,size,ε₀,he,θ₀,positive,?_⟩
  intro u hu
  obtain ⟨inside,close,sound,contacts⟩ := small hu
  refine ⟨sound,contacts,?_⟩
  intro η pos vanish bad null
  obtain ⟨plan,rfl,avoid,coeff,signed,cells,initial⟩ :=
    m.sampling_sequence hu.1 inside pos vanish null
  have drivers (j : ℕ) (hj : plan.η j ≤ ε₀) (θ : ℝ) (ht : 0 < θ) (le : θ ≤ θ₀ (plan.η j)) :
      ∃ d : Cycle.Driver m plan j, Cycle.TrackedUnit p θ d ∧
        d.l = l (plan.η j) ∧ d.D = p.H ∧ d.Δ = p.Δ := by
    obtain ⟨mesh,tiny,speed,room,accuracy⟩ := fine plan coeff sound contacts j hj
    have seed := plan.uniform_seed p.H p.Δ hu.2.2 sound contacts mesh
      (accuracy.trans (min_le_left _ _))
    obtain ⟨g,cut⟩ := choice _ seed.positive
    exact p.tracked_of_scale cost plan close scale sound contacts size mesh tiny speed
      (accuracy.trans (min_le_right _ _)) (l := l (plan.η j)) (θ := θ)
      ⟨seed,p.small,⟨g,cut θ ht le⟩,p.room.1,p.state,room⟩
  refine ⟨plan,⟨rfl,avoid,coeff,signed,cells,initial,?_⟩,drivers⟩
  filter_upwards [plan.vanish.eventually_lt_const he] with j hj
  refine ⟨θ₀ (plan.η j),positive _ (pos j),?_⟩
  intro θ ht le
  obtain ⟨d,tracked,_⟩ := drivers j hj.le θ ht le
  exact ⟨d,tracked⟩

end PeriodicEuler
end
end
