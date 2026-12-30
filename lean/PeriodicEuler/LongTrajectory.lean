-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ClusterTheorem
public import PeriodicEuler.CompoundJump
public import PeriodicEuler.EntropyCeiling
public import PeriodicEuler.ZeroSound

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
namespace PeriodicEuler

/-- At a compound jump both wave strengths are measured by the full
Riemann solution, even when the two velocity increments cancel. -/
def CompoundDecay (F : RiemannSolver) (U : Flow) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ x : ℝ,
    |F.β (Function.leftLim (U t) x) (U t x)| +
      |F.α (Function.leftLim (U t) x) (U t x)| ≤ ε

/-- The entropy limit, the variation ceiling, and the rates refer to
the same representative of the limiting entropy. -/
structure LongEstimates (U : Flow) (S : ℝ → ℝ) (C E δ : ℝ) : Prop where
  limit : EntropyLimit U S
  ceiling : variation S ≤ variation (field U entropy 0) + E*δ^2
  rates : ∀ t > 0, RatesAt U S (C * (variation S + 1/t)) (C * (variation S + 1/t)^2) t
  constant : variation S = 0 → ConvergesToConstant U
  initial : variation (field U entropy 0) = 0 → ∀ t > 0,
    variation (field U velocity t) + variation (field U pressure t) ≤ 2*(C*E)*(δ^2+1/t)

variable {G : Gas} {base : State} {m : GasSolver G base}
  {U : Flow} {u : Profile} {R : Set ℝ} {L : LineInput G base}
  {δ C E r B : ℝ} {ch : ThermalChart G base}

/-- Uniform conclusions along a specified trajectory of the chosen
line solver, including the all-time global bound. -/
structure AsymptoticsOn (m : GasSolver G base) (u : Profile) (U : Flow) (r C E δ : ℝ) : Prop where
  global : GlobalBound G u U (C*δ)
  confined : ∀ t ≥ 0, ∀ x, U t x ∈ closedBall base r
  time : RightL1 U
  shocks : CompoundDecay m.F U
  decay : ShockDecay U
  entropy : ∃ S, LongEstimates U S C E δ

theorem AsymptoticsOn.long (h : AsymptoticsOn m u U r C E δ) : LongTime U C := by
  obtain ⟨S,v⟩ := h.entropy
  exact ⟨S,v.limit,h.decay,v.rates,v.constant⟩

theorem Prepared.positive_data (p : Prepared L m.F ch.d ch.A ch.H r B)
    (hr : r ≤ m.frozenBox.radius) :
    ∃ d C E : ℝ, 0 < d ∧ d ≤ L.smallRadius ∧ 0 < C ∧ 0 < E ∧
      ∀ δ, 0 < δ → δ ≤ d → ∀ u : Profile, Small base u δ →
        ∀ U R, MaximalFlow L u U R → AsymptoticsOn m u U r C E δ := by
  let v := p.q.p
  obtain ⟨η,Γ,d,he,he',hΓ,hd,sizes⟩ := exists_bootstrap_size v.hL v.hC v.he v.hr
  let C := max (v.C * (Γ + 2*v.L)) (longConstant v.C v.C v.η₀)
  have hC : 0 < C := (longConstant_pos v.hC v.hC v.he).trans_le (le_max_right _ _)
  refine ⟨min d v.d₀,C,entropyCeiling v.toParameters Γ,lt_min hd v.initial,
    (min_le_right _ _).trans p.q.line,hC,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro δ hp hδ u hu U R mx
  obtain ⟨hsmall,hdata⟩ := le_min_iff.mp hδ
  obtain ⟨build⟩ := p.construct ch.law hp hdata hu mx
  have chart := p.bounds ch.bounds
  have traj := build.trajectory chart hu
  have est := traj.estimates chart (p.q.initial (mem_closedBall_self v.initial.le)) hdata hu
  have scale := sizes δ hp hsmall
  have hg := est.global hp v.hL hΓ he he' scale
  have run := est.all_times hp v.hL hΓ he he' scale
  have ha := mul_pos hΓ hp
  have hk := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) v.hL.le) hp.le
  have long := (traj.long chart hg.1 ha hk scale.total run).weaken
    (show longConstant v.C v.C v.η₀ ≤ C from le_max_right _ _)
  have seg : SegmentFamily G U (m.F.W U) (m.F.K U) v.toParameters δ (Γ*δ) (2*v.L*δ) :=
    fun T ht => traj.finite _ _ _ ha hk scale.total ht (run T ht.le)
  have inside (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : U t x ∈ closedBall base r := by
    rw [← p.domain]
    exact traj.chart t ht (hg.1.2 t ht) x
  have bv := fun t ht => (hg.1.2 t ht).1
  have cont := traj.continuity bv
  have shocks := m.compound_jump_decay (fun t ht => bv _ ht.le)
    (fun t ht x => closedBall_subset_closedBall hr (inside t ht.le x))
    cont (seg.control ha.le run)
  obtain ⟨S,lim,jump,rates,constant⟩ := long
  have cap : Γ*δ ≤ 1 := (le_add_of_nonneg_right hk).trans
    (scale.total.trans (v.half.trans (by norm_num)))
  obtain ⟨bound,zero⟩ := entropy_ceiling cap run seg lim hC.le rates
  refine ⟨⟨hg.1,fun t ht => (hg.2 t ht).weaken (mul_le_mul_of_nonneg_right
    (le_max_left _ _) hp.le)⟩,inside,cont,shocks,jump,S,lim,bound,rates,constant,?_⟩
  exact fun h t ht => (zero h t ht).2.2

/-- A zero-size datum can be tested at every smaller positive scale on
the very same maximal graph. The conserved means then fix the state. -/
theorem AsymptoticsOn.zero {d : ℝ} (hd : 0 < d) (hc : 0 < C) (ep : 0 ≤ E)
    (chart : ChartBounds G (closedBall base r) B) (hr : 0 ≤ r)
    (hu : Small base u 0)
    (all : ∀ ε, 0 < ε → ε ≤ d → AsymptoticsOn m u U r C E ε) :
    AsymptoticsOn m u U r C E 0 := by
  have h := all d hd le_rfl
  have init : Small base (U 0) 0 := h.global.1.1.symm ▸ hu
  have eq (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : U t x = base := by
    apply dist_le_zero.mp
    apply le_of_forall_pos_le_add
    intro ε he
    let b := min d (ε / (B^2*C))
    have hB := chart.positive
    have pos : 0 < b := lt_min hd (div_pos he (by positivity))
    have q := all b pos (min_le_left _ _)
    have a := state_near chart (mem_closedBall_self hr) init (h.confined 0 le_rfl)
      ht (h.global.1.2 t ht) (h.confined t ht) (q.global.2 t ht) x
    rw [zero_add,← mul_assoc] at a
    rw [zero_add]
    exact a.trans ((le_div_iff₀' (by positivity : 0 < B^2*C)).mp (min_le_right _ _))
  have profile (t : ℝ) (ht : 0 ≤ t) : U t = fun _ => base := funext (eq t ht)
  refine ⟨⟨h.global.1,?_⟩,h.confined,h.time,h.shocks,h.decay,fun _ => PeriodicEuler.entropy base,?_⟩
  · intro t ht
    simp [profile t ht,VarLe,variation_const]
  constructor
  · refine ⟨periodBV_const _,fun ε he => ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [field,profile t ht,Pi.sub_def,VarLe,variation_const,he.le]
  · simp [variation,variation_const]
  · intro t ht
    have aux : ∀ f : State → ℝ, ∀ b : ℝ, 0 ≤ b → VarLe (field U f t) b :=
      fun f b hb => ⟨hb,by
        change eVariationOn (fun x => f (U t x)) _ ≤ _
        simp [profile t ht.le,variation_const]⟩
    have ha : 0 ≤ C * (variation (fun _ : ℝ => PeriodicEuler.entropy base) + 1/t) := by
      simp only [variation,variation_const,ENNReal.toReal_zero,zero_add]
      positivity
    exact ⟨aux _ _ ha,aux _ _ ha,by
      constructor
      · exact mul_nonneg hc.le (sq_nonneg _)
      · simp [field,profile t ht.le,Pi.sub_def,variation_const]⟩
  · intro _
    exact ⟨base,fun ε he => (eventually_ge_atTop (0:ℝ)).mono fun t ht x =>
      by rw [eq t ht x,dist_self]; exact he.le⟩
  · intro _ t ht
    have hz (f : State → ℝ) : variation (field U f t) = 0 := by
      change variation (fun x => f (U t x)) = 0
      simp [profile t ht.le,variation,variation_const]
    rw [hz,hz,zero_add]
    positivity

/-- Theorems 5.4 and 5.5 with the provenance of the trajectory
retained. The same line semigroup and solver work for all the data. -/
theorem periodic_long_trajectory (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (finite : FiniteConstruction gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ d C E : ℝ, 0 < d ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ := by
  obtain ⟨ch⟩ := gas.thermal_chart
  obtain ⟨r,hr,inside,B₀,_,family⟩ := finite.prepare slice (H := ch.H) ch.hd ch.bounds
  obtain ⟨p⟩ := family B₀ le_rfl
  obtain ⟨d,C,E,hd,le,hc,he,build⟩ := Prepared.positive_data (m := gas.solver)
    (ch := ch) p inside
  refine ⟨r,hr,inside,d,C,E,hd,hc,he,?_⟩
  intro δ hδ u hu
  obtain ⟨U,R,mx⟩ := (line.solver r hr).maximal hu (hδ.trans le)
  have result : AsymptoticsOn gas.solver u U r C E δ := by
    rcases hu.2.2.1.eq_or_lt with h | h
    · subst δ
      have chart := p.bounds ch.bounds
      rw [p.domain] at chart
      exact AsymptoticsOn.zero hd hc he.le chart hr.le hu
        (fun ε hp ht => build ε hp ht u (hu.mono hp.le) U R mx)
    exact build δ h hδ u hu U R mx
  have domain : R = Ici 0 := Set.ext fun t => ⟨mx.graph.nonneg,
    fun ht => (mx.domain _).mp (result.global.1.2 t ht).1⟩
  exact ⟨U,domain ▸ mx,result⟩

end PeriodicEuler
end
end
