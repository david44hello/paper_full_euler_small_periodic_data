-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.GasSolver
public import PeriodicEuler.GasExample

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace PeriodicEuler

/-! A two-state velocity pulse. We use the representative 1 for the upward
jump at the seam. Both this jump and the downward jump at 1/2 contribute
to the initial acoustic cluster at every density threshold.

* `RiemannSolver.OnProfile.pulse` gives a lower bound for any admissible solver.
* `Gas.Regular.pulse` applies it on the explicit solver ball.
* `GasSolver.pulse_exact` computes the cluster on a smaller neighborhood where
  the physical two-state identities hold. Its threshold is independent of B.
* `arbitrarily_small_pulses` specializes the result to the exponential gas. -/

/-- State on the first half period. Pressure and entropy stay fixed. -/
def pulseHigh (base : State) (δ : ℝ) : State := (velocity base + δ / 2, base.2)

/-- The parameter δ pays for both jumps in a full period. -/
def pulseProfile (base : State) (δ : ℝ) : Profile := fun x =>
  if Int.fract x < 1 / 2 then pulseHigh base δ else base

variable {G : Gas} {base : State} {δ : ℝ}

theorem pulseProfile_periodic (base : State) (δ : ℝ) :
    Function.Periodic (pulseProfile base δ) 1 := by
  intro x
  rw [pulseProfile, Int.fract_add_one]
  rfl

theorem pulseProfile_right (base : State) (δ x : ℝ) :
    ContinuousWithinAt (pulseProfile base δ) (Ici x) x := by
  have hx : x ∈ Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1 : ℝ) := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [ContinuousWithinAt]
  refine tendsto_const_nhds.congr' ?_
  by_cases h : x < (⌊x⌋ : ℝ) + 1 / 2
  · filter_upwards [Ico_mem_nhdsGE_of_mem hx, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with y hy hlt
    have h₁ : Int.fract x < 1/2 := by rw [Int.fract]; linarith
    have h₂ : Int.fract y < 1/2 := by rw [Int.fract, Int.floor_eq_iff.mpr hy]; linarith
    exact (ite_eq_left h₁).trans (ite_eq_left h₂).symm
  · filter_upwards [Ico_mem_nhdsGE_of_mem hx, self_mem_nhdsWithin] with y hy hxy
    have hle : x ≤ y := hxy
    have h₁ : ¬ Int.fract x < 1/2 := by rw [Int.fract]; linarith
    have h₂ : ¬ Int.fract y < 1/2 := by rw [Int.fract, Int.floor_eq_iff.mpr hy]; linarith
    exact (ite_eq_right h₁).trans (ite_eq_right h₂).symm

theorem pulseProfile_first {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1/2)) :
    pulseProfile base δ x = pulseHigh base δ := by
  rw [pulseProfile, Int.fract_eq_self.mpr ⟨hx.1, hx.2.trans (by norm_num)⟩, ite_eq_left hx.2]

theorem pulseProfile_second {x : ℝ} (hx : x ∈ Ico (1/2 : ℝ) 1) :
    pulseProfile base δ x = base := by
  rw [pulseProfile, Int.fract_eq_self.mpr ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans hx.1, hx.2⟩,
    ite_eq_right hx.1.not_gt]

theorem pulseProfile_zero (base : State) (δ : ℝ) :
    pulseProfile base δ 0 = pulseHigh base δ :=
  pulseProfile_first (by norm_num)

theorem pulseProfile_half (base : State) (δ : ℝ) :
    pulseProfile base δ (1/2) = base :=
  pulseProfile_second (by norm_num)

theorem pulseProfile_one (base : State) (δ : ℝ) :
    pulseProfile base δ 1 = pulseHigh base δ := by
  simpa only [zero_add, pulseProfile_zero] using pulseProfile_periodic base δ 0

theorem pulseProfile_left_half (base : State) (δ : ℝ) :
    Function.leftLim (pulseProfile base δ) (1/2) = pulseHigh base δ := by
  apply leftLim_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1/2)] with x hx
  exact (pulseProfile_first (mem_Ico_of_Ioo hx)).symm

theorem pulseProfile_left_one (base : State) (δ : ℝ) :
    Function.leftLim (pulseProfile base δ) 1 = base := by
  apply leftLim_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2 : ℝ) < 1)] with x hx
  exact (pulseProfile_second (mem_Ico_of_Ioo hx)).symm

private theorem variation_last_jump {X : Type*} [MetricSpace X] {a b : ℝ}
    (f : ℝ → X) (hab : a < b) (h : ∀ x ∈ Ico a b, f x = f a) :
    eVariationOn f (Icc a b) = edist (f a) (f b) := by
  let cut (x : ℝ) := if x < b then a else b
  have hm : Monotone cut := by
    intro x y hxy
    unfold cut
    split_ifs <;> linarith
  have maps : MapsTo cut (Icc a b) {a,b} := by
    intro x _
    unfold cut
    split <;> simp
  have he : EqOn f (f ∘ cut) (Icc a b) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · simp [cut]
    · simpa only [Function.comp_apply, cut, ite_eq_left hlt] using h x ⟨hx.1, hlt⟩
  refine le_antisymm ?_ (eVariationOn.edist_le _ (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le))
  rw [eVariationOn.congr he, ← eVariationOn.pair]
  exact eVariationOn.comp_le_of_monotoneOn f cut (hm.monotoneOn _) maps

/-- Each half is constant up to its right endpoint, where the full jump is counted. -/
theorem pulseProfile_variation_comp {X : Type*} [MetricSpace X] (g : State → X)
    (base : State) (δ : ℝ) :
    eVariationOn (g ∘ pulseProfile base δ) (Icc 0 1) =
      ENNReal.ofReal (2 * dist (g (pulseHigh base δ)) (g base)) := by
  let f := g ∘ pulseProfile base δ
  have hl : (0 : ℝ) < 1/2 := by norm_num
  have hr : (1/2 : ℝ) < 1 := by norm_num
  have split : eVariationOn f (Icc 0 (1/2)) + eVariationOn f (Icc (1/2) 1) =
      eVariationOn f (Icc 0 1) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hl.le hr.le (mem_univ (1/2))
  rw [← split, variation_last_jump f hl (fun x hx => congrArg g
    ((pulseProfile_first hx).trans (pulseProfile_zero base δ).symm)),
    variation_last_jump f hr (fun x hx => congrArg g
    ((pulseProfile_second hx).trans (pulseProfile_half base δ).symm))]
  simp only [f, Function.comp_apply, pulseProfile_zero, pulseProfile_half, pulseProfile_one,
    edist_dist]
  rw [dist_comm (g base), two_mul, ENNReal.ofReal_add dist_nonneg dist_nonneg]

theorem pulseHigh_dist (base : State) (hδ : 0 ≤ δ) :
    dist (pulseHigh base δ) base = δ/2 := by
  simp [pulseHigh, velocity, Prod.dist_eq, abs_of_nonneg hδ]
  positivity

theorem pulseProfile_variation (base : State) (hδ : 0 ≤ δ) :
    eVariationOn (pulseProfile base δ) (Icc 0 1) = ENNReal.ofReal δ := by
  change eVariationOn (id ∘ pulseProfile base δ) _ = _
  rw [pulseProfile_variation_comp, id_eq, id_eq, pulseHigh_dist base hδ,
    mul_div_cancel₀ δ (by norm_num : (2:ℝ) ≠ 0)]

theorem pulseProfile_dist (base : State) (hδ : 0 ≤ δ) (x : ℝ) :
    dist (pulseProfile base δ x) base ≤ δ/2 := by
  unfold pulseProfile
  split
  · exact (pulseHigh_dist base hδ).le
  · rw [dist_self]
    positivity

theorem pulseProfile_max_dist (base : State) (hδ : 0 ≤ δ) :
    IsGreatest (range fun x => dist (pulseProfile base δ x) base) (δ/2) := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · simp only [pulseProfile_zero, pulseHigh_dist base hδ]
  · rintro _ ⟨x,rfl⟩
    exact pulseProfile_dist base hδ x

theorem pulseProfile_small (base : State) (hδ : 0 ≤ δ) :
    Small base (pulseProfile base δ) δ := by
  have hv := pulseProfile_variation base hδ
  exact ⟨⟨pulseProfile_periodic base δ, pulseProfile_right base δ,
    hv.trans_ne ENNReal.ofReal_ne_top⟩, fun x => (pulseProfile_dist base hδ x).trans
      (half_le_self hδ), hδ, hv.le⟩

theorem pulseProfile_nonconstant (base : State) (hδ : 0 < δ) :
    pulseProfile base δ 0 ≠ pulseProfile base δ (1/2) := by
  rw [pulseProfile_zero, pulseProfile_half, ← dist_pos, pulseHigh_dist base hδ.le]
  exact half_pos hδ

theorem pulseProfile_velocity (base : State) (hδ : 0 ≤ δ) :
    variation (velocity ∘ pulseProfile base δ) = δ := by
  have h : dist (velocity (pulseHigh base δ)) (velocity base) = δ / 2 := by
    simp [pulseHigh, velocity, abs_of_nonneg hδ]
  rw [variation, pulseProfile_variation_comp, h, mul_div_cancel₀ δ (by norm_num : (2:ℝ) ≠ 0),
    ENNReal.toReal_ofReal hδ]

theorem pulseProfile_pressure (base : State) (δ x : ℝ) :
    pressure (pulseProfile base δ x) = pressure base := by
  unfold pulseProfile
  split <;> rfl

theorem pulseProfile_entropy (base : State) (δ x : ℝ) :
    entropy (pulseProfile base δ x) = entropy base := by
  unfold pulseProfile
  split <;> rfl

/-- A finite collection of velocity jumps forces concentration of the two
families together. The factor four allows an equal split at every jump. -/
theorem Acoustic.Slice.velocity_cubes_le_clusters {u : Profile} (S : Acoustic.Slice u)
    (A : Finset Circle) (B : ℝ) :
    ∑ q ∈ A, |S.β q + S.α q| ^ 3 / 4 ≤ S.waves.clusters B := by
  have hw := StripHistory.atom_cubes S.μw A B
  have hz := StripHistory.atom_cubes S.μz A B
  simp only [S.μw_singleton, S.μz_singleton] at hw hz
  refine le_trans ?_ (add_le_add hw hz)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (S.β q) (S.α q)) 3
  linarith only [h, mul_nonneg (sq_nonneg (|S.β q| - |S.α q|))
    (add_nonneg (abs_nonneg (S.β q)) (abs_nonneg (S.α q)))]

private theorem pulse_sites_ne : ((1/2 : ℝ) : Circle) ≠ ((1 : ℝ) : Circle) := by
  intro he
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (show (1/2 : ℝ) ∈ Ioc 0 (0 + 1) by norm_num)
    (show (1 : ℝ) ∈ Ioc 0 (0 + 1) by norm_num)).mp he
  norm_num at eq

/-- The two singleton arcs give a positive lower bound independent of B. -/
theorem pulseProfile_clusters (hδ : 0 ≤ δ) (S : Acoustic.Slice (pulseProfile base δ))
    (B : ℝ) : δ ^ 3 / 16 ≤ S.waves.clusters B := by
  classical
  refine le_trans ?_ (S.velocity_cubes_le_clusters {((1/2 : ℝ) : Circle), ((1 : ℝ) : Circle)} B)
  rw [Finset.sum_insert (by simpa using pulse_sites_ne), Finset.sum_singleton,
    S.balance (1/2) (by norm_num), S.balance 1 (by norm_num),
    pulseProfile_half, pulseProfile_left_half, pulseProfile_one, pulseProfile_left_one]
  have h : velocity (pulseHigh base δ) = velocity base + δ/2 := rfl
  rw [h, add_sub_cancel_left, sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ/2)]
  exact le_of_eq (by ring)

variable {R : RiemannSolver} {b D : ℝ}

/-- The actual measurements use the certified slice, including at time zero. -/
theorem RiemannSolver.OnProfile.pulse (h : R.OnProfile (pulseProfile base δ) b D)
    (hδ : 0 < δ) :
    δ ≤ (R.measurements (pulseProfile base δ)).1.total ∧
    ∀ B : ℝ, δ ^ 3 / 16 ≤ (R.measurements (pulseProfile base δ)).1.clusters B ∧
      0 < (R.measurements (pulseProfile base δ)).1.clusters B := by
  rw [h.measurements_eq]
  constructor
  · exact (pulseProfile_velocity base hδ.le).symm.le.trans h.acoustic.velocity_varLe.real
  · intro B
    have bound := pulseProfile_clusters hδ.le h.acoustic B
    exact ⟨bound, lt_of_lt_of_le (by positivity) bound⟩

/-- The initial result holds on any flow with the prescribed trace at zero. -/
theorem RiemannSolver.OnProfile.pulse_initial (h : R.OnProfile (pulseProfile base δ) b D)
    (hδ : 0 < δ) {U : Flow} (init : U 0 = pulseProfile base δ) :
    δ ≤ soundMass (R.W U) 0 ∧
    ∀ B : ℝ, δ ^ 3 / 16 ≤ clusterSize (R.W U) B 0 ∧ 0 < clusterSize (R.W U) B 0 := by
  simp only [soundMass, clusterSize, RiemannSolver.W, init]
  exact h.pulse hδ

theorem GasSolver.pulse_onProfile (m : GasSolver G base) (hδ : 0 ≤ δ)
    (hr : δ / 2 ≤ m.radius) : m.F.OnProfile (pulseProfile base δ) m.B m.D :=
  m.estimates.solver.onProfile m.estimates.nonneg (pulseProfile_small base hδ).1
    (fun x => mem_closedBall.mpr ((pulseProfile_dist base hδ x).trans hr))

/-- With equal pressures, slope separation rules out cancellation between the
two velocity increments. This holds for all trace pairs in the solver ball. -/
private theorem pulse_no_cancellation (m : GasSolver G base) {l r : State}
    (hl : l ∈ closedBall base m.radius) (hr : r ∈ closedBall base m.radius)
    (hp : pressure r = pressure l) :
    |m.F.β l r| + |m.F.α l r| ≤ |velocity r - velocity l| := by
  obtain ⟨a,b,ha,hb,sep,eq⟩ := m.box.separated l (closedBall_subset_closedBall m.inside hl)
    r (closedBall_subset_closedBall m.inside hr)
  have pos : 0 < a + b := by
    refine (add_nonneg ha hb).lt_of_ne ?_
    intro e
    rw [← e, mul_zero] at sep
    norm_num at sep
  have sum : m.F.β l r + m.F.α l r = velocity r - velocity l := sub_add_sub_cancel _ _ _
  rw [hp, sub_self] at eq
  have hw : (a+b) * m.F.β l r = a * (velocity r - velocity l) := by
    rw [← sum]
    linarith only [eq]
  have hz : (a+b) * m.F.α l r = b * (velocity r - velocity l) := by
    rw [← sum]
    linarith only [eq]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add, ← abs_of_pos pos, ← abs_mul, ← abs_mul, hw, hz,
    abs_mul, abs_mul, abs_of_pos pos, abs_of_nonneg ha, abs_of_nonneg hb, add_mul]

/-- With constant pressure the diffuse pressure measure vanishes. -/
private theorem pulse_diffuse_pressure (h : R.OnProfile (pulseProfile base δ) b D) :
    (Acoustic.diffuse (Acoustic.dp h.bv)).totalVariation = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff (measure_ne_top _ _),
    Acoustic.diffuse_mass, diffuseMass]
  refine le_antisymm ((measureReal_mono (subset_univ _)).trans ?_) measureReal_nonneg
  rw [Acoustic.dp, Acoustic.derivative_mass, variation, pulseProfile_variation_comp]
  simp [pulseHigh, pressure]

/-- The total initial sound is exactly the full velocity variation. -/
theorem GasSolver.pulse_total (m : GasSolver G base) (hδ : 0 ≤ δ) (hr : δ / 2 ≤ m.radius) :
    (m.F.measurements (pulseProfile base δ)).1.total = δ := by
  have h := m.pulse_onProfile hδ hr
  rw [h.measurements_eq]
  refine le_antisymm ?_ ((pulseProfile_velocity base hδ).symm.le.trans h.acoustic.velocity_varLe.real)
  have p : variation (pressure ∘ pulseProfile base δ) = 0 := by
    simp [variation, Function.comp_def, pulseProfile_pressure, variation_const]
  have ub := h.acoustic.total_le_variation (J := 1) le_rfl
  rw [pulseProfile_velocity base hδ, p, add_zero, one_mul] at ub
  apply ub
  · rw [show h.acoustic.bv = h.bv from rfl, pulse_diffuse_pressure h]
    simp
  · intro x hx
    let u := pulseProfile base δ
    have inside (y) : u y ∈ closedBall base m.radius :=
      mem_closedBall.mpr ((pulseProfile_dist base hδ y).trans hr)
    have hp : pressure (Function.leftLim u x) = pressure base := by
      have hc : Continuous pressure := continuous_fst.comp continuous_snd
      exact tendsto_nhds_unique ((hc.tendsto _).comp (Acoustic.tendsto_left h.bv x))
        (tendsto_const_nhds.congr' (Eventually.of_forall fun y =>
          (pulseProfile_pressure base δ y).symm))
    have eq : pressure (u x) = pressure (Function.leftLim u x) :=
      (pulseProfile_pressure base δ x).trans hp.symm
    change |RiemannSolver.jump u m.F.β x| + |RiemannSolver.jump u m.F.α x| ≤
      1 * (|velocity (u x) - velocity (Function.leftLim u x)| +
        |pressure (u x) - pressure (Function.leftLim u x)|)
    rw [RiemannSolver.jump_coe hx, RiemannSolver.jump_coe hx, eq, sub_self, abs_zero,
      add_zero, one_mul]
    exact pulse_no_cancellation m (SolverEstimates.traces isClosed_closedBall h.bv inside x)
      (inside x) eq

/-- The explicit solver radius suffices for the lower bound. -/
theorem Gas.Regular.pulse (gas : G.Regular base) (hδ : 0 < δ) (hr : δ / 2 ≤ gas.solver.radius) :
    Small base (pulseProfile base δ) δ ∧
    gas.solver.F.OnProfile (pulseProfile base δ) gas.solver.B gas.solver.D ∧
    (gas.solver.F.measurements (pulseProfile base δ)).1.total = δ ∧
    ∀ B : ℝ, δ ^ 3 / 16 ≤ (gas.solver.F.measurements (pulseProfile base δ)).1.clusters B ∧
      0 < (gas.solver.F.measurements (pulseProfile base δ)).1.clusters B := by
  have h := gas.solver.pulse_onProfile hδ.le hr
  exact ⟨pulseProfile_small base hδ.le, h, gas.solver.pulse_total hδ.le hr, (h.pulse hδ).2⟩

namespace GasSolver
open PhysicalTimes EntropyProduction

private theorem high_tendsto (base : State) :
    Tendsto (pulseHigh base) (𝓝 0) (𝓝 base) := by
  have hc : Continuous (pulseHigh base) := by unfold pulseHigh; fun_prop
  simpa [pulseHigh, velocity] using hc.tendsto 0

/-- At the seam both waves are expansive. Their pressure integrals have
opposite orientations with identical endpoints and entropy. -/
theorem pulse_up (m : GasSolver G base) :
    ∀ᶠ δ : ℝ in 𝓝 0, 0 < δ →
      m.F.α base (pulseHigh base δ) = δ/4 ∧ m.F.β base (pulseHigh base δ) = δ/4 ∧
      m.F.k base (pulseHigh base δ) = 0 := by
  have ht := high_tendsto base
  have hc : Tendsto (fun _ : ℝ => base) (𝓝 0) (𝓝 base) := tendsto_const_nhds
  have pair := hc.prodMk_nhds ht
  have hb : Tendsto (fun δ => m.F.β base (pulseHigh base δ)) (𝓝 0) (𝓝 0) :=
    m.solves.small.comp pair
  have ha : Tendsto (fun δ => m.F.α base (pulseHigh base δ)) (𝓝 0) (𝓝 0) := by
    have hd := ((continuous_fst.tendsto _).comp ht).sub hb
    simpa [Function.comp_def, RiemannSolver.β, RiemannSolver.α, velocity] using
      hd.sub_const (velocity base)
  filter_upwards [ht.eventually (closedBall_mem_nhds base m.positive),
    pair.eventually m.solves.pressure_jump, (ha.prodMk_nhds hc).eventually m.rare,
    (hb.prodMk_nhds ht).eventually m.rare] with δ inside dp z w
  intro hδ
  let r := pulseHigh base δ
  have atBase := mem_closedBall_self (x := base) m.positive.le
  have h := pulse_no_cancellation m atBase inside rfl
  have sum : m.F.β base r + m.F.α base r = velocity r - velocity base := sub_add_sub_cancel _ _ _
  have diff : velocity r - velocity base = δ/2 := add_sub_cancel_left _ _
  rw [diff] at sum
  rw [diff, abs_of_pos (half_pos hδ)] at h
  have nz : 0 ≤ m.F.α base r := by
    linarith only [h, sum, neg_le_abs (m.F.α base r), le_abs_self (m.F.β base r)]
  have nw : 0 ≤ m.F.β base r := by
    linarith only [h, sum, neg_le_abs (m.F.β base r), le_abs_self (m.F.α base r)]
  have iz := (z nz).1
  have iw := (w nw).2
  change pressure r - pressure base = m.curves.z.dp (m.F.α base r, base) +
    m.curves.w.dp (m.F.β base r, r) at dp
  have eq : pressure base + m.curves.z.dp (m.F.α base r, base) =
      pressure r - m.curves.w.dp (m.F.β base r, r) := by linarith only [dp]
  rw [eq, intervalIntegral.integral_symm] at iz
  have same : m.F.α base r = m.F.β base r := neg_inj.mp (iz.symm.trans (congrArg Neg.neg iw))
  change m.F.α base r = _ ∧ m.F.β base r = _ ∧ m.F.k base r = 0
  refine ⟨by linarith only [sum,same], by linarith only [sum,same], ?_⟩
  have hs := m.estimates.solver.z _ atBase _ inside
  have ht' := m.estimates.solver.w _ atBase _ inside
  exact sub_eq_zero.mpr ((sub_eq_zero.mp (ht'.rare nw)).symm.trans (sub_eq_zero.mp (hs.rare nz)).symm)

/-- Reflection about the intermediate velocity interchanges the two shocks. -/
private theorem reflect_drop {v : State} {s : ℝ}
    (hv : velocity v = velocity base + δ/4) (rh : RankineHugoniot G (pulseHigh base δ) v s) :
    RankineHugoniot G v base (-s) := by
  have hm := rh.mass
  have hp := rh.momentum
  have he := rh.energy
  have high : velocity (pulseHigh base δ) = velocity base + δ/2 := rfl
  have ve : G.volumeAt (pulseHigh base δ) = G.volumeAt base := rfl
  have pe : pressure (pulseHigh base δ) = pressure base := rfl
  have se : entropy (pulseHigh base δ) = entropy base := rfl
  constructor
  · rw [high, hv, ve] at hm
    rw [hv]
    linear_combination hm
  · rw [high, hv, pe] at hp
    rw [hv]
    linear_combination -hp
  · simp only [Gas.energyAt, high, hv, ve, pe, se] at he hp ⊢
    linear_combination he - 2 * (velocity base + δ/4) * hp

private theorem z_tendsto (m : GasSolver G base) :
    Tendsto (zEnd m.curves) (𝓝 (0,base)) (𝓝 base) := by
  have hc : ContinuousAt (fun q : ℝ × State => Interaction.shock q.1) (0,base) := by
    unfold Interaction.shock
    fun_prop
  have hu := (continuousAt_snd (p := ((0:ℝ),base))).fst
  have hp := (continuousAt_snd (p := ((0:ℝ),base))).snd.fst
  have hs := (continuousAt_snd (p := ((0:ℝ),base))).snd.snd
  have hz : ContinuousAt (zEnd m.curves) (0,base) :=
    (hu.add continuousAt_fst).prodMk ((hp.add m.curves.z.smooth.continuousAt).prodMk
      (hs.add ((hc.pow 3).mul m.curves.z.cont)))
  have ez : zEnd m.curves (0,base) = base := by
    simp [zEnd, m.curves.z.zero.self_of_nhds, velocity, pressure, entropy]
  simpa only [ez] using hz.tendsto

/-- At the midpoint the two equal shocks meet in the same state. The
reflected Rankine–Hugoniot jump gives the backward curve, and uniqueness
of the small pressure root identifies this pair with the selected solver. -/
theorem pulse_down (m : GasSolver G base) :
    ∀ᶠ δ : ℝ in 𝓝 0, 0 < δ →
      m.F.α (pulseHigh base δ) base = -(δ/4) ∧ m.F.β (pulseHigh base δ) base = -(δ/4) ∧
      m.F.k (pulseHigh base δ) base = 0 := by
  have gas := m.estimates.regular _ (mem_closedBall_self m.positive.le)
  obtain ⟨f, _, _, _, uniq⟩ := m.curves.implicit_beta gas
  have ht := high_tendsto base
  have hc : Tendsto (fun _ : ℝ => base) (𝓝 0) (𝓝 base) := tendsto_const_nhds
  have pair := ht.prodMk_nhds hc
  have hs : Tendsto (fun δ : ℝ => -(δ/4)) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (hi.div_const 4).neg
  have hz := hs.prodMk_nhds ht
  have mid := (m.z_tendsto.comp hz).prodMk_nhds hc
  filter_upwards [pair.eventually m.solves.pressure_jump, pair.eventually m.solves.z_jump,
    pair.eventually m.solves.w_jump, (pair.prodMk_nhds (m.solves.small.comp pair)).eventually uniq,
    (pair.prodMk_nhds hs).eventually uniq, hz.eventually m.hugoniot.z,
    mid.eventually (m.hugoniot.exhaust gas)] with δ dp dz dw root test shock exhaust
  intro hδ
  let l := pulseHigh base δ
  let σ := -(δ/4)
  let v := zEnd m.curves (σ,l)
  have neg : σ < 0 := neg_lt_zero.mpr (by positivity)
  have vl : velocity l = velocity base + δ/2 := rfl
  have vv : velocity v = velocity base + δ/4 := by
    change velocity l + σ = _
    rw [vl]
    unfold σ
    ring
  obtain ⟨s, hneg, jump⟩ := shock neg
  have jump' : RankineHugoniot G v base (-s) := reflect_drop vv jump
  have diff : velocity base - velocity v = σ := by rw [vv]; unfold σ; ring
  have hv : v = wStart m.curves (σ,base) := by
    have ex := exhaust (-s) jump' (sub_neg.mp (diff.trans_lt neg))
    have e : v = wStart m.curves (velocity base - velocity v, base) :=
      (ex.resolve_left (fun h => (neg_pos.mpr hneg).asymm h.1)).2
    rwa [diff] at e
  have pres := congrArg pressure hv
  have ent := congrArg entropy hv
  change pressure l + m.curves.z.dp (σ,l) = pressure base - m.curves.w.dp (σ,base) at pres
  change entropy l + m.curves.z.ds σ l = entropy base - m.curves.w.ds σ base at ent
  have aux : velocity base - σ - velocity l = σ := by rw [vl]; unfold σ; ring
  have res : m.curves.residual ((l,base), σ) = 0 := by
    rw [LocalProfile.Curves.residual, aux]
    linarith only [pres]
  have sol : f (l,base) = m.F.β l base := root.mp (by
    change m.curves.residual ((l,base), m.F.β l base) = 0
    rw [LocalProfile.Curves.residual, RiemannSolver.β, sub_sub_cancel]
    exact sub_eq_zero.mpr dp.symm)
  have hw : m.F.β l base = σ := sol.symm.trans (test.mp res)
  have sum : m.F.β l base + m.F.α l base = velocity base - velocity l := sub_add_sub_cancel _ _ _
  have ha : m.F.α l base = σ := by linarith only [sum, hw, aux]
  refine ⟨ha, hw, ?_⟩
  change m.F.sz l base = m.curves.z.ds (m.F.α l base) l at dz
  change m.F.sw l base = m.curves.w.ds (m.F.β l base) base at dw
  rw [ha] at dz
  rw [hw] at dw
  change m.F.k l base = 0
  unfold RiemannSolver.k
  unfold RiemannSolver.sz at dz
  unfold RiemannSolver.sw at dw
  linarith only [ent, dz, dw]

/-- Constant entropy and zero signed contact strength at every trace pair
give zero total contact mass, including its diffuse part. -/
private theorem pulse_contact_zero (h : R.OnProfile (pulseProfile base δ) b D)
    (k : ∀ l ∈ ({base, pulseHigh base δ} : Set State), ∀ r ∈ ({base, pulseHigh base δ} : Set State),
      R.k l r = 0) : h.K = 0 := by
  have inside (x : ℝ) : pulseProfile base δ x ∈ ({base, pulseHigh base δ} : Set State) := by
    unfold pulseProfile
    split <;> simp
  have atom (q : Circle) : h.μc {q} = 0 := by
    rw [h.μc_singleton, RiemannSolver.jump]
    exact k _ (SolverEstimates.traces (isClosed_singleton.insert _) h.bv inside _) _ (inside _)
  have empty : atomSites h.μc = ∅ := by
    ext q
    simp [atomSites, atom]
  have diffuse := h.diffuseMass_eq
  rw [diffuseMass, diffuseMass, empty, compl_empty] at diffuse
  rw [RiemannSolver.OnProfile.K, ← diffuse]
  refine le_antisymm ((measureReal_mono (subset_univ _)).trans ?_) measureReal_nonneg
  rw [PeriodBV.circleDerivative_mass]
  simp [variation, Function.comp_def, pulseProfile_entropy, variation_const]

theorem pulse_contact (m : GasSolver G base) :
    ∀ᶠ δ : ℝ in 𝓝 0, 0 < δ → (m.F.measurements (pulseProfile base δ)).2 = 0 := by
  have gas := m.estimates.regular _ (mem_closedBall_self m.positive.le)
  have diag := m.solves.diagonal gas
  filter_upwards [m.pulse_up, m.pulse_down, (high_tendsto base).eventually diag,
    gt_mem_nhds m.positive] with δ up down hi hr
  intro hδ
  have h := m.pulse_onProfile hδ.le ((half_le_self hδ.le).trans hr.le)
  rw [h.measurements_eq]
  apply pulse_contact_zero h
  simp only [mem_insert_iff, mem_singleton_iff]
  rintro l (rfl | rfl) r (rfl | rfl)
  · exact diag.self_of_nhds.2.2.2.2
  · exact (up hδ).2.2
  · exact (down hδ).2.2
  · exact hi.2.2.2.2

/-! Exact concentration for two atoms a half period apart. -/

private theorem half_le_length {j : Arc}
    (h₁ : ((1/2 : ℝ) : Circle) ∈ j.carrier) (h₂ : ((1 : ℝ) : Circle) ∈ j.carrier) :
    1/2 ≤ j.length := by
  obtain ⟨x,hx,ex⟩ := h₁
  obtain ⟨y,hy,ey⟩ := h₂
  dsimp only at ex ey
  have he : ((x-y : ℝ) : Circle) = ((1/2 - 1 : ℝ) : Circle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, ex, ey]
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨k,hk⟩ := he
  rw [zsmul_eq_mul, mul_one] at hk
  have sub : j.lift ⊆ Icc (x-1) (x+1) := by
    intro z hz
    constructor <;> linarith only [j.short x hx z hz, j.short z hz x hx]
  have span {a b : ℝ} (ha : a ∈ j.lift) (hb : b ∈ j.lift) (hab : 1/2 ≤ b-a) :
      1/2 ≤ j.length := by
    have le : a ≤ b := by linarith
    refine hab.trans ?_
    rw [← Real.volume_real_Icc_of_le le]
    exact measureReal_mono (j.connected.out ha hb) (measure_ne_top_of_subset sub (by finiteness))
  rcases le_or_gt k 0 with h | h
  · have e : (k : ℝ) ≤ 0 := by exact_mod_cast h
    exact span hx hy (by linarith only [hk, e])
  · have e : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact span hy hx (by linarith only [hk, e])

private theorem pulse_pair_mass (μ : SignedMeasure Circle)
    (h₁ : μ {((1/2 : ℝ) : Circle)} = -(δ/4)) (h₂ : μ {((1 : ℝ) : Circle)} = δ/4)
    {s : Set Circle} (hs : ((1/2 : ℝ) : Circle) ∈ s) (ht : ((1 : ℝ) : Circle) ∈ s) :
    δ/2 ≤ μ.totalVariation.real s := by
  have h := (measureReal_mono (μ := μ.totalVariation) (union_subset
    (singleton_subset_iff.mpr hs) (singleton_subset_iff.mpr ht)))
  rw [measureReal_union (disjoint_singleton.mpr pulse_sites_ne) (.singleton _)] at h
  have hl := μ.norm_le_totalVariation {((1/2 : ℝ) : Circle)}
  have hr := μ.norm_le_totalVariation {((1 : ℝ) : Circle)}
  rw [Real.norm_eq_abs, h₁, abs_neg] at hl
  rw [Real.norm_eq_abs, h₂] at hr
  linarith only [h, hl, hr, le_abs_self (δ/4)]

private theorem pulse_dense_amount {μ : SignedMeasure Circle} (hδ : 0 < δ)
    (h₁ : μ {((1/2 : ℝ) : Circle)} = -(δ/4)) (h₂ : μ {((1 : ℝ) : Circle)} = δ/4)
    (mass : μ.totalVariation.real univ = δ/2) {B : ℝ} (hB : δ < B)
    {j : Arc} (dense : B * j.length ≤ WaveMass.amount (Acoustic.mass μ) j) :
    WaveMass.amount (Acoustic.mass μ) j ≤ δ/4 := by
  change B * j.length ≤ μ.totalVariation.real j.carrier at dense
  have len : j.length < 1/2 := by
    have le := dense.trans ((measureReal_mono (subset_univ _)).trans_eq mass)
    by_contra! h
    linarith only [le, mul_le_mul_of_nonneg_left h (hδ.trans hB).le, hB]
  have miss : ∃ q ∉ j.carrier, |μ {q}| = δ/4 := by
    by_cases h : ((1/2 : ℝ) : Circle) ∈ j.carrier
    · exact ⟨_, fun ht => len.not_ge (half_le_length h ht), by
        rw [h₂, abs_of_pos (by positivity : 0 < δ/4)]⟩
    · exact ⟨_, h, by rw [h₁, abs_neg, abs_of_pos (by positivity : 0 < δ/4)]⟩
  obtain ⟨q,hq,eq⟩ := miss
  have le := measureReal_mono (μ := μ.totalVariation) (subset_univ (j.carrier ∪ {q}))
  rw [measureReal_union (disjoint_singleton_right.mpr hq) (.singleton _), mass] at le
  have ha := μ.norm_le_totalVariation {q}
  rw [Real.norm_eq_abs, eq] at ha
  change μ.totalVariation.real j.carrier ≤ _
  linarith only [ha, le]

private theorem pulse_concentration {μ : SignedMeasure Circle} (hδ : 0 < δ)
    (h₁ : μ {((1/2 : ℝ) : Circle)} = -(δ/4)) (h₂ : μ {((1 : ℝ) : Circle)} = δ/4)
    (mass : μ.totalVariation.real univ = δ/2) (B : ℝ) :
    concentration (Acoustic.mass μ) B = if δ < B then δ^3 / 32 else (δ/2)^3 := by
  classical
  let M := Acoustic.mass μ
  have size : WaveMass.size M = δ/2 := mass
  split
  · rename_i hB
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, ∅, by simp⟩ ?_
      rintro _ ⟨s,hs,hd,rfl⟩
      calc
        _ ≤ ∑ j ∈ s, (δ/4)^2 * WaveMass.amount M j := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg
            (pulse_dense_amount hδ h₁ h₂ mass hB (hd j hj)) 2) measureReal_nonneg
        _ ≤ (δ/4)^2 * WaveMass.size M := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ShortLink.sum_amount M s hs) (sq_nonneg _)
        _ = _ := by rw [size]; ring
    · refine le_trans ?_ (StripHistory.atom_cubes μ
        {((1/2 : ℝ) : Circle), ((1 : ℝ) : Circle)} B)
      rw [Finset.sum_insert (by simpa using pulse_sites_ne), Finset.sum_singleton,
        h₁, h₂, abs_neg, abs_of_pos (by positivity : 0 < δ/4)]
      exact le_of_eq (by ring)
  · rename_i hB
    let j := closedArc (1/2) 1 (by norm_num)
    have amount : WaveMass.amount M j = δ/2 :=
      le_antisymm ((measureReal_mono (subset_univ _)).trans_eq mass)
        (pulse_pair_mass μ h₁ h₂ ⟨1/2, by change (1/2 : ℝ) ∈ Icc (1/2) 1; norm_num, rfl⟩
          ⟨1, by change (1 : ℝ) ∈ Icc (1/2) 1; norm_num, rfl⟩)
    have len : j.length = 1/2 := by
      change volume.real (Icc (1/2 : ℝ) 1) = 1/2
      rw [Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    have dense : B * j.length ≤ WaveMass.amount M j := by rw [len, amount]; linarith
    refine le_antisymm ((concentration_bounds M B).2.trans_eq (by rw [size])) ?_
    simpa only [Finset.sum_singleton, amount] using!
      sum_cubes_le_cubeConcentration (I := Arc.carrier) (s := {j})
        (d := Arc.length) (x := WaveMass.amount M) (B := B)
        (fun _ => measureReal_nonneg) (ShortLink.sum_amount M) (by simp) (by simpa)

/-- For all sufficiently small positive pulses each family carries half of
the sound. Some arc containing both sites qualifies exactly when B ≤ δ. -/
theorem pulse_families (m : GasSolver G base) :
    ∀ᶠ δ : ℝ in 𝓝 0, 0 < δ →
      let W := (m.F.measurements (pulseProfile base δ)).1
      ∀ μ ∈ ({W.w, W.z} : Set WaveMass), WaveMass.size μ = δ/2 ∧
        ∀ B, concentration μ B = if δ < B then δ^3 / 32 else (δ/2)^3 := by
  filter_upwards [m.pulse_up, m.pulse_down, gt_mem_nhds m.positive] with δ up down hr
  intro hδ
  have hrad := (half_le_self hδ.le).trans hr.le
  have h := m.pulse_onProfile hδ.le hrad
  have sum := m.pulse_total hδ.le hrad
  rw [h.measurements_eq] at sum ⊢
  have w₁ : h.acoustic.μw {((1/2 : ℝ) : Circle)} = -(δ/4) := by
    rw [h.μw_singleton, RiemannSolver.jump_coe (by norm_num : (1/2 : ℝ) ∈ Ioc 0 1),
      pulseProfile_left_half, pulseProfile_half]
    exact (down hδ).2.1
  have w₂ : h.acoustic.μw {((1 : ℝ) : Circle)} = δ/4 := by
    rw [h.μw_singleton, RiemannSolver.jump_coe (by norm_num : (1 : ℝ) ∈ Ioc 0 1),
      pulseProfile_left_one, pulseProfile_one]
    exact (up hδ).2.1
  have z₁ : h.acoustic.μz {((1/2 : ℝ) : Circle)} = -(δ/4) := by
    rw [h.μz_singleton, RiemannSolver.jump_coe (by norm_num : (1/2 : ℝ) ∈ Ioc 0 1),
      pulseProfile_left_half, pulseProfile_half]
    exact (down hδ).1
  have z₂ : h.acoustic.μz {((1 : ℝ) : Circle)} = δ/4 := by
    rw [h.μz_singleton, RiemannSolver.jump_coe (by norm_num : (1 : ℝ) ∈ Ioc 0 1),
      pulseProfile_left_one, pulseProfile_one]
    exact (up hδ).1
  have w := pulse_pair_mass _ w₁ w₂ (mem_univ _) (mem_univ _)
  have z := pulse_pair_mass _ z₁ z₂ (mem_univ _) (mem_univ _)
  change h.acoustic.μw.totalVariation.real univ + h.acoustic.μz.totalVariation.real univ = δ at sum
  have hw : h.acoustic.μw.totalVariation.real univ = δ/2 := by linarith only [sum,w,z]
  have hz : h.acoustic.μz.totalVariation.real univ = δ/2 := by linarith only [sum,w,z]
  intro W μ hμ
  simp only [mem_insert_iff, mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl
  · exact ⟨hw, pulse_concentration hδ w₁ w₂ hw⟩
  · exact ⟨hz, pulse_concentration hδ z₁ z₂ hz⟩

/-- One positive data threshold for all cluster thresholds, including
those below one. The two singleton arcs give equality when B > δ. -/
theorem pulse_exact (m : GasSolver G base) :
    ∃ d > 0, d < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      Small base (pulseProfile base δ) δ ∧
      m.F.OnProfile (pulseProfile base δ) m.B m.D ∧
      (m.F.measurements (pulseProfile base δ)).1.total = δ ∧
      (m.F.measurements (pulseProfile base δ)).2 = 0 ∧
      ∀ B : ℝ, (m.F.measurements (pulseProfile base δ)).1.clusters B =
        (if δ < B then δ^3 / 16 else δ^3 / 4) ∧
        0 < (m.F.measurements (pulseProfile base δ)).1.clusters B := by
  obtain ⟨d, hd, fit⟩ := nhds_basis_closedBall.eventually_iff.mp
    (m.pulse_families.and m.pulse_contact)
  refine ⟨min d (min m.radius (1/2)), lt_min hd (lt_min m.positive (by norm_num)), ?_, ?_⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  intro δ hδ size
  have hr := (half_le_self hδ.le).trans (le_min_iff.mp (le_min_iff.mp size).2).1
  have h := m.pulse_onProfile hδ.le hr
  obtain ⟨families, contact⟩ := fit (show δ ∈ closedBall (0 : ℝ) d by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact (le_min_iff.mp size).1)
  refine ⟨pulseProfile_small base hδ.le, h, m.pulse_total hδ.le hr, contact hδ, fun B =>
    ⟨?_, ((h.pulse hδ).2 B).2⟩⟩
  let W := (m.F.measurements (pulseProfile base δ)).1
  rw [Waves.clusters, (families hδ W.w (by simp [W])).2 B, (families hδ W.z (by simp [W])).2 B]
  split <;> ring

end GasSolver

/-- For any regular gas, the same threshold works for every B ≥ 1 and
every flow having this initial slice. No evolution hypothesis is needed. -/
theorem Gas.Regular.pulse_initial (gas : G.Regular base) :
    ∃ d > 0, ∀ δ : ℝ, 0 < δ → δ ≤ d →
      Small base (pulseProfile base δ) δ ∧
      gas.solver.F.OnProfile (pulseProfile base δ) gas.solver.B gas.solver.D ∧
      ∀ U : Flow, U 0 = pulseProfile base δ →
        soundMass (gas.solver.F.W U) 0 = δ ∧ gas.solver.F.K U 0 = 0 ∧
        ∀ B ≥ (1 : ℝ), clusterSize (gas.solver.F.W U) B 0 = δ^3 / 16 ∧
          0 < clusterSize (gas.solver.F.W U) B 0 := by
  obtain ⟨d, hd, small, h⟩ := gas.solver.pulse_exact
  refine ⟨d, hd, ?_⟩
  intro δ hδ le
  obtain ⟨hu, profile, total, contact, clusters⟩ := h δ hδ le
  refine ⟨hu, profile, ?_⟩
  intro U init
  simp only [soundMass, clusterSize, RiemannSolver.W, RiemannSolver.K, init]
  refine ⟨total, contact, fun B hB => ?_⟩
  simpa only [ite_eq_left ((le.trans_lt small).trans_le hB)] using clusters B

/-- An arbitrarily small, nonconstant datum for the exponential gas with
an exact positive acoustic cluster, simultaneously for all B ≥ 1. -/
theorem arbitrarily_small_pulses {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) ε, ∃ u : Profile,
      u = pulseProfile expGasBase δ ∧ Small expGasBase u ε ∧ Small expGasBase u δ ∧
      u 0 ≠ u (1/2) ∧ expGas_regular.solver.F.OnProfile u
        expGas_regular.solver.B expGas_regular.solver.D ∧
      (expGas_regular.solver.F.measurements u).1.total = δ ∧
      (expGas_regular.solver.F.measurements u).2 = 0 ∧
      ∀ B ≥ (1 : ℝ), (expGas_regular.solver.F.measurements u).1.clusters B = δ^3 / 16 ∧
        0 < (expGas_regular.solver.F.measurements u).1.clusters B := by
  obtain ⟨d, hd, small, h⟩ := expGas_regular.solver.pulse_exact
  let δ := min d (ε/2)
  have hδ : 0 < δ := lt_min hd (half_pos hε)
  have lt : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have le : δ ≤ d := min_le_left _ _
  obtain ⟨hu, profile, total, contact, clusters⟩ := h δ hδ le
  refine ⟨δ, ⟨hδ,lt⟩, _, rfl, ⟨hu.1, fun x => (hu.2.1 x).trans lt.le,
    hu.2.2.weaken lt.le⟩, hu, pulseProfile_nonconstant expGasBase hδ, profile, total,
    contact, fun B hB => ?_⟩
  simpa only [ite_eq_left ((le.trans_lt small).trans_le hB)] using clusters B

end PeriodicEuler
end
end
