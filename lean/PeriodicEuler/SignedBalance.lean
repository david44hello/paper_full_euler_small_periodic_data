-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MeasuredRun
public import PeriodicEuler.PhysicalHistory
public import PeriodicEuler.SoundInputs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PeriodicEuler
namespace Sound
open RunInput Limits

/-! Proposition 5.3. Apply the pressure comparison at one exact slice
to the whole period. The constant entropy primitive has equal endpoints.
Taking the Jordan parts directly avoids enumerating the sound jumps. -/

def plus (μ : SignedMeasure Circle) := μ.toJordanDecomposition.posPart.real univ
def minus (μ : SignedMeasure Circle) := μ.toJordanDecomposition.negPart.real univ

theorem jordan (μ : SignedMeasure Circle) :
    μ.totalVariation.real univ = plus μ + minus μ ∧ μ univ = plus μ - minus μ := by
  rw [SignedMeasure.totalVariation,measureReal_add_apply]
  exact ⟨rfl,μ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ⟩

private theorem period (μ : SignedMeasure Circle) :
    μ.map (liftAt 0) (Ioc 0 1) = μ univ ∧
      tv (μ.map (liftAt 0)) (Ioc 0 1) ≤ μ.totalVariation.real univ := by
  have meas : Measurable (liftAt 0) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (1:ℝ) 0).measurable
  have pre : liftAt 0 ⁻¹' Ioc 0 1 = univ := eq_univ_of_forall fun x =>
    by
      change liftAt 0 x ∈ Ioc (0:ℝ) 1
      simpa only [liftAt,zero_add] using (AddCircle.equivIoc 1 (0:ℝ) x).property
  rw [VectorMeasure.map_apply _ meas measurableSet_Ioc,pre]
  refine ⟨rfl,?_⟩
  unfold tv
  simp only [measureReal_def,SignedMeasure.totalVariation_eq_variation]
  refine ENNReal.toReal_mono ?_ ((VectorMeasure.variation_map_le _).trans ?_)
  · rw [← SignedMeasure.totalVariation_eq_variation]
    exact measure_ne_top _ _
  · rw [Measure.map_apply meas measurableSet_Ioc,pre]

variable {F : RiemannSolver} {u : Profile} {a k B C : ℝ}
  {h : Exact F u a k B C} {φ : ℝ → ℝ → ℝ} {d : Density}

private theorem drift (h : Exact F u a k B C) (hc : 1 ≤ C) (ha : a ≤ 1) (x : ℝ) :
    |leftEntropy u 0 x - entropy (u 0)| ≤ C * (k + a^2) := by
  have he := (abs_le.mp h.profile.error).2
  rw [← h.contacts,← h.sound] at he
  have hk : 0 ≤ k := h.contacts.symm ▸ h.profile.K_nonneg
  have hn : 0 ≤ a := by rw [h.sound]; exact add_nonneg measureReal_nonneg measureReal_nonneg
  have hm : variation (entropy ∘ u) ≤ C * (k + a^2) := by
    have hs : a^3 ≤ a^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) ha
    linarith only [he,mul_le_mul_of_nonneg_left hs (zero_le_one.trans hc),
      mul_le_mul_of_nonneg_right hc hk]
  have hv : VarLe (entropy ∘ u) (C * (k + a^2)) :=
    ⟨mul_nonneg (zero_le_one.trans hc) (by positivity),
      (ENNReal.le_ofReal_iff_toReal_le h.profile.bv.entropy_profile.2.2
        (mul_nonneg (zero_le_one.trans hc) (by positivity))).mpr hm⟩
  have ht := ((continuous_snd.comp continuous_snd).tendsto _).comp
    (Acoustic.tendsto_left h.profile.bv (Localize.clampAt 0 (0+1) x))
  refine le_of_tendsto (ht.sub_const (entropy (u 0)) |>.abs) (Eventually.of_forall fun y => ?_)
  exact (Real.dist_eq _ _) ▸ hv.osc h.profile.bv.entropy_profile.1 y 0

theorem balance_of_pressure (p : Pressure (d.slice u 0) (h.lift 0) φ C a 0)
    (hc : 1 ≤ C) (ha : a ≤ 1) {M : ℝ} (hM : PeriodWaves.balanceConstant C ≤ M) :
    PeriodBalance a k (plus h.profile.acoustic.μw) (plus h.profile.acoustic.μz) M := by
  let w := h.profile.acoustic.μw
  let z := h.profile.acoustic.μz
  have eq : a = w.totalVariation.real univ + z.totalVariation.real univ := h.sound
  have hn : 0 ≤ a := by rw [eq]; exact add_nonneg measureReal_nonneg measureReal_nonneg
  have hk : 0 ≤ k := h.contacts.symm ▸ h.profile.K_nonneg
  have hC := zero_le_one.trans hc
  have mass : V (h.lift 0) (Ioc 0 1) ≤ a :=
    (add_le_add (period w).2 (period z).2).trans_eq eq.symm
  have size := (p.mass 0 1 zero_lt_one (by norm_num)).trans
    ((add_zero _).le.trans (mul_le_mul_of_nonneg_left mass hC))
  let f : Frozen := ⟨fun _ => entropy (u 0),∅,fun _ _ _ _ _ _ => rfl⟩
  have good : Good univ (Ioc 0 1) := ⟨0,mem_univ _,1,mem_univ _,by norm_num,rfl⟩
  have bound := p.primitive.replace hC f good (drift h hc ha)
  have ep : Localize.clampAt 0 (0+1) 1 = 1 :=
    Localize.clamp_eq ⟨zero_le_one,by norm_num⟩
  have start : Localize.clampAt 0 (0+1) 0 = 0 :=
    Localize.clamp_eq ⟨le_rfl,by norm_num⟩
  have endEq : u 1 = u 0 := by simpa using h.profile.bv.1 0
  have van : (d.slice u 0).integral f.S (Ioc 0 1) = 0 := by
    have hval := p.primitive.chain (entropy (u 0)) 0 1 zero_lt_one (by norm_num)
    simpa only [Slice.integral,Slice.integrand,Density.slice,f,ep,start,endEq,sub_self] using hval
  rw [van,sub_zero] at bound
  have diff := p.diff 0 1 zero_lt_one (by norm_num)
  have total := h.lift_sum 0 0 1 zero_le_one
  have ew : h.lift 0 true (Ioc 0 1) = w univ := (period w).1
  have ez : h.lift 0 false (Ioc 0 1) = z univ := (period z).1
  rw [ew,ez,start,ep,endEq,sub_self] at total
  rw [ew,ez,add_zero] at diff
  have h₁ := mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ C*a^2)
  have h₂ := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ C * (C * (k+a^2)))
  refine ⟨hn,minus w,minus z,eq.trans (congrArg₂ (· + ·) (jordan w).1 (jordan z).1),?_⟩
  change |plus w - minus w| + |plus z - minus z| ≤ _
  rw [← (jordan w).2, ← (jordan z).2]
  have ident : |w univ| + |z univ| = |w univ - z univ| := by
    rw [show z univ = -w univ from eq_neg_of_add_eq_zero_right total,
      abs_neg,sub_neg_eq_add,← two_mul (w univ),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),two_mul]
  rw [ident]
  have tri := abs_sub_le (w univ - z univ) ((d.slice u 0).integral (d.slice u 0).S (Ioc 0 1)) 0
  rw [sub_zero,sub_zero] at tri
  refine (tri.trans (add_le_add (diff.trans h₁) (bound.trans h₂))).trans ?_
  · have grow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM
      (by positivity : 0 ≤ k+a^2)) hn
    unfold PeriodWaves.balanceConstant at grow
    linarith only [grow, mul_nonneg (mul_nonneg hC (sq_nonneg a)) hn,
      mul_nonneg (mul_nonneg hC hk) hn,
      mul_nonneg (mul_nonneg (sq_nonneg C) (by positivity : 0 ≤ k+a^2)) hn]

end Sound
end PeriodicEuler
end
end
