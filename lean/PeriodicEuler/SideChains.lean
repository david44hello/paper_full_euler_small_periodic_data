-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Sampling
public import PeriodicEuler.RiemannMeasures

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace Sampling
open Acoustic

/-! # Riemann sums on a BV side

An open side goes from the right state at its lower end to the left trace
at its upper end. Split off the exact jumps at partition points. On the
remaining open pieces freeze the solver derivative at the initial state.
The errors for the continuous and atomic parts are both quadratic in the
local variation. The partition argument also applies across the period cut.

`RiemannChart.of_small` needs Taylor data for β and k only. The resulting
`RiemannChart.sideLimit_w`, `sideLimit_z` and `sideLimit_c` use the sum of
the three wave variations as their common budget. `RiemannChart.samples`
handles a left-closed first side and an open second side at atom-free cuts.
-/

def openSide (x y : ℝ) : Set Circle := (fun t : ℝ => (t : Circle)) '' Ioo x y

variable {x t y : ℝ}

private theorem injective_Ioc (hlen : y - x ≤ 1) :
    InjOn (fun t : ℝ => (t : Circle)) (Ioc x y) := by
  have hs : Ioc x y ⊆ Ioc x (x + 1) := Ioc_subset_Ioc_right (by linarith)
  exact fun _ ha _ hb => (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hs ha) (hs hb)).mp

theorem measurable_openSide (hlen : y - x ≤ 1) : MeasurableSet (openSide x y) :=
  measurableSet_Ioo.image_of_measurable_injOn AddCircle.measurable_mk'
    ((injective_Ioc hlen).mono Ioo_subset_Ioc_self)

private theorem arc_end (hxy : x < y) (hlen : y - x ≤ 1) :
    arc x y = openSide x y ∪ {(y : Circle)} ∧ Disjoint (openSide x y) {(y : Circle)} := by
  constructor
  · have he : Ioc x y = Ioo x y ∪ {y} := by
      ext z
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      grind
    rw [arc, he, image_union, image_singleton, openSide]
  · apply disjoint_singleton_right.mpr
    rintro ⟨z, hz, he⟩
    exact hz.2.ne (injective_Ioc hlen (Ioo_subset_Ioc_self hz) ⟨hxy, le_rfl⟩ he)

private theorem arc_mid (hxt : x < t) (hty : t < y) (hlen : y - x ≤ 1) :
    openSide x y = arc x t ∪ openSide t y ∧ Disjoint (arc x t) (openSide t y) := by
  constructor
  · unfold openSide arc
    rw [← image_union, Ioc_union_Ioo_eq_Ioo hxt.le hty]
  · rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ ⟨s, hs, he⟩
    have eq := injective_Ioc hlen ⟨hxt.trans hs.1, hs.2.le⟩ ⟨hr.1, hr.2.trans hty.le⟩ he
    exact (hr.2.trans_lt hs.1).ne eq.symm

theorem openSide_split (ν : SignedMeasure Circle) (hxt : x < t) (hty : t < y)
    (hlen : y - x ≤ 1) :
    ν (openSide x y) = ν (openSide x t) + ν {(t : Circle)} + ν (openSide t y) := by
  have hx : t - x ≤ 1 := by linarith
  obtain ⟨ha, hd⟩ := arc_mid hxt hty hlen
  obtain ⟨hb, he⟩ := arc_end hxt hx
  rw [ha, ν.of_union hd (measurable_arc hx) (measurable_openSide (by linarith)), hb,
    ν.of_union he (measurable_openSide hx) (.singleton _)]

theorem mass_split (V : Measure Circle) [IsFiniteMeasure V] (hxt : x < t) (hty : t < y)
    (hlen : y - x ≤ 1) :
    V.real (openSide x y) = V.real (openSide x t) + V.real {(t : Circle)} +
      V.real (openSide t y) := by
  obtain ⟨ha, hd⟩ := arc_mid hxt hty hlen
  obtain ⟨hb, he⟩ := arc_end hxt (by linarith)
  rw [ha, measureReal_union hd (measurable_openSide (by linarith)), hb,
    measureReal_union he (.singleton _)]

/-- Induction by finite partitions with small variation on each open
piece. Removing the central singleton before shrinking the neighborhood
allows arbitrarily large atoms. -/
theorem openSide_induction (V : Measure Circle) [IsFiniteMeasure V] {η : ℝ} (hη : 0 < η)
    (P : ℝ → ℝ → Prop)
    (small : ∀ a b, a < b → b - a ≤ 1 → V.real (openSide a b) ≤ η → P a b)
    (join : ∀ a b c, a < b → b < c → c - a ≤ 1 → P a b → P b c → P a c)
    (hxy : x < y) (hlen : y - x ≤ 1) : P x y := by
  let s := {r | r ∈ Icc x y ∧ (r = x ∨ P x r)}
  have hx : x ∈ s := ⟨⟨le_rfl, hxy.le⟩, Or.inl rfl⟩
  have hs : s.Nonempty := ⟨_, hx⟩
  have hb : BddAbove s := ⟨y, fun _ hr => hr.1.2⟩
  let p := sSup s
  have hxp : x ≤ p := le_csSup hb hx
  have hpy : p ≤ y := csSup_le hs fun _ hr => hr.1.2
  let q := (p : Circle)
  have hz : (V.restrict {q}ᶜ) {q} < ENNReal.ofReal η := by
    simpa [Measure.restrict_apply] using ENNReal.ofReal_pos.mpr hη
  obtain ⟨U, hq, ho, hU⟩ := Set.exists_isOpen_lt_of_lt {q} _ hz
  have hm := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt
    (ho.mem_nhds (hq (mem_singleton q)))
  obtain ⟨l, r, ⟨hl, hr⟩, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  have near {a b : ℝ} (ha : l < a) (hab : a < b) (hbr : b < r)
      (hleft : x ≤ a) (hright : b ≤ y) (hp : p = a ∨ p = b) : P a b := by
    have ht : b - a ≤ 1 := by linarith
    apply small a b hab ht
    rw [Measure.restrict_apply ho.measurableSet] at hU
    have hi : openSide a b ⊆ U ∩ {q}ᶜ := by
      rintro _ ⟨z, hz', rfl⟩
      refine ⟨hu ⟨ha.trans hz'.1, hz'.2.trans hbr⟩, ?_⟩
      change (z : Circle) ≠ (p : Circle)
      intro he
      rcases hp with hp | hp
      · rw [hp] at he
        have hi' : Ioo a b ⊆ Ico a (a + 1) :=
          fun _ h => ⟨h.1.le, h.2.trans_le (by linarith)⟩
        exact hz'.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hi' hz')
          ⟨le_rfl, by linarith⟩).mp he).symm
      · rw [hp] at he
        exact hz'.2.ne (injective_Ioc ht (Ioo_subset_Ioc_self hz') ⟨hab, le_rfl⟩ he)
    exact (measureReal_mono hi).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hU.le).trans_eq
      (ENNReal.toReal_ofReal hη.le))
  have extend {a b : ℝ} (has : a ∈ s) (hab : a < b) (hby : b ≤ y) (hp : P a b) : P x b := by
    rcases has.2 with rfl | h
    · exact hp
    by_cases he : a = x
    · rwa [← he]
    exact join x a b (has.1.1.lt_of_ne (Ne.symm he)) hab (by linarith) h hp
  have hp : p ∈ s := by
    refine ⟨⟨hxp, hpy⟩, ?_⟩
    obtain ⟨a, has, hla⟩ := exists_lt_of_lt_csSup hs hl
    rcases (show a ≤ p from le_csSup hb has).eq_or_lt with he | hap
    · rw [← he]
      exact has.2
    exact Or.inr (extend has hap hpy (near hla hap hr has.1.1 hpy (Or.inr rfl)))
  rcases hpy.eq_or_lt with he | h
  · rw [← he]
    exact hp.2.resolve_left (by linarith)
  obtain ⟨b, hpb, hb'⟩ := exists_between (lt_min hr h)
  have hby := (lt_min_iff.mp hb').2.le
  have hbs : b ∈ s := ⟨⟨hxp.trans hpb.le, hby⟩, Or.inr
    (extend hp hpb hby (near hl hpb (lt_min_iff.mp hb').1 hxp hby (Or.inl rfl)))⟩
  exact (hpb.not_ge (le_csSup hb hbs)).elim

variable {u : Profile}

/-- The Stieltjes increment in the three coordinates, with no atoms removed. -/
def increment (hu : PeriodBV u) (s : Set Circle) : State :=
  (du hu s, dp hu s, derivative (entropy_bv hu) s)

/-- Auxiliary finite control measure for refinement. The last summand
pays for the error in integrating the inverse sound speed. -/
def control (hu : PeriodBV u) : Measure Circle :=
  (du hu).totalVariation + (dp hu).totalVariation +
    (derivative (entropy_bv hu)).totalVariation + (diffuse (dp hu)).totalVariation

instance control_finite (hu : PeriodBV u) : IsFiniteMeasure (control hu) := by
  unfold control
  infer_instance

theorem increment_le (hu : PeriodBV u) (s : Set Circle) :
    ‖increment hu s‖ ≤ (control hu).real s := by
  simp only [increment, control, Prod.norm_def]
  rw [measureReal_add_apply, measureReal_add_apply, measureReal_add_apply]
  have hv := (du hu).norm_le_totalVariation s
  have hp := (dp hu).norm_le_totalVariation s
  have hs := (derivative (entropy_bv hu)).norm_le_totalVariation s
  have hd : 0 ≤ (diffuse (dp hu)).totalVariation.real s := measureReal_nonneg
  simp only [max_le_iff]
  exact ⟨by linarith [norm_nonneg (dp hu s), norm_nonneg (derivative (entropy_bv hu) s)],
    by linarith [norm_nonneg (du hu s), norm_nonneg (derivative (entropy_bv hu) s)],
    by linarith [norm_nonneg (du hu s), norm_nonneg (dp hu s)]⟩

theorem increment_atom (hu : PeriodBV u) (t : ℝ) :
    increment hu {(t : Circle)} = u t - Function.leftLim u t := by
  simp only [increment, du, dp, component_jump hu (show Continuous velocity from continuous_fst),
    component_jump hu (show Continuous pressure from continuous_fst.comp continuous_snd),
    component_jump hu (show Continuous entropy from continuous_snd.comp continuous_snd)]
  rfl

theorem increment_arc (hu : PeriodBV u) (hxy : x ≤ y) (hlen : y - x ≤ 1) :
    increment hu (arc x y) = u y - u x := by
  simp only [increment, du, dp, derivative_arc _ hxy hlen]
  rfl

theorem increment_openSide (hu : PeriodBV u) (hxy : x < y) (hlen : y - x ≤ 1) :
    increment hu (openSide x y) = Function.leftLim u y - u x := by
  obtain ⟨ha, hd⟩ := arc_end hxy hlen
  have he : increment hu (arc x y) = increment hu (openSide x y) + increment hu {(y : Circle)} := by
    simp only [ha, increment, VectorMeasure.of_union hd (measurable_openSide hlen)
      (measurableSet_singleton _)]
    rfl
  rw [increment_arc hu hxy.le hlen, increment_atom] at he
  rw [eq_sub_of_add_eq he.symm]
  abel

/-- A trace jump computed by the solver has the same value at every
representative. Recover both traces from the state and its derivative. -/
theorem jump_at (hu : PeriodBV u) (g : State → State → ℝ) (t : ℝ) :
    RiemannSolver.jump u g t = g (Function.leftLim u t) (u t) := by
  have he : (periodLift (t : Circle) : Circle) = (t : Circle) :=
    AddCircle.coe_equivIoc (a := 0)
  have hr : u (periodLift (t : Circle)) = u t := by
    rw [← trace_coe hu, he, trace_coe hu]
  have hl := increment_atom hu (periodLift (t : Circle))
  rw [he, increment_atom, hr] at hl
  rw [RiemannSolver.jump, hr, sub_right_inj.mp hl]

private theorem off_atoms (μ : SignedMeasure Circle) {s : Set Circle} (hs : MeasurableSet s)
    (h : ∀ q ∈ s, q ∉ atomSites μ) : diffuse μ s = μ s := by
  rw [diffuse, sub_apply, atoms_apply (summable_atoms μ) hs]
  have he : IsEmpty ↥(s ∩ Function.support (fun q => μ {q})) :=
    ⟨fun q => h q q.property.1 (abs_ne_zero.mpr q.property.2)⟩
  simp

private theorem countable_bound (μ : SignedMeasure Circle) (V : Measure Circle)
    [IsFiniteMeasure V] {s : Set Circle} (hs : s.Countable) {C : ℝ}
    (ha : ∀ q ∈ s, |μ {q}| ≤ C * V.real {q}) : |μ s| ≤ C * V.real s := by
  have hm : (∑' q : s, V {↑q}) = V s :=
    tsum_measure_preimage_singleton (f := id) hs (fun _ _ => measurableSet_singleton _)
  have ht := ENNReal.hasSum_toReal (hm.trans_ne (measure_ne_top _ _))
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hm] at ht
  have hd : s.PairwiseDisjoint (fun q => ({q} : Set Circle)) :=
    fun _ _ _ _ h => disjoint_singleton.mpr h
  have he := μ.of_biUnion hs hd (fun _ _ => measurableSet_singleton _)
  rw [biUnion_of_singleton] at he
  rw [he, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ((summable_atoms μ).subtype (· ∈ s)).norm).trans
    (hasSum_le (fun q : s => ha q q.property) ((summable_atoms μ).subtype (· ∈ s)).norm.hasSum
      (ht.mul_left C))

private theorem bound_by_parts (μ : SignedMeasure Circle) (V : Measure Circle)
    [IsFiniteMeasure V] {s J : Set Circle} (hs : MeasurableSet s) (hJ : J.Countable)
    {C : ℝ} (ha : ∀ q ∈ s, |μ {q}| ≤ C * V.real {q})
    (hd : ∀ t ⊆ s, MeasurableSet t → (∀ q ∈ t, q ∉ J) → |μ t| ≤ C * V.real t) :
    |μ s| ≤ C * V.real s := by
  have hb := countable_bound μ V (hJ.mono (inter_subset_right (s := s)))
    (fun q hq => ha q hq.1)
  have hc := hd (s \ J) sdiff_subset (hs.diff hJ.measurableSet) (fun _ hq => hq.2)
  rw [← measureReal_inter_add_sdiff (μ := V) (s := s) hJ.measurableSet, mul_add]
  have he : μ (s ∩ J) + μ (s \ J) = μ s := by
    simpa using μ.of_add_of_sdiff (hs.inter hJ.measurableSet) hs inter_subset_left
  rw [← he]
  exact (abs_add_le _ _).trans (add_le_add hb hc)

/-- Error in replacing the density in the signed pressure integral by a
constant. The multiplier b allows the same estimate for either sign. -/
private theorem pressure_freeze (S : Acoustic.Slice u) {s : Set Circle} {b v C : ℝ}
    (h : ∀ q ∈ s, |b * (S.invSpeed q - v)| ≤ C) :
    |b * (S.pressureTerm s - v * diffuse (dp S.bv) s)| ≤
      C * (diffuse (dp S.bv)).totalVariation.real s := by
  let μ := diffuse (dp S.bv)
  let B := ContinuousLinearMap.mul ℝ ℝ
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have h₁ : (μ.restrict s).Integrable S.invSpeed := S.integrable.integrableOn
  have h₂ : (μ.restrict s).Integrable (fun _ => v) := by
    exact (show μ.Integrable (fun _ => v) from integrable_const v).integrableOn
  have he := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ) (s := s) (B := B)
    (f := fun q => b • (S.invSpeed q - v)) (C := C) (fun q hq => by
      rw [smul_eq_mul, Real.norm_eq_abs]
      exact h q hq)
  rw [VectorMeasure.integral_fun_smul, VectorMeasure.integral_fun_sub h₁ h₂,
    VectorMeasure.setIntegral_const, ← SignedMeasure.totalVariation_eq_variation] at he
  simpa only [B, μ, smul_eq_mul, Real.norm_eq_abs, ContinuousLinearMap.opNorm_mul, mul_one,
    ContinuousLinearMap.mul_apply', S.pressureTerm_apply] using he

variable {Ω : Set State} {F : State × State → ℝ} {L : ℝ}

/-- Freeze at a common reference state p. The two ends of the Riemann
problem can both differ from p, as happens at an interior atom. -/
theorem Solver.freeze (f : Solver Ω F L) {p l r : State} {d : ℝ}
    (hp : p ∈ Ω) (hl : l ∈ Ω) (hr : r ∈ Ω) (hl' : dist l p ≤ d) (hr' : dist r p ≤ d) :
    |F (l, r) - fderiv ℝ F (p, p) (0, r - l)| ≤ L * d * dist r l := by
  let s := (Ω ×ˢ Ω) ∩ Metric.closedBall (p, p) d
  have hc : Convex ℝ s := (f.convex.prod f.convex).inter (convex_closedBall _ _)
  have hd : ∀ z ∈ s, DifferentiableAt ℝ F z := fun z hz => f.diff z hz.1
  have hb : ∀ z ∈ s, ‖fderiv ℝ F z - fderiv ℝ F (p,p)‖ ≤ L * d := by
    intro z hz
    apply (f.lip z hz.1 _ ⟨hp, hp⟩).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hz.2 f.nonneg
  have ha : (l,l) ∈ s := ⟨⟨hl, hl⟩, by simpa [Metric.mem_closedBall, Prod.dist_eq] using hl'⟩
  have he : (l,r) ∈ s := ⟨⟨hl, hr⟩, by
    simpa [Metric.mem_closedBall, Prod.dist_eq] using And.intro hl' hr'⟩
  have h := hc.norm_image_sub_le_of_norm_fderiv_le' hd hb ha he
  rw [f.diagonal _ hl, sub_zero, show (l,r) - (l,l) = ((0 : State), r-l) by
    change (l-l,r-l) = _
    rw [sub_self], Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
    Real.norm_eq_abs, ← dist_eq_norm] at h
  exact h

variable {R : RiemannSolver} {B D : ℝ} {h : R.OnProfile u B D}
  {ν : SignedMeasure Circle} {a b c : ℝ}

/-- Diagonal derivative in the second state. Coefficients for the three
families are (1/2, ±1/2, 0) and (0, 0, 1). -/
def Diagonal (R : RiemannSolver) (Ω : Set State) (F : State × State → ℝ)
    (a b c : ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ w : State, fderiv ℝ F (p,p) (0, w) =
    a * velocity w + b * (R.speed p)⁻¹ * pressure w + c * entropy w

/-- Identities on each part separately, instantiated below by the
signed measures constructed from the solver. -/
structure Component (h : R.OnProfile u B D) (Ω : Set State) (F : State × State → ℝ)
    (ν : SignedMeasure Circle) (L a b c : ℝ) : Prop where
  solver : Solver Ω F L
  linear : Diagonal R Ω F a b c
  atom : ∀ t : ℝ, ν {(t : Circle)} = F (Function.leftLim u t, u t)
  continuousPart : ∀ s, diffuse ν s = a * diffuse (du h.bv) s + b * h.acoustic.pressureTerm s +
    c * diffuse (derivative (entropy_bv h.bv)) s

/-- Chart membership includes the one-sided states used in finite chains. -/
structure InChart (u : Profile) (Ω : Set State) : Prop where
  right : ∀ t, u t ∈ Ω
  left : ∀ t, Function.leftLim u t ∈ Ω

theorem inChart_of_closed (hu : PeriodBV u) (hc : IsClosed Ω) (hr : range u ⊆ Ω) :
    InChart u Ω :=
  ⟨fun t => hr (mem_range_self t), fun t => hc.mem_of_tendsto (tendsto_left hu t)
    (Eventually.of_forall fun z => hr (mem_range_self z))⟩

namespace Component

theorem speed_bound (f : Component h Ω F ν L a b c)
    {p r : State} (hp : p ∈ Ω) (hr : r ∈ Ω) :
    |b * ((R.speed r)⁻¹ - (R.speed p)⁻¹)| ≤ L * dist r p := by
  let v : State × State := (0, 0, 1, 0)
  have hv : ‖v‖ = 1 := by norm_num [v, Prod.norm_def]
  have hs := (fderiv ℝ F (r,r) - fderiv ℝ F (p,p)).le_opNorm v
  rw [hv, mul_one, Real.norm_eq_abs] at hs
  change |fderiv ℝ F (r,r) v - fderiv ℝ F (p,p) v| ≤ _ at hs
  have hd : ‖(r,r) - (p,p)‖ = dist r p := by simp [← dist_eq_norm, Prod.dist_eq]
  have hm := f.solver.lip (r,r) ⟨hr,hr⟩ (p,p) ⟨hp,hp⟩
  rw [hd] at hm
  simpa [v, f.linear r hr, f.linear p hp, velocity, pressure, entropy, mul_sub] using hs.trans hm

private def residual (h : R.OnProfile u B D) (ν : SignedMeasure Circle) (a b c : ℝ)
    (p : State) : SignedMeasure Circle :=
  ν - (a • du h.bv + (b * (R.speed p)⁻¹) • dp h.bv + c • derivative (entropy_bv h.bv))

private theorem residual_apply (f : Component h Ω F ν L a b c)
    {p : State} (hp : p ∈ Ω) (s : Set Circle) :
    residual h ν a b c p s = ν s - fderiv ℝ F (p,p) (0, increment h.bv s) := by
  rw [f.linear _ hp]
  simp only [residual, sub_apply, add_apply, smul_apply, smul_eq_mul,
    increment, velocity, pressure, entropy]

private theorem residual_bound (f : Component h Ω F ν L a b c) (hc : InChart u Ω)
    (hlen : y - x ≤ 1) :
    |residual h ν a b c (u x) (openSide x y)| ≤
      L * (control h.bv).real (openSide x y) * (control h.bv).real (openSide x y) := by
  let s := openSide x y
  let V := control h.bv
  let d := V.real s
  have right {t : ℝ} (ht : t ∈ Ioo x y) : dist (u t) (u x) ≤ d := by
    rw [dist_eq_norm, ← increment_arc h.bv ht.1.le (by linarith [ht.2])]
    exact (increment_le _ _).trans (measureReal_mono
      (image_mono (fun _ hr => ⟨hr.1, hr.2.trans_lt ht.2⟩)))
  have left {t : ℝ} (ht : t ∈ Ioo x y) : dist (Function.leftLim u t) (u x) ≤ d := by
    rw [dist_eq_norm, ← increment_openSide h.bv ht.1 (by linarith [ht.2])]
    exact (increment_le _ _).trans (measureReal_mono (image_mono (Ioo_subset_Ioo_right ht.2.le)))
  have hJ := (((atomSites_countable ν).union (atomSites_countable (du h.bv))).union
    (atomSites_countable (dp h.bv))).union (atomSites_countable (derivative (entropy_bv h.bv)))
  apply bound_by_parts _ V (measurable_openSide hlen) hJ
  · rintro _ ⟨t, ht, rfl⟩
    rw [f.residual_apply (hc.right x), increment_atom, f.atom]
    apply (f.solver.freeze (hc.right x) (hc.left t) (hc.right t) (left ht) (right ht)).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg f.solver.nonneg measureReal_nonneg)
    rw [dist_eq_norm, ← increment_atom h.bv]
    exact increment_le _ _
  · intro E hE hm hj
    simp only [mem_union, not_or] at hj
    have h₀ := off_atoms ν hm (fun q hq => (hj q hq).1.1.1)
    have h₁ := off_atoms (du h.bv) hm (fun q hq => (hj q hq).1.1.2)
    have h₂ := off_atoms (dp h.bv) hm (fun q hq => (hj q hq).1.2)
    have h₃ := off_atoms (derivative (entropy_bv h.bv)) hm (fun q hq => (hj q hq).2)
    have he : residual h ν a b c (u x) E =
        b * (h.acoustic.pressureTerm E - (R.speed (u x))⁻¹ * diffuse (dp h.bv) E) := by
      simp only [residual, sub_apply, add_apply, smul_apply, smul_eq_mul]
      rw [← h₀, f.continuousPart, h₁, h₂, h₃]
      ring
    rw [he]
    have hb : ∀ q ∈ E, |b * (h.acoustic.invSpeed q - (R.speed (u x))⁻¹)| ≤ L * d := by
      intro q hq
      obtain ⟨t, ht, rfl⟩ := hE hq
      change |b * ((R.speed (trace u t))⁻¹ - _)| ≤ _
      rw [trace_coe h.bv]
      exact (f.speed_bound (hc.right x) (hc.right t)).trans
        (mul_le_mul_of_nonneg_left (right ht) f.solver.nonneg)
    refine (pressure_freeze h.acoustic hb).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg f.solver.nonneg measureReal_nonneg))
    change (diffuse (dp h.bv)).totalVariation.real E ≤ (control h.bv).real E
    rw [control, measureReal_add_apply]
    exact le_add_of_nonneg_left measureReal_nonneg

/-- The signed mass differs from one Riemann problem by at most twice
the solver derivative Lipschitz constant times the squared local control. -/
theorem openSide_error (f : Component h Ω F ν L a b c) (hc : InChart u Ω)
    (hxy : x < y) (hlen : y - x ≤ 1) :
    |F (u x, Function.leftLim u y) - ν (openSide x y)| ≤
      2 * L * (control h.bv).real (openSide x y) ^ 2 := by
  have h₁ := f.residual_bound hc hlen
  rw [f.residual_apply (hc.right x), increment_openSide h.bv hxy hlen, abs_sub_comm] at h₁
  have hd := increment_le h.bv (openSide x y)
  rw [increment_openSide h.bv hxy hlen, ← dist_eq_norm] at hd
  have h₂ := f.solver.freeze (hc.right x) (hc.right x) (hc.left y)
    ((dist_self _).le.trans measureReal_nonneg) hd
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg f.solver.nonneg measureReal_nonneg))
  exact (abs_sub_le _ (fderiv ℝ F (u x,u x) (0, Function.leftLim u y - u x)) _).trans
    ((add_le_add h₃ h₁).trans_eq (by ring))

end Component

/-- An additive error allowance proportional to the square of the
open-piece mass can be made arbitrarily small by finite subdivision. -/
theorem refine_quadratic (V : Measure Circle) [IsFiniteMeasure V] {C : ℝ} (hC : 0 ≤ C)
    (P : ℝ → ℝ → ℝ → Prop)
    (small : ∀ a b e, a < b → b - a ≤ 1 → C * V.real (openSide a b) ^ 2 ≤ e → P a b e)
    (join : ∀ a b c d e r, a < b → b < c → c - a ≤ 1 → P a b d → P b c e →
      d + e ≤ r → P a c r)
    (hxy : x < y) (hlen : y - x ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e, e ≤ δ ∧ P x y e := by
  let m := V.real (openSide x y)
  have hm : 0 ≤ m := measureReal_nonneg
  let η := δ / (C * m + 1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨C * η * m, ?_, ?_⟩
  · have he : η * (C * m + 1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  apply openSide_induction V hη (fun a b => P a b (C * η * V.real (openSide a b))) _ _ hxy hlen
  · intro a b hab hl hd
    apply small _ _ _ hab hl
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC) measureReal_nonneg
  · intro a b c hab hbc hl hp hq
    apply join _ _ _ _ _ _ hab hbc hl hp hq
    rw [mass_split V hab hbc hl, mul_add, mul_add]
    exact add_le_add (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hC hη.le) measureReal_nonneg)) le_rfl

theorem Chain.append {p q r : State} {v w d e : ℝ} (l : Chain Ω F p q v d)
    (h : Chain Ω F q r w e) : Chain Ω F p r (v + w) (d + e) := by
  induction h with
  | nil => simpa
  | snoc _ hr ih =>
    rw [← add_assoc, ← add_assoc]
    exact ih.snoc hr

/-- A state variation budget on the open pieces and on single jumps.
Both are consequences of the pointwise inverse solver bound below. -/
structure Budget (u : Profile) (W : Measure Circle) (K : ℝ) : Prop where
  side : ∀ x y : ℝ, x < y → y - x ≤ 1 →
    dist (u x) (Function.leftLim u y) ≤ K * W.real (openSide x y)
  jump : ∀ t : ℝ, dist (Function.leftLim u t) (u t) ≤ K * W.real {(t : Circle)}

theorem control_budget (hu : PeriodBV u) : Budget u (control hu) 1 where
  side x y hxy hl := by
    rw [one_mul, dist_comm, dist_eq_norm, ← increment_openSide hu hxy hl]
    exact increment_le _ _
  jump t := by
    rw [one_mul, dist_comm, dist_eq_norm, ← increment_atom hu]
    exact increment_le _ _

variable {W : Measure Circle} [IsFiniteMeasure W] {K : ℝ}

theorem Component.sideLimit (f : Component h Ω F ν L a b c)
    (hc : InChart u Ω) (budget : Budget u W K) (hxy : x < y) (hlen : y - x ≤ 1) :
    SideLimit Ω F (u x) (Function.leftLim u y) (K * W.real (openSide x y))
      (ν (openSide x y)) := by
  intro δ hδ
  let P := fun x y e => ∃ v r : ℝ, Chain Ω F (u x) (Function.leftLim u y) v r ∧
    v ≤ K * W.real (openSide x y) ∧ |r - ν (openSide x y)| ≤ e
  suffices ∃ e, e ≤ δ ∧ P x y e by
    obtain ⟨_, he, v, r, hchain, hv, hr⟩ := this
    exact ⟨v, r, hchain, hv, hr.trans he⟩
  apply refine_quadratic (control h.bv) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    f.solver.nonneg) P _ _ hxy hlen hδ
  · intro x y e hxy hl he
    exact ⟨_, _, (Chain.nil (hc.right x)).snoc (hc.left y),
      by simpa using budget.side x y hxy hl, by simpa using (f.openSide_error hc hxy hl).trans he⟩
  · intro x t y d e r hxt hty hl hl' hr' hde
    obtain ⟨v, p, hp, hv, hd⟩ := hl'
    obtain ⟨w, q, hq, hw, he⟩ := hr'
    refine ⟨_, _, (hp.snoc (hc.right t)).append hq, ?_, ?_⟩
    · rw [mass_split W hxt hty hl, mul_add, mul_add]
      exact add_le_add (add_le_add hv (budget.jump t)) hw
    rw [openSide_split ν hxt hty hl, f.atom, add_sub_add_comm, add_sub_add_right_eq_sub]
    exact (abs_add_le _ _).trans ((add_le_add hd he).trans hde)

/-- Right endpoint included. The final jump uses the exact signed atom. -/
theorem Component.arcLimit (f : Component h Ω F ν L a b c)
    (hc : InChart u Ω) (budget : Budget u W K) (hxy : x < y) (hlen : y - x ≤ 1) :
    SideLimit Ω F (u x) (u y) (K * W.real (arc x y)) (ν (arc x y)) := by
  intro δ hδ
  obtain ⟨v, p, hp, hv, he⟩ := f.sideLimit hc budget hxy hlen δ hδ
  obtain ⟨ha, hd⟩ := arc_end hxy hlen
  refine ⟨_, _, hp.snoc (hc.right y), ?_, ?_⟩
  · rw [ha, measureReal_union hd (.singleton _), mul_add]
    exact add_le_add hv (budget.jump y)
  rw [ha, ν.of_union hd (measurable_openSide hlen) (.singleton _), f.atom,
    add_sub_add_right_eq_sub]
  exact he

/-- The three exact signed measures. Only the diagonal derivatives and
the regularity used in the cell estimate are needed to identify their
limits. In particular there is no limit hypothesis on the profile. -/
theorem component_z (h : R.OnProfile u B D)
    (f : Solver Ω (Function.uncurry R.α) L)
    (hl : Diagonal R Ω (Function.uncurry R.α) (1/2) (-(1/2)) 0) :
    Component h Ω (Function.uncurry R.α) h.acoustic.μz L (1/2) (-(1/2)) 0 where
  solver := f
  linear := hl
  atom t := (h.μz_singleton t).trans (jump_at h.bv R.α t)
  continuousPart s := by
    rw [h.acoustic.diffuse_z, smul_apply, sub_apply, smul_eq_mul]
    change 1/2 * (diffuse (du h.bv) s - h.acoustic.pressureTerm s) = _
    ring

theorem component_w (h : R.OnProfile u B D)
    (f : Solver Ω (Function.uncurry R.β) L)
    (hl : Diagonal R Ω (Function.uncurry R.β) (1/2) (1/2) 0) :
    Component h Ω (Function.uncurry R.β) h.acoustic.μw L (1/2) (1/2) 0 where
  solver := f
  linear := hl
  atom t := (h.μw_singleton t).trans (jump_at h.bv R.β t)
  continuousPart s := by
    rw [h.acoustic.diffuse_w, smul_apply, add_apply, smul_eq_mul]
    change 1/2 * (diffuse (du h.bv) s + h.acoustic.pressureTerm s) = _
    ring

theorem component_c (h : R.OnProfile u B D)
    (f : Solver Ω (Function.uncurry R.k) L)
    (hl : Diagonal R Ω (Function.uncurry R.k) 0 0 1) :
    Component h Ω (Function.uncurry R.k) h.μc L 0 0 1 where
  solver := f
  linear := hl
  atom t := (h.μc_singleton t).trans (jump_at h.bv R.k t)
  continuousPart s := by
    rw [h.diffuse, zero_mul, zero_mul, one_mul, zero_add, zero_add]
    rfl

/-- Total original wave variation, including contact. -/
def waveControl (h : R.OnProfile u B D) : Measure Circle :=
  h.acoustic.μw.totalVariation + h.acoustic.μz.totalVariation + h.μc.totalVariation

instance waveControl_finite (h : R.OnProfile u B D) : IsFiniteMeasure (waveControl h) := by
  unfold waveControl
  infer_instance

/-- Local solver hypotheses, uniform over the chart. The inverse bound
converts strengths into state distance, including at a compound jump. -/
structure RiemannChart (R : RiemannSolver) (Ω : Set State) (L K : ℝ) : Prop where
  w : Solver Ω (Function.uncurry R.β) L
  z : Solver Ω (Function.uncurry R.α) L
  contact : Solver Ω (Function.uncurry R.k) L
  dw : Diagonal R Ω (Function.uncurry R.β) (1/2) (1/2) 0
  dz : Diagonal R Ω (Function.uncurry R.α) (1/2) (-(1/2)) 0
  dc : Diagonal R Ω (Function.uncurry R.k) 0 0 1
  nonneg : 0 ≤ K
  inverse : ∀ p ∈ Ω, ∀ r ∈ Ω, dist p r ≤ K * (|R.β p r| + |R.α p r| + |R.k p r|)

namespace RiemannChart

/-- Velocity balance determines the other acoustic component, including
its full derivative regularity. -/
theorem z_of_w (w : Solver Ω (Function.uncurry R.β) L)
    (dw : Diagonal R Ω (Function.uncurry R.β) (1/2) (1/2) 0) :
    Solver Ω (Function.uncurry R.α) L ∧
      Diagonal R Ω (Function.uncurry R.α) (1/2) (-(1/2)) 0 := by
  let v := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let T := v.comp (ContinuousLinearMap.snd ℝ State State) -
    v.comp (ContinuousLinearMap.fst ℝ State State)
  have he : Function.uncurry R.α = fun p => T p - Function.uncurry R.β p := by
    funext p
    change R.vStar p.1 p.2 - velocity p.1 = velocity p.2 - velocity p.1 -
      (velocity p.2 - R.vStar p.1 p.2)
    ring
  have hd (p : State × State) (hp : p ∈ Ω ×ˢ Ω) :
      HasFDerivAt (Function.uncurry R.α) (T - fderiv ℝ (Function.uncurry R.β) p) p := by
    rw [he]
    exact T.hasFDerivAt.sub (w.diff p hp).hasFDerivAt
  refine ⟨⟨w.nonneg, w.convex, ?_, fun p hp => (hd p hp).differentiableAt, ?_⟩, ?_⟩
  · intro p hp
    rw [he]
    change T (p,p) - Function.uncurry R.β (p,p) = 0
    rw [w.diagonal p hp]
    change velocity p - velocity p - 0 = 0
    ring
  · intro p hp q hq
    rw [(hd p hp).fderiv, (hd q hq).fderiv, sub_sub_sub_cancel_left, norm_sub_rev]
    exact w.lip p hp q hq
  · intro p hp z
    rw [(hd (p,p) ⟨hp,hp⟩).fderiv]
    change velocity z - 0 - fderiv ℝ (Function.uncurry R.β) (p,p) (0,z) = _
    rw [dw p hp]
    ring

/-- A small chart with speed bounded by H gives K = 2H. Only the w
and contact Taylor data are inputs. Absorb the quadratic remainder
before passing to the BV profile. -/
theorem of_small {H : ℝ} (hH : 1 ≤ H)
    (speed : ∀ p ∈ Ω, 0 < R.speed p ∧ R.speed p ≤ H)
    (small : ∀ p ∈ Ω, ∀ r ∈ Ω, 4 * H * L * dist r p ≤ 1)
    (w : Solver Ω (Function.uncurry R.β) L)
    (k : Solver Ω (Function.uncurry R.k) L)
    (dw : Diagonal R Ω (Function.uncurry R.β) (1/2) (1/2) 0)
    (dk : Diagonal R Ω (Function.uncurry R.k) 0 0 1) :
    RiemannChart R Ω L (2 * H) := by
  obtain ⟨z, dz⟩ := z_of_w w dw
  have hH' := zero_le_one.trans hH
  refine ⟨w, z, k, dw, dz, dk, by positivity, ?_⟩
  intro p hp r hr
  let A := |R.β p r| + |R.α p r| + |R.k p r|
  let E := L * dist r p * dist r p
  have hL := w.nonneg
  have he : 0 ≤ E := by unfold E; positivity
  have ha : 0 ≤ A + 2 * E := by unfold A; positivity
  have hleft : dist p p ≤ dist r p := (dist_self p).le.trans dist_nonneg
  have hw := w.freeze hp hp hr hleft le_rfl
  have hk := k.freeze hp hp hr hleft le_rfl
  rw [dw p hp, Function.uncurry_apply_pair, abs_le] at hw
  rw [dk p hp, Function.uncurry_apply_pair, abs_le] at hk
  have hv : velocity (r - p) = R.β p r + R.α p r := by
    change velocity r - velocity p =
      (velocity r - R.vStar p r) + (R.vStar p r - velocity p)
    ring
  have hm : |velocity (r-p)| ≤ A + 2 * E := by
    rw [hv]
    exact (abs_add_le _ _).trans ((le_add_of_nonneg_right (abs_nonneg (R.k p r))).trans
      (le_add_of_nonneg_right (by positivity)))
  have hs : |entropy (r-p)| ≤ A + 2 * E := by
    unfold A E
    rw [abs_le]
    constructor <;> linarith only [hk, show 0 ≤ L * dist r p * dist r p from he,
      le_abs_self (R.k p r), neg_le_abs (R.k p r), abs_nonneg (R.β p r), abs_nonneg (R.α p r)]
  have hu : |(R.speed p)⁻¹ * pressure (r-p)| ≤ A + 2 * E := by
    unfold A E
    rw [abs_le]
    constructor <;> linarith only [hw, hv, abs_nonneg (R.k p r), le_abs_self (R.β p r),
      neg_le_abs (R.β p r), le_abs_self (R.α p r), neg_le_abs (R.α p r)]
  obtain ⟨hpos, hmax⟩ := speed p hp
  have hp' : |pressure (r-p)| ≤ H * (A + 2 * E) := by
    have ht := mul_le_mul hmax hu (abs_nonneg _) hH'
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul] at ht
  have hd : dist r p ≤ H * (A + 2 * E) := by
    rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hl := le_mul_of_one_le_left ha hH
    exact max_le (hm.trans hl) (max_le hp' (hs.trans hl))
  rw [dist_comm]
  unfold A E at hd
  linarith only [hd, mul_le_mul_of_nonneg_right (small p hp r hr) (dist_nonneg (x := r) (y := p))]

variable (f : RiemannChart R Ω L K) (h : R.OnProfile u B D) (hc : InChart u Ω)

include f hc in
theorem jump_le (t : ℝ) :
    dist (Function.leftLim u t) (u t) ≤ K * (waveControl h).real {(t : Circle)} := by
  apply (f.inverse _ (hc.left t) _ (hc.right t)).trans
  apply mul_le_mul_of_nonneg_left _ f.nonneg
  rw [waveControl, measureReal_add_apply, measureReal_add_apply,
    ← jump_at h.bv R.β t, ← jump_at h.bv R.α t, ← jump_at h.bv R.k t,
    ← h.μw_singleton, ← h.μz_singleton, ← h.μc_singleton]
  exact add_le_add (add_le_add (h.acoustic.μw.norm_le_totalVariation _)
    (h.acoustic.μz.norm_le_totalVariation _)) (h.μc.norm_le_totalVariation _)

private theorem strength_le (g : Component h Ω F ν L a b c) (hc : InChart u Ω)
    (hxy : x < y) (hlen : y - x ≤ 1) :
    |F (u x, Function.leftLim u y)| ≤ ν.totalVariation.real (openSide x y) +
      2 * L * (control h.bv).real (openSide x y) ^ 2 := by
  have he := g.openSide_error hc hxy hlen
  have hm := ν.norm_le_totalVariation (openSide x y)
  rw [Real.norm_eq_abs] at hm
  have htri := abs_sub_le (F (u x, Function.leftLim u y)) (ν (openSide x y)) 0
  rw [sub_zero, sub_zero] at htri
  exact htri.trans ((add_le_add he hm).trans_eq (add_comm _ _))

include f hc in
/-- Derive the exact state-distance budget by summing all three small
Riemann estimates before sending the variation threshold to zero. -/
theorem side_le (hxy : x < y) (hlen : y - x ≤ 1) :
    dist (u x) (Function.leftLim u y) ≤ K * (waveControl h).real (openSide x y) := by
  let P := fun x y e => dist (u x) (Function.leftLim u y) ≤
    K * (waveControl h).real (openSide x y) + e
  apply le_of_forall_pos_le_add
  intro δ hδ
  suffices ∃ e, e ≤ δ ∧ P x y e by
    obtain ⟨e, he, hp⟩ := this
    exact hp.trans (add_le_add le_rfl he)
  have hK := f.nonneg
  have hL := f.w.nonneg
  apply refine_quadratic (control h.bv) (C := 6*K*L) (by positivity) P _ _ hxy hlen hδ
  · intro x y e hxy hl he
    have hw := strength_le h (component_w h f.w f.dw) hc hxy hl
    have hz := strength_le h (component_z h f.z f.dz) hc hxy hl
    have hk := strength_le h (component_c h f.contact f.dc) hc hxy hl
    have ht := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hw hz) hk) hK
    simp only [Function.uncurry_apply_pair] at ht
    unfold P
    rw [waveControl, measureReal_add_apply, measureReal_add_apply]
    linarith only [f.inverse _ (hc.right x) _ (hc.left y), ht, he]
  · intro x t y d e r hxt hty hl hp hq hde
    unfold P at hp hq ⊢
    rw [mass_split _ hxt hty hl]
    have hb := (dist_triangle (u x) (Function.leftLim u t) (Function.leftLim u y)).trans
      (add_le_add hp ((dist_triangle _ (u t) _).trans (add_le_add (f.jump_le h hc t) hq)))
    linarith only [hb, hde]

include f hc in
theorem budget : Budget u (waveControl h) K :=
  ⟨fun _ _ => f.side_le h hc, f.jump_le h hc⟩

include f hc in
theorem sideLimit_w (hxy : x < y) (hlen : y - x ≤ 1) :
    SideLimit Ω (Function.uncurry R.β) (u x) (Function.leftLim u y)
      (K * (waveControl h).real (openSide x y)) (h.acoustic.μw (openSide x y)) :=
  (component_w h f.w f.dw).sideLimit hc (f.budget h hc) hxy hlen

include f hc in
theorem sideLimit_z (hxy : x < y) (hlen : y - x ≤ 1) :
    SideLimit Ω (Function.uncurry R.α) (u x) (Function.leftLim u y)
      (K * (waveControl h).real (openSide x y)) (h.acoustic.μz (openSide x y)) :=
  (component_z h f.z f.dz).sideLimit hc (f.budget h hc) hxy hlen

include f hc in
theorem sideLimit_c (hxy : x < y) (hlen : y - x ≤ 1) :
    SideLimit Ω (Function.uncurry R.k) (u x) (Function.leftLim u y)
      (K * (waveControl h).real (openSide x y)) (h.μc (openSide x y)) :=
  (component_c h f.contact f.dc).sideLimit hc (f.budget h hc) hxy hlen

end RiemannChart

/-- The half-open side used when the cell owns its initial sampling point.
The formula includes a possible jump at x. -/
theorem Component.icoLimit (f : Component h Ω F ν L a b c)
    (hc : InChart u Ω) (budget : Budget u W K) (hxy : x < y) (hlen : y - x ≤ 1) :
    SideLimit Ω F (Function.leftLim u x) (Function.leftLim u y)
      (K * W.real ((fun t : ℝ => (t : Circle)) '' Ico x y))
      (ν ((fun t : ℝ => (t : Circle)) '' Ico x y)) := by
  intro δ hδ
  obtain ⟨v, p, hp, hv, he⟩ := f.sideLimit hc budget hxy hlen δ hδ
  have hd : Disjoint {(x : Circle)} (openSide x y) := by
    apply disjoint_singleton_left.mpr
    rintro ⟨z, hz, heq⟩
    have hi : z ∈ Ico x (x + 1) := ⟨hz.1.le, hz.2.trans_le (by linarith)⟩
    exact hz.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico hi ⟨le_rfl, by linarith⟩).mp heq).symm
  have ha : (fun t : ℝ => (t : Circle)) '' Ico x y = {(x : Circle)} ∪ openSide x y := by
    rw [← Ioo_union_left hxy, image_union, image_singleton, union_comm, openSide]
  refine ⟨_, _, ((Chain.nil (hc.left x)).snoc (hc.right x)).append hp, ?_, ?_⟩
  · rw [zero_add, ha, measureReal_union hd (measurable_openSide hlen), mul_add]
    exact add_le_add (budget.jump x) hv
  rw [zero_add, ha, ν.of_union hd (.singleton _) (measurable_openSide hlen), f.atom,
    add_sub_add_left_eq_sub]
  exact he

omit [IsFiniteMeasure W] in
theorem Budget.left_eq (budget : Budget u W K) {t : ℝ} (ht : W {(t : Circle)} = 0) :
    Function.leftLim u t = u t := by
  have hd := budget.jump t
  rw [measureReal_def, ht, ENNReal.toReal_zero, mul_zero] at hd
  exact dist_le_zero.mp hd

/-- Lifted geometry for a single cell. Both sampling points are free of
atoms. The intervening mesh node t can carry an arbitrary compound jump. -/
structure IntervalCell (p : Mesh Circle) (W : Measure Circle) (m : Circle)
    (x t y : ℝ) : Prop where
  node : (t : Circle) = m
  inside : t ∈ Ioo x y
  length : y - x ≤ 1
  start : W {(x : Circle)} = 0
  stop : W {(y : Circle)} = 0
  left : p.side m false = (fun r : ℝ => (r : Circle)) '' Ico x t
  right : p.side m true = openSide t y

variable {p : Mesh Circle} {ε : ℝ} {μ : SignedMeasure Circle}

/-- Apply the sampling lemma directly to lifted interval cells. The
sampled signed measure enters only through its support and node values. -/
theorem Component.sample (f : Component h Ω F ν L a b c) (hc : InChart u Ω)
    (budget : Budget u W K) (hf : p.Fine W ε) (hv : ν.totalVariation ≤ W)
    (hs : μ.totalVariation (↑p.nodes : Set Circle)ᶜ = 0)
    (cells : ∀ m ∈ p.nodes, ∃ x t y : ℝ, IntervalCell p W m x t y ∧ μ {m} = F (u x, u y)) :
    p.Sample μ ν W (2 * L * K ^ 2) ε := by
  apply Mesh.Sample.of_traces f.solver hf hv hs
  · intro m hm b
    obtain ⟨x, t, y, g, _⟩ := cells m hm
    obtain ⟨hxt, hty⟩ := g.inside
    have hl := g.length
    cases b
    · rw [g.left, ← g.node]
      have hi : Ico x t ⊆ Ico x (x+1) := Ico_subset_Ico_right (by linarith)
      have hin : InjOn (fun r : ℝ => (r : Circle)) (Ico x t) :=
        fun _ ha _ hb => (AddCircle.coe_eq_coe_iff_of_mem_Ico (hi ha) (hi hb)).mp
      refine ⟨measurableSet_Ico.image_of_measurable_injOn AddCircle.measurable_mk' hin, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hz.2.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hi hz)
        ⟨hxt.le, by linarith⟩).mp he)
    · rw [g.right, ← g.node]
      refine ⟨measurable_openSide (by linarith), ?_⟩
      rintro ⟨z, hz, he⟩
      have hi : z ∈ Ico t (t + 1) := ⟨hz.1.le, hz.2.trans_le (by linarith)⟩
      exact hz.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico hi ⟨le_rfl, by linarith⟩).mp he).symm
  · intro m hm
    obtain ⟨x, t, y, g, hμ⟩ := cells m hm
    obtain ⟨hxt, hty⟩ := g.inside
    have hl := g.length
    refine ⟨u x, Function.leftLim u t, u t, u y, hμ, g.node ▸ f.atom t, ?_, ?_, ?_⟩
    · rw [← g.node]
      exact budget.jump t
    · rw [g.left]
      have he := f.icoLimit hc budget hxt (by linarith)
      rw [budget.left_eq g.start] at he
      exact he
    · rw [g.right]
      have he := f.sideLimit hc budget hty (by linarith)
      rw [budget.left_eq g.stop] at he
      exact he

/-- All three signed comparisons from the same sampled states and the
original sum of the three variation measures. -/
theorem RiemannChart.samples (f : RiemannChart R Ω L K) (h : R.OnProfile u B D)
    (hc : InChart u Ω) (hf : p.Fine (waveControl h) ε)
    {w z k : SignedMeasure Circle}
    (hw : w.totalVariation (↑p.nodes : Set Circle)ᶜ = 0)
    (hz : z.totalVariation (↑p.nodes : Set Circle)ᶜ = 0)
    (hk : k.totalVariation (↑p.nodes : Set Circle)ᶜ = 0)
    (cells : ∀ m ∈ p.nodes, ∃ x t y : ℝ, IntervalCell p (waveControl h) m x t y ∧
      w {m} = R.β (u x) (u y) ∧ z {m} = R.α (u x) (u y) ∧ k {m} = R.k (u x) (u y)) :
    p.Sample w h.acoustic.μw (waveControl h) (2 * L * K ^ 2) ε ∧
    p.Sample z h.acoustic.μz (waveControl h) (2 * L * K ^ 2) ε ∧
    p.Sample k h.μc (waveControl h) (2 * L * K ^ 2) ε := by
  have hb := f.budget h hc
  refine ⟨(component_w h f.w f.dw).sample hc hb hf ?_ hw ?_,
    (component_z h f.z f.dz).sample hc hb hf ?_ hz ?_,
    (component_c h f.contact f.dc).sample hc hb hf ?_ hk ?_⟩
  · intro s
    rw [waveControl, add_apply, add_apply]
    exact le_self_add.trans le_self_add
  · intro m hm
    obtain ⟨x, t, y, g, eq, _⟩ := cells m hm
    exact ⟨x, t, y, g, eq⟩
  · intro s
    rw [waveControl, add_apply, add_apply]
    exact le_add_self.trans le_self_add
  · intro m hm
    obtain ⟨x, t, y, g, _, eq, _⟩ := cells m hm
    exact ⟨x, t, y, g, eq⟩
  · intro s
    rw [waveControl, add_apply]
    exact le_add_self
  · intro m hm
    obtain ⟨x, t, y, g, _, _, eq⟩ := cells m hm
    exact ⟨x, t, y, g, eq⟩

end Sampling
end PeriodicEuler
end
end
