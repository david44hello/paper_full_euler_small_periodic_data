-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.EntropyProduction

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler
namespace EntropySlice
open Budget EntropyProduction

/-! Lemma 2.8, exact solutions. We use the BV chain rule in integrated
form with one control measure for the diffuse derivatives (including
their Cantor parts). On the jump set we use the time projection of
arclength, so the oriented normal times arclength is (-speed, 1) dt.
The period is half open, including the jump at zero. -/

abbrev Position := Ico (0 : ℝ) 1
abbrev Site := ℝ × Position

section Separation

private def wrap (r x : ℝ) : ℝ × ℂ :=
  (r, (Circle.exp (2 * Real.pi * x) : ℂ))

private def embed (z : Site) := wrap z.1 z.2

private theorem embed_measurable : MeasurableEmbedding embed := by
  have : StandardBorelSpace Position := measurableSet_Ico.standardBorel
  apply Measurable.measurableEmbedding
  · unfold embed wrap
    fun_prop
  intro a b h
  refine Prod.ext (congrArg (@Prod.fst ℝ ℂ) h) (Subtype.ext ?_)
  have hp : 0 < 2 * Real.pi := by positivity
  have hi (x : Position) : 2 * Real.pi * (x : ℝ) ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hp.le x.property.1, by simpa using mul_lt_mul_of_pos_left x.property.2 hp⟩
  apply mul_left_cancel₀ hp.ne'
  apply Circle.exp_injOn_Ico (by simp) (hi a.2) (hi b.2)
  exact Subtype.ext (congrArg (@Prod.snd ℝ ℂ) h)

private theorem wrap_test {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Test (fun r x => g (wrap r x)) := by
  constructor
  · change ContDiff ℝ 1 (g ∘ Function.uncurry wrap)
    refine (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp ?_
    change ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.1, Complex.exp (Complex.ofRealCLM (2 * Real.pi * z.2) * Complex.I)))
    fun_prop
  · intro r x
    simp only [wrap, mul_add, mul_one, Circle.exp_add_two_pi]

/-- Periodic tests separate even singular densities at the seam.
Embed the half-open cylinder in a Euclidean space, where we can use
uniqueness of locally integrable functions as distributions. -/
theorem separate {μ ν : Measure Site} {d j : Site → ℝ}
    (hs : μ ⟂ₘ ν) (hd : Integrable d μ) (hj : Integrable j ν)
    (h : ∀ φ, Test φ → (∫ z, φ z.1 z.2 * d z ∂μ) + (∫ z, φ z.1 z.2 * j z ∂ν) = 0) :
    (∀ᵐ z ∂μ, d z = 0) ∧ (∀ᵐ z ∂ν, j z = 0) := by
  classical
  obtain ⟨A, _, hμ, hν⟩ := hs
  let f := A.piecewise j d
  have hfd : f =ᵐ[μ] d := by
    filter_upwards [show ∀ᵐ z ∂μ, z ∉ A by simpa [ae_iff] using hμ] with z hz
    exact piecewise_eq_of_notMem _ _ _ hz
  have hfj : f =ᵐ[ν] j := by
    filter_upwards [show ∀ᵐ z ∂ν, z ∈ A from ae_iff.mpr hν] with z hz
    exact piecewise_eq_of_mem _ _ _ hz
  have hf : Integrable f (μ + ν) :=
    integrable_add_measure.mpr ⟨hd.congr hfd.symm, hj.congr hfj.symm⟩
  have he := embed_measurable
  let _ : Nonempty Site := ⟨(0, ⟨0, le_rfl, zero_lt_one⟩)⟩
  let F := f ∘ he.invFun
  have hF : F ∘ embed = f := funext fun z => congrArg f (he.leftInverse_invFun z)
  have hi : Integrable F ((μ + ν).map embed) :=
    he.integrable_map_iff.mpr (hF.symm ▸ hf)
  have hz : ∀ᵐ y ∂(μ + ν).map embed, F y = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    intro g hg hc
    have hw := he.integrable_map_iff.mp
      (hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hc)
    change Integrable (fun x => g (embed x) • F (embed x)) (μ + ν) at hw
    rw [he.integral_map, integral_add_measure
      (integrable_add_measure.mp hw).1 (integrable_add_measure.mp hw).2]
    refine Eq.trans (congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_))
      (h _ (wrap_test hg))
    · filter_upwards [hfd] with z hz
      exact congrArg (g (embed z) * ·) ((congrFun hF z).trans hz)
    · filter_upwards [hfj] with z hz
      exact congrArg (g (embed z) * ·) ((congrFun hF z).trans hz)
  have hfz : ∀ᵐ z ∂μ + ν, f z = 0 := by
    rw [← hF]
    exact he.ae_map_iff.mp hz
  obtain ⟨hm, hn⟩ := ae_add_measure_iff.mp hfz
  exact ⟨hfd.symm.trans (show f =ᵐ[μ] 0 from hm), hfj.symm.trans (show f =ᵐ[ν] 0 from hn)⟩

end Separation

/-- Countably many graph pieces. A piece crossing the seam may be
split there. Only its measurable parameterization enters integration. -/
structure Curves where
  active : Set (ℝ × ℕ)
  pos : ℝ × ℕ → Position
  measurable : MeasurableSet active
  measurable_pos : Measurable pos

namespace Curves

variable (C : Curves) {s t r : ℝ} {U : Flow}

def point (a : ℝ × ℕ) : Site := (a.1, C.pos a)

def measure (s t : ℝ) : Measure Site :=
  (((volume.restrict (Icc s t)).prod Measure.count).restrict C.active).map C.point

def read (g : Site → ℝ) : ℝ × ℕ → ℝ := C.active.indicator (g ∘ C.point)

/-- Slice the jump measure by Fubini. Absolute integrability on the
graphs supplies summability on almost every time slice. -/
theorem slice {g : Site → ℝ} (hg : Integrable g (C.measure s t)) :
    (∀ᵐ r ∂volume.restrict (Icc s t), Summable (fun n => C.read g (r, n))) ∧
    IntegrableOn (fun r => ∑' n, C.read g (r, n)) (Icc s t) ∧
    (∫ z, g z ∂C.measure s t) = ∫ r in Icc s t, ∑' n, C.read g (r, n) := by
  have hp : Measurable C.point := measurable_fst.prodMk C.measurable_pos
  have hi : Integrable (C.read g) ((volume.restrict (Icc s t)).prod Measure.count) :=
    (integrable_indicator_iff C.measurable).mpr (hg.comp_measurable hp)
  have he : (fun r => ∫ n, C.read g (r, n) ∂Measure.count) =ᵐ[volume.restrict (Icc s t)]
      (fun r => ∑' n, C.read g (r, n)) := by
    filter_upwards [hi.prod_right_ae] with r hr
    simpa [measureReal_def] using integral_countable hr
  refine ⟨hi.prod_right_ae.mono fun _ h => (integrable_count_iff.mp h).of_norm,
    hi.integral_prod_left.congr he, ?_⟩
  rw [measure, integral_map hp.aemeasurable hg.aestronglyMeasurable,
    ← integral_indicator C.measurable]
  exact (integral_prod _ hi).trans (integral_congr_ae he)

/-- On ordinary slices each discontinuity is represented once.
For right-continuous BV profiles these are precisely the jumps. -/
def Covers (U : Flow) (r : ℝ) : Prop :=
  BijOn (fun n => C.pos (r, n)) {n | (r, n) ∈ C.active}
    {x : Position | ¬ ContinuousAt (U r) x}

theorem tsum_read (h : C.Covers U r) (g : Site → ℝ)
    (hc : ∀ x : Position, ContinuousAt (U r) x → g (r, x) = 0) :
    (∑' n, C.read g (r, n)) = ∑' x : Position, g (r, x) := by
  let A := {n | (r, n) ∈ C.active}
  let B := {x : Position | ¬ ContinuousAt (U r) x}
  have ha : Function.support (fun n => C.read g (r, n)) ⊆ A := by
    intro n hn
    exact by_contra fun h' => hn (indicator_of_notMem (show (r, n) ∉ C.active from h') _)
  have hb : Function.support (fun x : Position => g (r, x)) ⊆ B :=
    fun x hx h' => hx (hc x h')
  rw [← tsum_subtype_eq_of_support_subset ha, ← tsum_subtype_eq_of_support_subset hb,
    ← h.equiv.tsum_eq (fun x : B => g (r, x))]
  exact tsum_congr fun n => indicator_of_mem (show (r, n.val) ∈ C.active from n.property) _

end Curves

/-! ### Analytic input

The augmented variables are (v,S) and (u,p). This keeps the BV chain
rule independent of the smoothness of the inverse pressure chart. -/

abbrev Variables := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Observable := Variables → ℝ
abbrev MapBV := ℝ → ℝ → Variables

def observe (W : MapBV) (f : Observable) : ScalarField := fun r x => f (W r x)

def jump (w : ScalarField) (z : Site) :=
  w z.1 z.2 - Function.leftLim (w z.1) z.2

def normal (speed f g : ScalarField) (z : Site) :=
  -speed z.1 z.2 * jump f z + jump g z

def divergence (f g : Observable) (q a b : Variables) :=
  fderiv ℝ f q a + fderiv ℝ g q b

/-- Action of the distributional divergence up to r, with traces. -/
def action (f g φ : ScalarField) (r : ℝ) :=
  pairing f φ r - pairing f φ 0 - weakIntegral f g φ r

structure Diffuse where
  μ : Measure Site
  value : Site → Variables
  dt : Site → Variables
  dx : Site → Variables
  range : Set Variables

def Diffuse.part (D : Diffuse) (f g : Observable) (z : Site) :=
  divergence f g (D.value z) (D.dt z) (D.dx z)

def SmoothOn (K : Set Variables) (f : Observable) :=
  ∀ q ∈ K, ContDiffAt ℝ 1 f q

/-- Integrated BV chain rule for arbitrary C¹ scalar observables of W.
The trace terms implement integration by parts on the slab. The inputs
include the graph representation and traces for the jump part, and
the precise representative and two vector densities for the diffuse
part. No conservation law is imposed here. -/
structure BVChain (W : MapBV) (C : Curves) (speed : ScalarField) (D : Diffuse) (s t : ℝ) :
    Prop where
  singular : D.μ ⟂ₘ C.measure s t
  inside : ∀ᵐ z ∂D.μ, D.value z ∈ D.range
  formula : ∀ f g, SmoothOn D.range f → SmoothOn D.range g →
    let u := observe W f
    let v := observe W g
    Integrable (D.part f g) D.μ ∧ Integrable (normal speed u v) (C.measure s t) ∧
      ∀ φ, Test φ → action u v φ t - action u v φ s =
        (∫ z, φ z.1 z.2 * D.part f g z ∂D.μ) +
        (∫ z, φ z.1 z.2 * normal speed u v z ∂C.measure s t)

variable {G : Gas} {U : Flow} {C : Curves} {D : Diffuse} {speed : ScalarField} {s t : ℝ}

/-- Conservation identifies both the diffuse and jump equations by
uniqueness of distributions and mutual singularity. -/
theorem BVChain.conserved {W : MapBV} (h : BVChain W C speed D s t) {f g : Observable}
    (hf : SmoothOn D.range f) (hg : SmoothOn D.range g)
    (hs : Conserves (observe W f) (observe W g) s)
    (ht : Conserves (observe W f) (observe W g) t) :
    (∀ᵐ z ∂D.μ, D.part f g z = 0) ∧
    (∀ᵐ z ∂C.measure s t, normal speed (observe W f) (observe W g) z = 0) := by
  obtain ⟨hi, hj, hw⟩ := h.formula f g hf hg
  apply separate h.singular hi hj
  intro φ hφ
  rw [← hw φ hφ, action, action, ht φ hφ, hs φ hφ, sub_self, sub_self, sub_self]

/-! ### Thermodynamic cancellation -/

def lift (G : Gas) (y : State) : Variables :=
  ((G.volumeAt y, entropy y), velocity y, pressure y)

def augment (G : Gas) (U : Flow) : MapBV := fun r x => lift G (U r x)

def V : Observable := fun q => q.1.1
def S : Observable := fun q => q.1.2
def u : Observable := fun q => q.2.1
def p : Observable := fun q => q.2.2
def E (G : Gas) : Observable := fun q => G.energy q.1 + q.2.1 ^ 2 / 2
def T (G : Gas) (q : Variables) := deriv (fun y => G.energy (q.1.1, y)) q.1.2

/-- Conditions on the compact range used in the BV chain rule. The
pressure identity is needed only at diffuse precise values. -/
structure Thermo (G : Gas) (D : Diffuse) : Prop where
  smooth : ∀ q ∈ D.range, ContDiffAt ℝ 1 G.energy q.1
  positive : ∀ q ∈ D.range, 0 < T G q
  chart : ∀ᵐ z ∂D.μ, G.p (V (D.value z)) (S (D.value z)) = p (D.value z)

/-- The Gibbs differential, with pressure defined as minus the volume
derivative and temperature as the entropy derivative. -/
theorem internalEnergy {q : Variables}
    (he : DifferentiableAt ℝ G.energy q.1) (hp : G.p (V q) (S q) = p q) (a : Variables) :
    fderiv ℝ G.energy q.1 a.1 = T G q * S a - p q * V a := by
  let L := fderiv ℝ G.energy q.1
  have hd : HasFDerivAt G.energy L q.1 := he.hasFDerivAt
  have hv : HasDerivAt (fun x => (x, q.1.2)) (1, 0) q.1.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hs : HasDerivAt (fun y => (q.1.1, y)) (0, 1) q.1.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h₁ : p q = -L (1, 0) :=
    hp.symm.trans (congrArg Neg.neg (hd.comp_hasDerivAt_of_eq _ hv rfl).deriv)
  have h₂ : T G q = L (0, 1) := (hd.comp_hasDerivAt_of_eq _ hs rfl).deriv
  have ha : a.1 = V a • ((1, 0) : ℝ × ℝ) + S a • ((0, 1) : ℝ × ℝ) := by simp [V, S]
  change L a.1 = _
  rw [ha, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h₁, h₂]
  ring

/-- Differentiate the kinetic energy and pressure flux by the product
rule. The result holds for arbitrary vector densities a and b. -/
theorem energyDifferential {q : Variables} (he : DifferentiableAt ℝ G.energy q.1)
    (hp : G.p (V q) (S q) = p q) (a b : Variables) :
    divergence (E G) (fun y => p y * u y) q a b =
      T G q * S a - p q * V a + u q * u a + u q * p b + p q * u b := by
  have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst
  have hP := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd
  have hE := (he.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).add
    ((hu.mul hu).mul_const (2 : ℝ)⁻¹)
  unfold divergence E p u
  simp only [sq, div_eq_mul_inv]
  refine (congrArg₂ (· + ·) (DFunLike.congr_fun hE.fderiv a)
    (DFunLike.congr_fun (hP.mul hu).fderiv b)).trans ?_
  change fderiv ℝ G.energy q.1 a.1 + 2⁻¹ * (u q * u a + u q * u a) +
    (p q * u b + u q * p b) = _
  rw [internalEnergy he hp a]
  unfold u p
  ring

theorem cancel {q a b : Variables} (he : DifferentiableAt ℝ G.energy q.1)
    (hp : G.p (V q) (S q) = p q) (ht : 0 < T G q)
    (hm : divergence V (fun y => -u y) q a b = 0)
    (hu : divergence u p q a b = 0)
    (hE : divergence (E G) (fun y => p y * u y) q a b = 0) :
    divergence S (fun _ => 0) q a b = 0 := by
  have hv := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hw := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  rw [energyDifferential he hp] at hE
  unfold divergence V u at hm
  unfold divergence u p at hu
  replace hm := (congrArg₂ (· + ·) (DFunLike.congr_fun hv.fst.fderiv a)
    (DFunLike.congr_fun hw.fst.neg.fderiv b)).symm.trans hm
  rw [hw.fst.fderiv, hw.snd.fderiv] at hu
  change V a + -u b = 0 at hm
  change u a + p b = 0 at hu
  unfold divergence S
  rw [hv.snd.fderiv, fderiv_const_apply]
  change S a + 0 = 0
  rw [add_zero]
  apply (mul_eq_zero.mp (show T G q * S a = 0 by
    linear_combination hE + p q * hm - u q * hu)).resolve_left ht.ne'

/-- On a small state ball the gas hypotheses supply all thermodynamic
inputs. The range may be the lifted ball itself. -/
theorem exists_thermo {base : State} (h : G.Regular base) :
    ∃ δ > 0, ∀ D : Diffuse, D.range ⊆ lift G '' Metric.closedBall base δ →
      (∀ᵐ z ∂D.μ, D.value z ∈ D.range) → Thermo G D := by
  obtain ⟨K, hK, _, he, _, hsign, hinv⟩ := h.localLaw
  have hn : ∀ᶠ y in 𝓝 base, (lift G y).1 ∈ K ∧
      G.p (V (lift G y)) (S (lift G y)) = p (lift G y) := by
    filter_upwards [(continuousAt_snd (p := base)).tendsto.eventually hinv] with y hy
    exact ⟨hy.1, hy.2.2⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨δ, hδ, fun D hD hmem => ?_⟩
  have aux (q) (hq : q ∈ D.range) : q.1 ∈ K ∧ G.p (V q) (S q) = p q := by
    obtain ⟨y, hy, rfl⟩ := hD hq
    exact hsub hy
  exact ⟨fun q hq => (he.contDiffAt (hK.mem_nhds (aux q hq).1)).of_le (by simp),
    fun q hq => (hsign _ (aux q hq).1).1, hmem.mono fun _ hz => (aux _ hz).2⟩

theorem Thermo.smooth_energy (h : Thermo G D) : SmoothOn D.range (E G) := by
  intro q hq
  exact ((h.smooth q hq).comp q (f := Prod.fst) contDiffAt_fst).add
    (show ContDiffAt ℝ 1 (fun y : Variables => y.2.1 ^ 2 / 2) q by fun_prop)

namespace BVChain

variable (h : BVChain (augment G U) C speed D s t)
include h

/-- The weak Euler laws imply zero diffuse entropy production, also
for derivatives singular with respect to spacetime volume. -/
theorem diffuse_zero (gas : Thermo G D) (hs : Balance G U s) (ht : Balance G U t) :
    ∀ᵐ z ∂D.μ, D.part S (fun _ => 0) z = 0 := by
  have hm := h.conserved (f := V) (g := fun y => -u y)
    (by intro q _; unfold V; fun_prop) (by intro q _; unfold u; fun_prop) hs.1 ht.1
  have hu := h.conserved (f := u) (g := p)
    (by intro q _; unfold u; fun_prop) (by intro q _; unfold p; fun_prop) hs.2.1 ht.2.1
  have hE := h.conserved (f := E G) (g := fun y => p y * u y)
    gas.smooth_energy (by intro q _; unfold p u; fun_prop) hs.2.2.1 ht.2.2.1
  filter_upwards [h.inside, gas.chart, hm.1, hu.1, hE.1] with z hz hp h₁ h₂ h₃
  exact cancel ((gas.smooth _ hz).differentiableAt (by simp)) hp (gas.positive _ hz) h₁ h₂ h₃

/-- The distributional time derivative of the actual entropy is
carried by the graphs with density minus speed times right-minus-left
entropy. A stationary contact contributes zero regardless of its jump. -/
theorem entropy_measure (gas : Thermo G D) (hs : Balance G U s) (ht : Balance G U t) :
    let ρ := fun z : Site => (Shocks.ofFlow U speed).density z.1 z.2
    Integrable ρ (C.measure s t) ∧ ∀ φ, Test φ →
      action (field U entropy) (fun _ _ => 0) φ t -
      action (field U entropy) (fun _ _ => 0) φ s =
        ∫ z, φ z.1 z.2 * ρ z ∂C.measure s t := by
  obtain ⟨_, hi, hw⟩ := h.formula S (fun _ => 0)
    (by intro q _; unfold S; fun_prop) (fun _ _ => contDiffAt_const)
  have hj : normal speed (observe (augment G U) S) (observe (augment G U) (fun _ => 0)) =
      fun z => (Shocks.ofFlow U speed).density z.1 z.2 := by
    funext z
    have hz : jump (observe (augment G U) (fun _ => 0)) z = 0 := by
      unfold jump
      exact sub_eq_zero.mpr (leftLim_eq_of_tendsto tendsto_const_nhds).symm
    rw [normal, hz, add_zero]
    rfl
  rw [hj] at hi hw
  refine ⟨hi, fun φ hφ => (hw φ hφ).trans ?_⟩
  have hz : (∫ z, φ z.1 z.2 * D.part S (fun _ => 0) z ∂D.μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.diffuse_zero gas hs ht] with z hz
    exact mul_eq_zero_of_right _ hz
  rw [hz, zero_add]

theorem increment (gas : Thermo G D) (hs : Balance G U s) (ht : Balance G U t) :
    periodEntropy U t - periodEntropy U s =
      ∫ z, (Shocks.ofFlow U speed).density z.1 z.2 ∂C.measure s t := by
  have hw := (h.entropy_measure gas hs ht).2 (fun _ _ => 1)
    ⟨contDiff_const, fun _ _ => rfl⟩
  simpa [action, pairing, weakIntegral, field, periodEntropy] using hw

end BVChain

/-! ### From the graphs to the two budget indexings -/

namespace Curves

variable (C : Curves)

/-- Natural-number indexing used in finite continuation. Inactive
indices have zero strength and zero entropy jump. -/
def shocks (U : Flow) (speed : ScalarField) : Shocks ℕ where
  strength r n := C.read (fun z => (Shocks.ofFlow U speed).strength z.1 z.2) (r, n)
  speed r n := speed r (C.pos (r, n))
  jump r n := C.read (fun z => (Shocks.ofFlow U speed).jump z.1 z.2) (r, n)

theorem density_eq (r : ℝ) (n : ℕ) :
    (C.shocks U speed).density r n =
      C.read (fun z => (Shocks.ofFlow U speed).density z.1 z.2) (r, n) := by
  by_cases ha : (r, n) ∈ C.active
  · simp only [Shocks.density, shocks, read, indicator_of_mem ha]
    rfl
  · simp [Shocks.density, shocks, read, ha]

theorem rate_eq {r : ℝ} (h : C.Covers U r) :
    (C.shocks U speed).rate r = (Shocks.ofFlow U speed).rate r := by
  unfold Shocks.rate
  simp_rw [C.density_eq]
  apply C.tsum_read h
  intro x hx
  have hc : ContinuousAt (field U entropy r) (x : ℝ) := continuous_snd.snd.continuousAt.comp hx
  simp [Shocks.density, Shocks.ofFlow, leftLim_eq_of_tendsto
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (x : ℝ))))]

theorem cubes_eq {r : ℝ} (h : C.Covers U r) :
    (C.shocks U speed).cubes r = (Shocks.ofFlow U speed).cubes r := by
  let g := fun z : Site => |(Shocks.ofFlow U speed).strength z.1 z.2| ^ 3
  refine Eq.trans (b := ∑' n, C.read g (r, n)) (tsum_congr ?_) (C.tsum_read h g ?_)
  · intro n
    by_cases ha : (r, n) ∈ C.active <;> simp [shocks, read, g, ha]
  · intro x hx
    have hc : ContinuousAt (field U velocity r) (x : ℝ) := continuous_fst.continuousAt.comp hx
    simp [g, Shocks.ofFlow, leftLim_eq_of_tendsto
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (x : ℝ))))]

end Curves

namespace BVChain

variable (h : BVChain (augment G U) C speed D s t)
include h

/-- Countable graph version. -/
theorem indexed (gas : Thermo G D) (hs : Balance G U s) (ht : Balance G U t) :
    (∀ᵐ r ∂volume.restrict (Icc s t), Summable ((C.shocks U speed).density r)) ∧
    IntegrableOn (C.shocks U speed).rate (Icc s t) ∧
    (C.shocks U speed).ChainRule U s t := by
  obtain ⟨ha, hi, he⟩ := C.slice (h.entropy_measure gas hs ht).1
  unfold Shocks.ChainRule Shocks.rate
  simp_rw [show (C.shocks U speed).density = _ from
    funext fun r => funext fun n => C.density_eq (U := U) (speed := speed) r n]
  exact ⟨ha, hi, (h.increment gas hs ht).trans he⟩

/-- Exact integrated entropy production in the notation of the budget,
including the seam and both time traces. -/
theorem chainRule (gas : Thermo G D) (hs : Balance G U s) (ht : Balance G U t)
    (cover : ∀ᵐ r ∂volume.restrict (Icc s t), C.Covers U r) :
    IntegrableOn (Shocks.ofFlow U speed).rate (Icc s t) ∧
    (Shocks.ofFlow U speed).ChainRule U s t := by
  obtain ⟨_, hi, he⟩ := h.indexed gas hs ht
  have hr : (C.shocks U speed).rate =ᵐ[volume.restrict (Icc s t)] (Shocks.ofFlow U speed).rate :=
    cover.mono fun _ hx => C.rate_eq hx
  exact ⟨hi.congr hr, Eq.trans he (integral_congr_ae hr)⟩

end BVChain

/-- For graph-indexed shocks, measurability comes from the spatial
derivative of velocity. The cubic estimate gives summability. -/
theorem BVChain.cubes_measurable (h : BVChain (augment G U) C speed D s t)
    (hsum : ∀ᵐ r ∂volume.restrict (Icc s t),
      Summable (fun n => |(C.shocks U speed).strength r n| ^ 3)) :
    AEStronglyMeasurable (C.shocks U speed).cubes (volume.restrict (Icc s t)) := by
  have hi := (h.formula (fun _ => 0) u (fun _ _ => contDiffAt_const)
    (by intro q _; unfold u; fun_prop)).2.1
  have hj : normal speed (observe (augment G U) (fun _ => 0)) (observe (augment G U) u) =
      jump (field U velocity) := by
    funext z
    have hz : jump (observe (augment G U) (fun _ => 0)) z = 0 := by
      unfold jump
      exact sub_eq_zero.mpr (leftLim_eq_of_tendsto tendsto_const_nhds).symm
    rw [normal, hz, mul_zero, zero_add]
    rfl
  rw [hj] at hi
  have hp : Measurable C.point := measurable_fst.prodMk C.measurable_pos
  have hi' : Integrable (C.read (jump (field U velocity)))
      ((volume.restrict (Icc s t)).prod Measure.count) :=
    (integrable_indicator_iff C.measurable).mpr (hi.comp_measurable hp)
  let F := fun a : ℝ × ℕ => |(C.shocks U speed).strength a.1 a.2| ^ 3
  have hm : AEStronglyMeasurable F ((volume.restrict (Icc s t)).prod Measure.count) := by
    have hc : Continuous (fun b : ℝ => |max (-b) 0| ^ 3) := by fun_prop
    apply (hc.comp_aestronglyMeasurable hi'.aestronglyMeasurable).congr
    refine Eventually.of_forall fun a => ?_
    by_cases ha : a ∈ C.active <;>
      simp [F, Curves.shocks, Curves.read, ha, jump, Shocks.ofFlow, neg_sub, Curves.point]
  apply hm.integral_prod_right'.congr
  filter_upwards [hsum] with r hr
  have hf : Integrable (fun n => F (r, n)) Measure.count := integrable_count_iff.mpr hr.norm
  simpa [F, measureReal_def, Shocks.cubes] using integral_countable hf

/-- Both parts of the finite-interval production input with the same
countable indexing as the curve decomposition. -/
theorem BVChain.production_indexed (h : BVChain (augment G U) C speed D s t)
    (gas : Thermo G D) (hs : Balance G U s) (ht : Balance G U t)
    {Ω : Set State} {c B : ℝ} (law : ProductionLaw G Ω c B) (hΩ : IsClosed Ω)
    (slices : ∀ᵐ r ∂volume.restrict (Icc s t), PhysicalSlice G Ω U speed r) :
    (C.shocks U speed).OnInterval c s t ∧ (C.shocks U speed).ChainRule U s t := by
  obtain ⟨ha, hi, he⟩ := h.indexed gas hs ht
  have bound : ∀ᵐ r ∂volume.restrict (Icc s t), ∀ n,
      c * |(C.shocks U speed).strength r n| ^ 3 ≤ (C.shocks U speed).density r n := by
    filter_upwards [slices] with r hr
    intro n
    rw [C.density_eq]
    by_cases hn : (r, n) ∈ C.active
    · simpa only [Curves.shocks, Curves.read, indicator_of_mem hn, Function.comp_apply,
        Curves.point] using (law.pointwise hΩ hr).2 (C.pos (r, n))
    · simp [Curves.shocks, Curves.read, hn]
  refine ⟨⟨law.positive, h.cubes_measurable ?_, hi, ha.and bound⟩, he⟩
  filter_upwards [ha, bound] with r hsum hb
  exact Summable.of_nonneg_of_le (fun _ => pow_nonneg (abs_nonneg _) _)
    (fun n => (le_inv_mul_iff₀ law.positive).mpr (hb n)) (hsum.mul_left c⁻¹)

/-- Production for the actual flow, indexed by position in one period. -/
theorem BVChain.production (h : BVChain (augment G U) C speed D s t)
    (gas : Thermo G D) (hs : Balance G U s) (ht : Balance G U t)
    (cover : ∀ᵐ r ∂volume.restrict (Icc s t), C.Covers U r)
    {Ω : Set State} {c B : ℝ} (law : ProductionLaw G Ω c B) (hΩ : IsClosed Ω)
    (slices : ∀ᵐ r ∂volume.restrict (Icc s t), PhysicalSlice G Ω U speed r) :
    (Shocks.ofFlow U speed).OnInterval c s t ∧ (Shocks.ofFlow U speed).ChainRule U s t := by
  obtain ⟨hi, he⟩ := h.chainRule gas hs ht cover
  have hm := (h.production_indexed gas hs ht law hΩ slices).1.measurable
  exact ⟨law.onInterval hΩ slices (hm.congr (cover.mono fun _ hr => C.cubes_eq hr)) hi, he⟩

end EntropySlice
end PeriodicEuler
end
end
