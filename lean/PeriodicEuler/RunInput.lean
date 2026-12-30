-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FromLine
public import PeriodicEuler.Limits
public import PeriodicEuler.FrontConvergence
public import PeriodicEuler.RiemannMeasures

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler

open OneStep Localize FrontConvergence

namespace RunInput

set_option autoImplicit false

/-! # From labelled finite runs to the two limit fields of Lemma 5.2

A row records the fronts of the observed stage, with the same positions and
speeds for the short-time line comparison and the wave measures. At a
multiple jump the component increments telescope in the supplied trace.
The entropy error of a physical sound front is charged individually. -/

/-- The solver bounds on a single exact profile. The two slope magnitudes
are those of the outgoing z and w waves, respectively. -/
structure Exact (F : RiemannSolver) (u : Profile) (a k B C : ℝ) : Prop where
  profile : F.OnProfile u B C
  sound : a = profile.waves.total
  contacts : k = profile.K
  speed : ∀ x, (F.speed (u x))⁻¹ ≤ C
  slopes : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ d e : ℝ, 0 ≤ d ∧ 0 ≤ e ∧ 2 ≤ C * (d + e) ∧
    pressure (u x) - pressure (Function.leftLim u x) =
      e * F.β (Function.leftLim u x) (u x) - d * F.α (Function.leftLim u x) (u x)

variable {F : RiemannSolver} {u : Profile} {a k b l c t B C ε : ℝ}

theorem Exact.exactSound (h : Exact F u a k B C) (one : 1 ≤ C) (le : C ≤ c)
    (q : ℝ) (hv : VarLe (velocity ∘ u) q) (hp : VarLe (pressure ∘ u) q) :
    a ≤ 2 * c * q := by
  rw [h.sound]
  refine le_trans (h.profile.acoustic.exactSound one ?_ ?_ q hv hp)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) hv.1)
  · refine Eventually.of_forall fun z => ?_
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ioc z
    obtain ⟨d, hd, hs⟩ := h.profile.positive
    change |(F.speed (Acoustic.trace u x))⁻¹| ≤ C
    rw [Acoustic.trace_coe h.profile.bv, abs_of_pos (inv_pos.mpr (hd.trans_le (hs x)))]
    exact h.speed x
  · intro x hx
    obtain ⟨d,e,hd,he,hsep,hs⟩ := h.slopes x hx
    apply Acoustic.sound_jump_le one (h.profile.acoustic.balance x hx) _ hd he hsep
    change _ = e * RiemannSolver.jump u F.β x - d * RiemannSolver.jump u F.α x
    rwa [RiemannSolver.jump_coe hx, RiemannSolver.jump_coe hx]

theorem Exact.exactContact (h : Exact F u a k B C) (le : C ≤ c)
    (q : ℝ) (hs : VarLe (entropy ∘ u) q) : k ≤ q + c * a^3 := by
  simp only [h.contacts, h.sound]
  exact (h.profile.exactContact q hs).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right le (pow_nonneg h.profile.acoustic.velocity_varLe.1 3)) _)

/-- The sign is the velocity strength. The family tag is immaterial on
contacts and nonphysical fronts, whose acoustic strengths are zero. -/
def strength (f : Front) : ℝ :=
  match f.kind with
  | .shock σ _ | .rare σ _ _ => σ
  | _ => 0

def contact (f : Front) : ℝ :=
  match f.kind with
  | .contact => |entropy f.right - entropy f.left|
  | _ => 0

theorem sound_eq (f : Front) : f.sound = |strength f| := by
  cases f with
  | mk _ _ _ _ _ kind => cases kind <;> simp [Front.sound, strength]

/-- The extra jump laws beyond the isolated similarity comparison. -/
def JumpLaw (f : Front) (C : ℝ) : Prop :=
  match f.kind with
  | .shock σ _ => |entropy f.right - entropy f.left| ≤ C * |σ|^3
  | .rare _ _ _ => entropy f.right = entropy f.left
  | .contact => velocity f.right = velocity f.left ∧ pressure f.right = pressure f.left
  | .nonphysical _ _ => True

private theorem jump_bounds (f : Front) (valid : f.Valid C ε) (law : JumpLaw f C) (hC : 0 ≤ C) :
    |velocity f.right - velocity f.left| ≤ C * f.sound + f.extra ∧
    |pressure f.right - pressure f.left| ≤ C * f.sound + f.extra ∧
    |entropy f.right - entropy f.left| ≤ contact f + C * f.sound^3 + f.extra := by
  have hd : |velocity f.right - velocity f.left| ≤ dist f.left f.right ∧
      |pressure f.right - pressure f.left| ≤ dist f.left f.right ∧
      |entropy f.right - entropy f.left| ≤ dist f.left f.right := by
    rw [dist_comm, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  cases f with
  | mk x left right v fan kind =>
    cases kind <;>
      simp only [Front.Valid, JumpLaw, contact, Front.sound, Front.extra,
        mul_zero, add_zero, zero_add] at valid law hd ⊢
    · exact ⟨hd.1.trans valid.2.1, hd.2.1.trans valid.2.1, law⟩
    · exact ⟨hd.1.trans valid.2.1, hd.2.1.trans valid.2.1, by simp [law]; positivity⟩
    · simp [law.1, law.2]
    · simpa using hd

structure Row where
  m : ℕ
  front : Fin m → Front
  family : Fin m → Bool

namespace Row

variable (p : Row)

/-- Move the first period of the line window to (0,1] for partition
variation. In particular a front at the seam contributes at 1. -/
def jumps (g : State → ℝ) : List EntropyStep.Jump :=
  List.ofFn fun i : Fin p.m =>
    ⟨periodLift ((p.front i).x : Circle), g (p.front i).right - g (p.front i).left⟩

structure Represents (r : Run) (t start C ε : ℝ) : Prop where
  valid : ∀ i, (p.front i).x ∈ Ico start (start+1) ∧ (p.front i).Valid C ε
  law : ∀ i, JumpLaw (p.front i) C
  sound : ∑ i, (p.front i).sound = r.sound t
  contacts : ∑ i, contact (p.front i) = r.contacts t
  extra : ∑ i, (p.front i).extra ≤ ε
  trace : ∀ (g : State → ℝ) x, x ∈ Icc (0 : ℝ) 1 →
    g (r.profile t x) = g (r.profile t 0) + EntropyStep.Jump.trace (p.jumps g) x

variable {p} {r : Run} {x₀ : ℝ}

theorem Represents.component (h : p.Represents r t x₀ C ε) (g : State → ℝ) :
    VarLe (g ∘ r.profile t) (∑ i, |g (p.front i).right - g (p.front i).left|) := by
  simpa only [EntropyStep.Jump.total, jumps, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    using EntropyStep.Jump.varLe (F := g ∘ r.profile t) (h.trace g)

/-- All three partition bounds follow by summation over this row, including
the cubic entropy changes of sound fronts and the nonphysical errors. -/
theorem Represents.variation (h : p.Represents r t x₀ C ε) (hC : 0 ≤ C) (le : C ≤ c) :
    VarLe (velocity ∘ r.profile t) (c * r.sound t + ε) ∧
    VarLe (pressure ∘ r.profile t) (c * r.sound t + ε) ∧
    VarLe (entropy ∘ r.profile t) (r.contacts t + c * (r.sound t)^3 + ε) := by
  have hj (i) := jump_bounds _ (h.valid i).2 (h.law i) hC
  have hn (i) : 0 ≤ (p.front i).sound := by rw [sound_eq]; exact abs_nonneg _
  have ha : 0 ≤ r.sound t := h.sound ▸ Finset.sum_nonneg (fun i _ => hn i)
  have hs : ∑ i, (C * (p.front i).sound + (p.front i).extra) ≤ c * r.sound t + ε := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.sound]
    exact add_le_add (mul_le_mul_of_nonneg_right le ha) h.extra
  refine ⟨(h.component velocity).weaken ((Finset.sum_le_sum fun i _ => (hj i).1).trans hs),
    (h.component pressure).weaken ((Finset.sum_le_sum fun i _ => (hj i).2.1).trans hs),
    (h.component entropy).weaken ((Finset.sum_le_sum fun i _ => (hj i).2.2).trans ?_)⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h.contacts, ← Finset.mul_sum]
  refine add_le_add (add_le_add le_rfl ?_) h.extra
  refine (mul_le_mul_of_nonneg_left (Compression.sum_cubes_le_cube (fun i _ => hn i)) hC).trans ?_
  rw [h.sound]
  exact mul_le_mul_of_nonneg_right le (pow_nonneg ha 3)

end Row

/-- The half-open lift on which both signed families are compared. -/
def liftAt (z : ℝ) (q : Circle) : ℝ := AddCircle.equivIoc (1 : ℝ) z q

private theorem tv_lift (z : ℝ) (μ : SignedMeasure Circle) :
    μ.totalVariation.real univ ≤ Limits.tv (μ.map (liftAt z)) (Ioc z (z+1)) := by
  let π := fun x : ℝ => (x : Circle)
  have hp : Measurable π := AddCircle.measurable_mk'
  have hl : Measurable (liftAt z) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (1 : ℝ) z).measurable
  let ν := (μ.map (liftAt z)).restrict (Ioc z (z+1))
  have back : ν.map π = μ := by
    apply VectorMeasure.ext
    intro s hs
    unfold ν
    rw [VectorMeasure.map_apply _ hp hs, VectorMeasure.restrict_apply _ measurableSet_Ioc
      (hp hs), VectorMeasure.map_apply _ hl ((hp hs).inter measurableSet_Ioc)]
    congr 1
    ext q
    have mem : liftAt z q ∈ Ioc z (z+1) := (AddCircle.equivIoc 1 z q).property
    have eq : π (liftAt z q) = q := AddCircle.coe_equivIoc (a := z)
    simp only [mem_preimage, mem_inter_iff, mem, eq, and_true]
  have hν : ν.variation univ = (μ.map (liftAt z)).variation (Ioc z (z+1)) := by
    unfold ν
    rw [VectorMeasure.variation_restrict measurableSet_Ioc, Measure.restrict_apply_univ]
  unfold Limits.tv
  simp only [measureReal_def, SignedMeasure.totalVariation_eq_variation]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [← SignedMeasure.totalVariation_eq_variation]
    exact measure_ne_top _ _
  calc
    μ.variation univ = (ν.map π).variation univ := by rw [back]
    _ ≤ (ν.variation.map π) univ := VectorMeasure.variation_map_le _
    _ = _ := by rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ, hν]

def Exact.lift (h : Exact F u a k B C) (z : ℝ) : Limits.Sound
  | true => h.profile.acoustic.μw.map (liftAt z)
  | false => h.profile.acoustic.μz.map (liftAt z)

theorem Exact.mass (h : Exact F u a k B C) (z : ℝ) :
    a ≤ Limits.V (h.lift z) (Ioc z (z+1)) :=
  h.sound.le.trans (add_le_add (tv_lift z h.profile.acoustic.μw)
    (tv_lift z h.profile.acoustic.μz))

/-- Bound the variation of a finite sum of signed atoms even when some
of the positions agree. -/
private theorem tv_atoms {ι : Type} (I : Finset ι) (x v : ι → ℝ) :
    Limits.tv (∑ i ∈ I, VectorMeasure.dirac (x i) (v i)) univ ≤ ∑ i ∈ I, |v i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Limits.tv, SignedMeasure.totalVariation_zero]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    let μ : SignedMeasure ℝ := VectorMeasure.dirac (x i) (v i)
    let ν : SignedMeasure ℝ := ∑ j ∈ I, VectorMeasure.dirac (x j) (v j)
    have tri : (μ + ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := by
      simp only [SignedMeasure.totalVariation_eq_variation]
      exact VectorMeasure.variation_add_le
    have single : μ.totalVariation.real univ = |v i| := by
      simp [μ, measureReal_def, SignedMeasure.totalVariation_eq_variation,
        VectorMeasure.variation_dirac, toReal_eNorm, Real.norm_eq_abs]
    have hle : (μ + ν).totalVariation.real univ ≤
        (μ.totalVariation + ν.totalVariation).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (tri univ)
    refine hle.trans ?_
    rw [measureReal_add_apply, single]
    exact add_le_add le_rfl ih

namespace Row

def weight (p : Row) (f : Bool) (i : Fin p.m) :=
  if p.family i = f then strength (p.front i) else 0

/-- Nonphysical fronts enter the comparison error, with no atom in the
physical wave measures. -/
def lift (p : Row) (z : ℝ) : Limits.Sound :=
  fun f => ∑ i, VectorMeasure.dirac (liftAt z ((p.front i).x : Circle)) (p.weight f i)

theorem Represents.mass {p : Row} {r : Run} {x₀ : ℝ} (h : p.Represents r t x₀ C ε)
    (z : ℝ) (J : Set ℝ) : Limits.V (p.lift z) J ≤ r.sound t := by
  refine (Limits.V_mono _ (subset_univ J)).trans ?_
  unfold Limits.V lift
  refine (add_le_add (tv_atoms _ _ _) (tv_atoms _ _ _)).trans ?_
  rw [← Finset.sum_add_distrib, ← h.sound]
  apply Finset.sum_le_sum
  intro i _
  cases he : p.family i <;> simp [weight, he, sound_eq]

end Row

variable {G : Gas} {base : State} {L : LineSolver G base} {s : ℝ}

/-- Use absolute times for observations and elapsed times for the line
restart. At ordinary times the forward comparison uses this very row. -/
structure Path (L : LineSolver G base) (r : Run) (p : ℝ → Row) (s C ε : ℝ) : Prop where
  rows : ∀ t ∈ Icc s (s+1), (p t).Represents r t (start L) C ε
  small : ∀ τ ∈ Icc (0 : ℝ) 1, Small base (r.profile (s+τ)) L.smallRadius
  timeLip : TimeLip (fun τ => r.profile (s+τ)) (start L) (finish L)
  resolve : ∀ᵐ τ : ℝ, τ ∈ Ioo (0 : ℝ) 1 →
    ∀ V : Flow, L.line V → V 0 = truncate base (r.profile (s+τ)) (start L) (finish L) →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ,
      x ∈ Ioo (start L + shrink L*(τ+h)) (finish L - shrink L*(τ+h)) →
      r.profile (s+(τ+h)) x ≠ V h x → ∃ (i : Fin (p (s+τ)).m) (j : ℤ),
        r.profile (s+(τ+h)) x = ((p (s+τ)).front i).stepAt j h x ∧
        V h x = ((p (s+τ)).front i).exactAt j h x

theorem Path.nonneg {r : Run} {p : ℝ → Row} (h : Path L r p s C ε) : 0 ≤ ε := by
  have hs := h.rows s ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) hs.extra
  unfold Front.extra
  split <;> first | exact le_rfl | exact dist_nonneg

theorem Path.tracking {r : Run} {p : ℝ → Row} (h : Path L r p s C ε) :
    Tracking L (fun τ => r.profile (s+τ)) (fun τ => r.sound (s+τ)) C ε := by
  refine ⟨h.nonneg, h.small, h.timeLip, ?_⟩
  filter_upwards [h.resolve] with τ hτ
  intro ht V hV he
  have row := h.rows (s+τ) ⟨le_add_of_nonneg_right ht.1.le, add_le_add_right ht.2.le _⟩
  exact ⟨_, (p (s+τ)).front, row.valid, row.sound.le, row.extra, hτ ht V hV he⟩

/-- The common pressure primitive, at the reference velocity of the gas. -/
def potential (F : RiemannSolver) (base : State) (p S : ℝ) : ℝ :=
  ∫ q in pressure base..p, (F.speed (velocity base,q,S))⁻¹

/-- Evaluate the primitive only on a closed working box. In particular,
a frozen value outside the entropy range never probes the extension of
the gas law or the sound speed outside that box. -/
def clip (c b x : ℝ) := max (c-b) (min x (c+b))

def localPotential (F : RiemannSolver) (base : State) (b p S : ℝ) : ℝ :=
  potential F base (clip (pressure base) b p) (clip (entropy base) b S)

theorem clip_eq {c b x : ℝ} (h : |x-c| ≤ b) : clip c b x = x := by
  rw [abs_le] at h
  unfold clip
  rw [min_eq_left (by linarith : x ≤ c+b),max_eq_right (by linarith : c-b ≤ x)]

theorem localPotential_eq {b p S : ℝ} (F : RiemannSolver) (base : State)
    (hp : |p - pressure base| ≤ b) (hS : |S - entropy base| ≤ b) :
    localPotential F base b p S = potential F base p S := by
  rw [localPotential,clip_eq hp,clip_eq hS]

theorem localPotential_congr {F F' : RiemannSolver} {base : State} {b : ℝ}
    (hb : 0 ≤ b) (h : Set.EqOn F.speed F'.speed (Metric.closedBall base b)) :
    localPotential F base b = localPotential F' base b := by
  have dist_clip (c y : ℝ) : dist (clip c b y) c ≤ b := by
    rw [Real.dist_eq, abs_le]
    unfold clip
    constructor <;> grind
  funext p S
  unfold localPotential potential
  apply intervalIntegral.integral_congr
  intro q hq
  have hd : dist q (pressure base) ≤ b := by
    have h' := dist_clip (pressure base) p
    rw [Real.dist_eq,abs_le] at h'
    rw [Set.mem_uIcc] at hq
    rw [Real.dist_eq,abs_le]
    grind
  have hm : (velocity base, q, clip (entropy base) b S) ∈ Metric.closedBall base b := by
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le ((dist_self _).le.trans hb) (max_le hd (dist_clip _ _))
  exact congrArg Inv.inv (h hm)

theorem clip_dist (c x : ℝ) {b : ℝ} (hb : 0 ≤ b) : dist (clip c b x) c ≤ b := by
  rw [Real.dist_eq,abs_le]
  unfold clip
  constructor <;> grind

/-- Even a frozen entropy outside the gas chart uses only the speed
on the closed working box. Continuity elsewhere is unnecessary. -/
theorem localPotential_continuous {F : RiemannSolver} {base : State} {b : ℝ}
    (hb : 0 ≤ b) (hc : ContinuousOn F.speed (Metric.closedBall base b))
    (hpos : ∃ c₀ > 0, ∀ y ∈ Metric.closedBall base b, c₀ ≤ F.speed y) (r : ℝ) :
    Continuous (fun p => localPotential F base b p r) := by
  obtain ⟨c₀,hc₀,hfloor⟩ := hpos
  let z (x : ℝ) : State := (velocity base, clip (pressure base) b x, clip (entropy base) b r)
  have hz (x : ℝ) : z x ∈ Metric.closedBall base b := by
    rw [Metric.mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    exact max_le ((dist_self _).le.trans hb) (max_le (clip_dist _ _ hb) (clip_dist _ _ hb))
  have hcont : Continuous z := by unfold z clip; fun_prop
  let g := fun x => (F.speed (z x))⁻¹
  have hg : Continuous g := (hc.comp_continuous hcont hz).inv₀ fun x =>
    (hc₀.trans_le (hfloor _ (hz x))).ne'
  have hp := intervalIntegral.continuous_primitive (μ := volume)
    (fun x y => hg.intervalIntegrable x y) (pressure base)
  have hk : Continuous (fun p => clip (pressure base) b p) := by unfold clip; fun_prop
  apply (hp.comp hk).congr
  intro p
  apply intervalIntegral.integral_congr
  intro q hq
  have hq' : |q - pressure base| ≤ b := by
    have h := clip_dist (pressure base) p hb
    rw [Real.dist_eq,abs_le] at h
    rw [Set.mem_uIcc] at hq
    rw [abs_le]
    grind
  simp only [z,clip_eq hq']

/-- Extend by constants outside the selected lift. Right traces are used
for velocity and pressure and the left trace for the entropy weight. -/
def leftEntropy (u : Profile) (z x : ℝ) : ℝ :=
  entropy (Function.leftLim u (clampAt z (z+1) x))

structure Density where
  W : FiniteMeasure ℝ
  value : ℝ → ℝ → ℝ

def Density.slice (d : Density) (u : Profile) (z : ℝ) : Limits.Slice where
  u x := velocity (u (clampAt z (z+1) x))
  p x := pressure (u (clampAt z (z+1) x))
  S := leftEntropy u z
  W := d.W
  density := d.value

private theorem clamp_cont (z : ℝ) : Continuous (clampAt z (z+1)) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem leftEntropy_left (hu : PeriodBV u) (z x : ℝ) :
    ContinuousWithinAt (leftEntropy u z) (Iic x) x := by
  have ht := continuousWithinAt_leftLim_Iic
    (Acoustic.tendsto_left hu (clampAt z (z+1) x))
  have hm : MapsTo (clampAt z (z+1)) (Iic x) (Iic (clampAt z (z+1) x)) :=
    fun _ hy => clamp_mono _ _ hy
  exact (continuous_snd.comp continuous_snd).continuousAt.comp_continuousWithinAt
    (ht.comp (clamp_cont z).continuousWithinAt hm)

theorem Density.right (d : Density) (hu : PeriodBV u) (z x : ℝ) :
    ContinuousWithinAt (d.slice u z).p (Ici x) x := by
  have hm : MapsTo (clampAt z (z+1)) (Ici x) (Ici (clampAt z (z+1) x)) :=
    fun _ hy => clamp_mono _ _ hy
  exact ((Acoustic.pressure_bv hu).2.1 _).comp (clamp_cont z).continuousWithinAt hm

/-- The remaining one-period inputs before comparison of the two measures.
They concern the pressure chain rule, individual sum and difference laws,
entropy drift, and the passage and change estimates at frozen cuts. -/
structure CutData (F : RiemannSolver) (base : State) (u₀ : Profile)
    (h : Exact F u a k B C) (v : ℕ → Profile) (p : ℕ → Row) (err : ℕ → ℝ)
    (z t H : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  speed : ContinuousOn F.speed (Metric.closedBall base radius)
  floor : ∃ c₀ > 0, ∀ y ∈ Metric.closedBall base radius, c₀ ≤ F.speed y
  exactBox : ∀ x, u x ∈ Metric.closedBall base radius
  approxBox : ∀ᶠ n in atTop, ∀ x, v n x ∈ Metric.closedBall base radius
  exactDensity : Density
  density : ℕ → Density
  frozen : ℕ → Limits.Frozen
  exactSlice : Limits.Comparison (exactDensity.slice u z) (h.lift z)
    (localPotential F base radius) C H 0
  runs : ∀ᶠ n in atTop, Limits.Comparison ((density n).slice (v n) z)
    ((p n).lift z) (localPotential F base radius) C H (err n)
  drift : ∀ᶠ n in atTop, ∀ x, |leftEntropy (v n) z x - leftEntropy u₀ z x| ≤ C*H^3 + err n
  step : ∀ (j : ℕ) x, |leftEntropy u₀ z x - (frozen j).S x| ≤ 1 / ((j : ℝ) + 1)
  track : ∀ j, ∀ m ∈ (frozen j).cuts, Limits.TrackingAt (fun n => (p n).lift z) t m

/-- Pointwise convergence passes to the left traces where the profiles
are continuous. The moving cut will be chosen with both endpoints here. -/
def Points (u : Profile) (v : ℕ → Profile) (x : ℝ) : Prop :=
  Tendsto (fun n => v n x) atTop (𝓝 (u x)) ∧ ContinuousAt u x ∧
    ∀ᶠ n in atTop, ContinuousAt (v n) x

variable {v : ℕ → Profile} {z : ℝ}

private theorem points_ae (hu : PeriodBV u) (hv : ∀ᶠ n in atTop, PeriodBV (v n))
    (ht : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) v atTop u) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ᵐ x : ℝ, Points u (v ∘ ρ) x := by
  obtain ⟨ρ,hρ,ha⟩ := ht.exists_seq_tendsto_ae
  have hb := hρ.tendsto_atTop.eventually hv
  have hc : ∀ᵐ x : ℝ, ∀ n, PeriodBV (v (ρ n)) → ContinuousAt (v (ρ n)) x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : PeriodBV (v (ρ n))
    · exact (Limits.ae_continuous hn).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [ae_tendsto_of_periodic_Icc (F := v ∘ ρ) (hb.mono fun _ h => h.1) hu.1 ha,
    Limits.ae_continuous hu, hc] with x hx he hr
  exact ⟨hx,he,hb.mono fun n hn => hr n hn⟩

private theorem clamped_points (ha : ∀ᵐ x : ℝ, Points u v x) {z : ℝ}
    (hz : Points u v z) (hz' : Points u v (z+1)) :
    ∃ g : Set ℝ, Dense g ∧ Limits.Good g (Ioc z (z+1)) ∧
      (∀ x ∈ Icc z (z+1), Points u v x → x ∈ g) ∧
      ∀ x ∈ g, Points u v (clampAt z (z+1) x) := by
  have hh : z ≤ z+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨{x | Points u v (clampAt z (z+1) x)}, Measure.dense_of_ae (μ := volume) ?_,
    ⟨z, ?_, z+1, ?_, by linarith, rfl⟩,?_, fun _ h => h⟩
  · filter_upwards [ha] with x hx
    change Points u v (max z (min x (z+1)))
    rcases le_total x z with h|h
    · rwa [max_eq_left ((min_le_left _ _).trans h)]
    rcases le_total x (z+1) with h'|h'
    · rwa [min_eq_left h', max_eq_right h]
    · rw [min_eq_right h', max_eq_right hh]
      exact hz'
  · change Points u v (clampAt z (z+1) z)
    rwa [clamp_eq ⟨le_rfl,hh⟩]
  · change Points u v (clampAt z (z+1) (z+1))
    rwa [clamp_eq ⟨hh,le_rfl⟩]
  intro x hx h
  change Points u v (clampAt z (z+1) x)
  rwa [clamp_eq hx]

theorem Points.left {x : ℝ} (h : Points u v x) :
    Tendsto (fun n => Function.leftLim (v n) x) atTop (𝓝 (Function.leftLim u x)) := by
  rw [h.2.1.continuousWithinAt.leftLim_eq]
  exact h.1.congr' (h.2.2.mono fun _ hn => hn.continuousWithinAt.leftLim_eq.symm)

private theorem tracking_subseq {ν : ℕ → Limits.Sound} {m : ℝ}
    (h : Limits.TrackingAt ν t m) {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop) :
    Limits.TrackingAt (ν ∘ ρ) t m := by
  obtain ⟨Λ, μ, D, e, hΛ, ht, hD, he, hb⟩ := h
  exact ⟨Λ ∘ ρ, μ, D, e ∘ ρ, hΛ.comp hρ, ht, hD, he.comp hρ,
    hb.mono fun _ hi => hρ.eventually hi⟩

variable {u₀ : Profile} {p : ℕ → Row} {err : ℕ → ℝ} {H : ℝ}
  {h : Exact F u a k B C}

/-- The further extraction for pointwise convergence preserves the
passage estimates for every cut of every frozen step function. -/
theorem CutData.goodTime (d : CutData F base u₀ h v p err z t H)
    (hu₀ : PeriodBV u₀) (hc : 0 < C) (scale : H ∈ Icc (0 : ℝ) 1)
    (he : Tendsto err atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, 0 ≤ err n)
    (cap : ∀ᶠ n in atTop, ∀ J, Limits.V ((p n).lift z) J ≤ 2*b)
    {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    {g : Set ℝ} (hg : Dense g) (hp : ∀ x ∈ g, Points u (v ∘ ρ) (clampAt z (z+1) x)) :
    Limits.GoodTime g t C H (localPotential F base d.radius) (d.exactDensity.slice u z)
      (fun n => (d.density (ρ n)).slice (v (ρ n)) z) (h.lift z)
      (fun n => (p (ρ n)).lift z) (leftEntropy u₀ z) d.frozen (err ∘ ρ) where
  dense := hg
  positive := hc
  scale := scale
  vanish := he.comp hρ
  nonneg := hρ.eventually hn
  exactSlice := d.exactSlice
  runs := hρ.eventually d.runs
  bounded J _ := ⟨2*b, hρ.eventually (cap.mono fun _ hn' => hn' J)⟩
  velocity x hx := (continuous_fst.tendsto _).comp (hp x hx).1
  pressure x hx := ((continuous_fst.comp continuous_snd).tendsto _).comp (hp x hx).1
  right := d.exactDensity.right h.profile.bv z
  continuous _ r := (localPotential_continuous d.radius_pos.le d.speed d.floor r).continuousAt
  entropy x hx := ((continuous_snd.comp continuous_snd).tendsto _).comp (hp x hx).left
  left x := (leftEntropy_left h.profile.bv z x).sub (leftEntropy_left hu₀ z x)
  drift := hρ.eventually d.drift
  step := d.step
  track j m hm := tracking_subseq (d.track j m hm) hρ

/-- A subsequence for the passage measures, with data on all
open unit period cuts. The convergence set is chosen later.
No convergence of wave variation is required here. -/
def Comparisons (base : State) (u₀ : Profile) (h : Exact F u a k B C)
    (R : ℕ → Run) (p : ℕ → Row) (err : ℕ → ℝ) (t H : ℝ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ z ∈ Ioo (0:ℝ) 1,
    Nonempty (CutData F base u₀ h (fun n => (R (σ n)).profile t)
      (p ∘ σ) (err ∘ σ) z t H)

variable {R : ℕ → Run}

/-- A single subsequence and a common full-measure set of endpoints.
After these are fixed the lifted coordinate and test intervals can be
chosen freely. The clamped comparison set also contains the two ends. -/
theorem Comparisons.extract (d : Comparisons base u₀ h R p err t H)
    (hu₀ : PeriodBV u₀) (hc : 0 < C) (scale : H ∈ Icc (0 : ℝ) 1)
    (he : Tendsto err atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, 0 ≤ err n) (bound : Bounded R b l)
    (bv : ∀ᶠ n in atTop, PeriodBV ((R n).profile t))
    {x₀ : ℝ} (rows : ∀ᶠ n in atTop, (p n).Represents (R n) t x₀ C (err n))
    (conv : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
      (fun n => (R n).profile t) atTop u) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ G : Set ℝ, (∀ᵐ x : ℝ, x ∈ G) ∧
      ∀ z ∈ Ioo (0:ℝ) 1, z ∈ G → ∃ g : Set ℝ, Dense g ∧ Limits.Good g (Ioc z (z+1)) ∧
        (∀ x ∈ Icc z (z+1), x ∈ G → x ∈ g) ∧
        Limits.Prelim g (h.lift z) (fun n => (p (τ n)).lift z) (Limits.factor C H) := by
  obtain ⟨σ,hσ,data⟩ := d
  have hs := hσ.tendsto_atTop
  obtain ⟨ρ,hρ,ha⟩ := points_ae h.profile.bv (hs.eventually bv) (conv.comp hs)
  let v := (fun n => (R (σ n)).profile t) ∘ ρ
  let G := {x | Points u v x ∧ Points u v (x+1)}
  refine ⟨σ ∘ ρ,hσ.comp hρ,G,?_,?_⟩
  · filter_upwards [ha, (measurePreserving_add_right volume 1).quasiMeasurePreserving.ae ha]
      with x hx hx' using ⟨hx,hx'⟩
  intro z hz hG
  obtain ⟨g,hg,hJ,inside,hp⟩ := clamped_points ha hG.1 hG.2
  have cap : ∀ᶠ n in atTop, ∀ J, Limits.V ((p n).lift z) J ≤ 2*b := by
    filter_upwards [rows, bound] with n row bh
    exact fun J => (row.mass z J).trans (bh _ (Nat.le_of_lt_succ ((R n).stage t).isLt)).1
  obtain ⟨cut⟩ := data z hz
  have good := cut.goodTime hu₀ hc scale (he.comp hs) (hs.eventually hn)
    (hs.eventually cap) hρ.tendsto_atTop hg hp
  exact ⟨g,hg,hJ,fun x hx hx' => inside x hx hx'.1,good.prelim⟩

/-- Use the actual stage caps for every lifted interval. The resulting
frequent estimate refers to the original index of the labelled runs. -/
theorem Comparisons.sound (d : Comparisons base u₀ h R p err t H)
    (hu₀ : PeriodBV u₀) (hc : 0 < C) (scale : H ∈ Icc (0 : ℝ) 1)
    (small : 6 * Limits.factor C H ≤ 1) (coeff : 3 * (C + C^3) ≤ c)
    (size : H ≤ coarse c * b) (he : Tendsto err atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, 0 ≤ err n) (bound : Bounded R b l)
    (bv : ∀ᶠ n in atTop, PeriodBV ((R n).profile t))
    {x₀ : ℝ} (rows : ∀ᶠ n in atTop, (p n).Represents (R n) t x₀ C (err n))
    (conv : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
      (fun n => (R n).profile t) atTop u) :
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
      a ≤ (R n).sound t + c * (coarse c * b)^2 * (R n).sound t + δ := by
  obtain ⟨τ,hτ,G,hG,cuts⟩ := d.extract hu₀ hc scale he hn bound bv rows conv
  obtain ⟨z,hz,hz'⟩ := exists_good_time zero_lt_one hG
  obtain ⟨g,hg,hJ,_,prelim⟩ := cuts z hz hz'
  have hpos : 0 ≤ 3*(C+C^3) := by positivity
  have hmul := mul_le_mul coeff (pow_le_pow_left₀ scale.1 size 2) (sq_nonneg _) (hpos.trans coeff)
  apply prelim.sound hg (Limits.factor_nonneg hc.le H) small hJ hτ.tendsto_atTop (h.mass z)
  · exact hτ.tendsto_atTop.eventually (rows.mono fun _ row => row.mass z _)
  unfold Limits.factor
  linarith only [hmul]

/-- Reserve the square of the preliminary constant when choosing the
bootstrap constant. This gives both scalar absorption conditions by
the scale hypothesis alone, uniformly in the initial caps. -/
theorem scales (hc : 1 ≤ C) (le : C ≤ c) (room : (coarse C)^2 ≤ c) (hs : Scale b l c) :
    coarse C * b ∈ Icc (0 : ℝ) 1 ∧ 6 * Limits.factor C (coarse C * b) ≤ 1 ∧
      3 * (C + C^3) ≤ c ∧ coarse C * b ≤ coarse c * b := by
  have hC := zero_le_one.trans hc
  have hb := hs.pos.le
  have hpos := hC.trans le
  have hcb : c * b ≤ 1 := by
    linarith only [hs.small, mul_nonneg hpos hs.nonneg, mul_nonneg hpos hb]
  have h1 : 1 ≤ coarse C := by unfold coarse; nlinarith only [hc]
  have h2 : coarse C ≤ c := (le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0)).trans room
  have h3 : 3 * (C + C^3) ≤ c := by
    have h₁ : C ≤ C^4 := le_self_pow₀ hc (by decide : (4 : ℕ) ≠ 0)
    have h₃ : C^3 ≤ C^4 := pow_le_pow_right₀ hc (by decide : (3 : ℕ) ≤ 4)
    unfold coarse at room
    linarith only [h₁,h₃,room,pow_nonneg hC 4]
  refine ⟨⟨mul_nonneg (zero_le_one.trans h1) hb,
    (mul_le_mul_of_nonneg_right h2 hb).trans hcb⟩, ?_, h3, ?_⟩
  · have hsq : (c*b)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg hpos hb) hcb 2
    have hle := mul_le_mul h3 room (sq_nonneg _) hpos
    unfold Limits.factor
    linarith only [hsq, mul_le_mul_of_nonneg_right hle (sq_nonneg b)]
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC le 2) (by norm_num : (0:ℝ) ≤ 4)) hb

end RunInput

/-- Lower geometric input on one restart interval. The same error
envelope pays for sampling, speed perturbations, nonphysical strength
and the comparison errors. All observations use the same run and row
at absolute time t. The local constant C is distinguished from the
larger bootstrap constant c. -/
structure RunInput {G : Gas} {base : State} (L : LineSolver G base)
    (F : RiemannSolver) (U : Flow) (A K : ℝ → ℝ) (s b l c : ℝ) where
  R : ℕ → Run
  err : ℕ → ℝ
  row : ℕ → ℝ → RunInput.Row
  Ω : Set State
  δ : ℝ
  chart : ℝ
  C : ℝ
  B : ℝ
  labels : PrefixLink.Tracking R err (A s) (K s) b l c Ω δ chart C
  room : (coarse C)^2 ≤ c
  lineConstant : ℝ
  nonneg : 0 ≤ lineConstant
  formula : LineErrorFormula L lineConstant
  small : Small base (U s) L.smallRadius
  patch : L.Patched (U s) (fun τ => U (s+τ))
  initial : Tendsto (fun n => gap 0 1 ((R n).profile s) (U s)) atTop (𝓝 0)
  paths : Bounded R b l → ∀ᶠ n in atTop, RunInput.Path L (R n) (row n) s C (err n)
  exactSlice : ∀ t ∈ Icc s (s+1), RunInput.Exact F (U t) (A t) (K t) B C
  comparison : Bounded R b l → (∀ t ∈ Icc s (s+1), A t ≤ coarse C * b) →
    ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc s (s+1),
      RunInput.Comparisons base (U s) (exactSlice t ht) R (fun n => row n t) err t (coarse C * b)

namespace RunInput

set_option autoImplicit false

variable {G : Gas} {base : State} {L : LineSolver G base} {F : RiemannSolver}
  {U : Flow} {A K : ℝ → ℝ} {s b l c : ℝ}
  (d : RunInput L F U A K s b l c)

theorem spatial_of_le {D : ℝ} (hle : d.C ≤ D) (bound : Bounded d.R b l)
    (t : ℝ) (ht : t ∈ Icc s (s+1)) : Spatial d.R d.err (U t) (A t) D t := by
  have hc := d.labels.constants.one
  have hn := zero_le_one.trans hc
  have paths := d.paths bound
  have var := paths.mono fun n h => (h.rows t ht).variation hn hle
  exact FrontConvergence.spatial d.formula d.nonneg hn d.labels.scale.pos.le
    d.patch d.small le_rfl (paths.mono fun _ h => h.tracking) bound d.labels.vanish
    d.initial ht (var.mono fun _ h => h.1).frequently (var.mono fun _ h => h.2.1).frequently
    ((d.exactSlice t ht).exactSound hc hle)

theorem spatial (bound : Bounded d.R b l) (t : ℝ) (ht : t ∈ Icc s (s+1)) :
    Spatial d.R d.err (U t) (A t) c t :=
  d.spatial_of_le d.labels.constants.le bound t ht

/-- Apply the preliminary estimate with the local solver constant.
This sharper cap also covers the approximate sound by the stage bounds. -/
theorem first (bound : Bounded d.R b l) (t : ℝ) (ht : t ∈ Icc s (s+1)) :
    A t ≤ coarse d.C * b :=
  (d.spatial_of_le le_rfl bound t ht).first (d.exactSlice t ht).profile.bv
    (zero_le_one.trans d.labels.constants.one) d.labels.vanish
    (bound.mono fun n hn => (hn _ (Nat.le_of_lt_succ ((d.R n).stage t).isLt)).1)

/-- The narrower preliminary cap follows from the same spatial data.
Thus the coarser cap supplied to `LocalRuns.limits` is unnecessary. -/
theorem limits (bound : Bounded d.R b l) :
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      GoodLimit d.R d.err (U t) (A t) (K t) b c t := by
  have one := d.labels.constants.one
  have le := d.labels.constants.le
  have paths := d.paths bound
  obtain ⟨scale,small,coeff,size⟩ := scales one le d.room d.labels.scale
  filter_upwards [d.comparison bound (d.first bound)] with t h
  intro ht
  have rows := paths.mono fun n hn => hn.rows t ht
  have bv : ∀ᶠ n in atTop, PeriodBV ((d.R n).profile t) := by
    have ht' : t-s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    filter_upwards [paths] with n hn
    simpa only [add_sub_cancel] using (hn.small _ ht').1
  exact ⟨(h ht).sound d.small.1 (zero_lt_one.trans_le one) scale small coeff size
      d.labels.vanish (paths.mono fun _ hn => hn.nonneg) bound bv rows (d.spatial bound t ht).converge,
    (rows.mono fun _ row => (row.variation (zero_le_one.trans one) le).2.2).frequently,
    (d.exactSlice t ht).exactContact le⟩

/-- Lemma 3.4 for all subintervals and the same measured fronts used
in the unit-time estimates. The spatial set and the subsequence can
depend on the time. Neither choice depends on the tested interval. -/
theorem intervals (bound : Bounded d.R b l) :
    ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc s (s+1),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ G : Set ℝ, (∀ᵐ x : ℝ, x ∈ G) ∧
        ∀ z ∈ Ioo (0:ℝ) 1, z ∈ G → ∀ x ∈ G, ∀ y ∈ G, z ≤ x → x ≤ y → y ≤ z+1 →
        ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
          Limits.Sharp ((d.exactSlice t ht).lift z) ((d.row (τ n) t).lift z) (Ioc x y)
            (3 * Limits.factor d.C (coarse d.C * b)) δ := by
  have one := d.labels.constants.one
  have paths := d.paths bound
  have hc := zero_lt_one.trans_le one
  obtain ⟨scale,small,_,_⟩ := scales one d.labels.constants.le d.room d.labels.scale
  filter_upwards [d.comparison bound (d.first bound)] with t h
  intro ht
  have rows := paths.mono fun n hn => hn.rows t ht
  have bv : ∀ᶠ n in atTop, PeriodBV ((d.R n).profile t) := by
    have ht' : t-s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    filter_upwards [paths] with n hn
    simpa only [add_sub_cancel] using (hn.small _ ht').1
  obtain ⟨τ,hτ,G,hG,cuts⟩ := (h ht).extract d.small.1 hc scale d.labels.vanish
    (paths.mono fun _ hn => hn.nonneg) bound bv rows (d.spatial bound t ht).converge
  refine ⟨τ,hτ,G,hG,?_⟩
  intro z hz hz' x hx y hy hz₀ hxy hz₁ δ hδ
  obtain ⟨g,hg,_,inside,prelim⟩ := cuts z hz hz'
  exact prelim.sharp hg (Limits.factor_nonneg hc.le _) small
    ⟨x,inside x ⟨hz₀,hxy.trans hz₁⟩ hx,y,inside y ⟨hz₀.trans hxy,hz₁⟩ hy,by linarith,rfl⟩ hδ

/-- The fields consumed by `TrackingData.runs`, without any assumed
sharp sound estimate or comparison of total profile variations. -/
def localRuns : LocalRuns U A K s b l c where
  R := d.R
  err := d.err
  Ω := d.Ω
  δ := d.δ
  L := d.chart
  C := d.C
  labels := d.labels
  spatial := d.spatial
  limits bound _ := d.limits bound

include d in
theorem nonempty : Nonempty (LocalRuns U A K s b l c) :=
  ⟨d.localRuns⟩

end RunInput
end PeriodicEuler
end
end
