-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ArcTransfer
public import PeriodicEuler.InitialFans

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler
namespace StripSampling

set_option autoImplicit false

open Decay (Piece)
open FiniteStrips (Short Upper)
open Sound.SliceLink (arc project wave)
open PrefixLink.CrossingGeometry (Family roster)

/-! Lemma 2.6(i) at the start of a run in Proposition 3.5.
The net and the three masses refer to the same physical half-open arc.
A collapsed strip has empty arc. Its endpoint charge is computed separately
on a singleton, even if that point is a sampling node. -/

def halfOpen (a b : ℝ) (h : b - a ≤ 1) : Arc where
  lift := Ioc a b
  connected := ordConnected_Ioc
  short := fun _ hx _ hy => by linarith only [hx.2, hy.1, h]
  measurable := Acoustic.measurable_arc h

variable {I : Piece} {C ε : ℝ} {W : WaveMass}

def pieceArc (w : Bool) (h : Short I) : Arc :=
  if w then halfOpen I.1 I.2 (by linarith only [h.2])
  else halfOpen (-I.2) (-I.1) (by linarith only [h.2])

theorem carrier_pieceArc (w : Bool) (h : Short I) : (pieceArc w h).carrier = arc w I := by
  cases w <;> rfl

private def pointArc (q : Circle) : Arc where
  lift := {periodLift q}
  connected := ordConnected_singleton
  short := by simp
  measurable := by simp

private theorem carrier_pointArc (q : Circle) : (pointArc q).carrier = {q} := by
  rw [Arc.carrier, pointArc, image_singleton]
  exact congrArg (fun x : Circle => ({x} : Set Circle)) (AddCircle.coe_equivIoc (a := 0))

/-- This bound allows endpoints at nodes and cuts anywhere on the line. -/
theorem upper {m : Sampling.Mesh Circle} {μ ν : PrefixLink.Measures}
    (h : Sampling.SignedSamples m μ ν W C ε) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (w : Bool) (hI : Short I) :
    Upper (ArcTransfer.waves μ w (arc w I)) (ArcTransfer.waves ν w (arc w I))
      ((C * W.size + 4) * ε) := by
  have sound (b : Bool) : Sampling.Comparison (ArcTransfer.sound μ b)
      (ArcTransfer.sound ν b) (arc w I) ((C * W.size + 4) * ε) := by
    rw [← carrier_pieceArc w hI]
    cases b
    · exact h.z.arc hC he _
    · exact h.w.arc hC he _
  refine ⟨(sound w).signed, ?_⟩
  intro a
  cases a with
  | w => exact (sound w).variation
  | z => exact (sound (!w)).variation
  | contact =>
    rw [← carrier_pieceArc w hI]
    exact (h.k.arc hC he _).variation

/-- The positive Jordan atom in physical coordinates. -/
def positive (s : ShortLink.Sounds) (w : Bool) (q : Circle) : ℝ :=
  (wave w s).toJordanDecomposition.posPart.real {q}

theorem positive_le {s t : ShortLink.Sounds} (h : ShortLink.Sampled s t W C ε)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (w : Bool) (q : Circle) :
    positive s w q ≤ positive t w q + (C * W.size + 4) * ε := by
  obtain ⟨m, hw, hz⟩ := h
  have hs : m.Sample (wave w s) (wave w t) W C ε := by
    cases w
    · exact hz
    · exact hw
  have hp := (hs.arc hC he (pointArc q)).positive
  rw [carrier_pointArc] at hp
  exact hp

theorem positive_zero {t : ShortLink.Sounds} {w : Bool}
    (ha : NoAtoms (wave w t).toJordanDecomposition.posPart) (q : Circle) :
    positive t w q = 0 := by
  rw [positive, measureReal_eq_zero_iff (measure_ne_top _ _)]
  exact nonpos_iff_eq_zero.mp (not_lt.mp fun hp =>
    ha.not_isAtom _ (Measure.isAtom_singleton_iff.mpr hp))

variable {F : RiemannSolver} {u : Profile} (p : Sampling.Plan F u) (n : ℕ)

/-- Independent of the fan splitting and of the chosen sampling index. -/
def coeff := p.coeff * p.W.size + 4

theorem positive_atom_le (w : Bool)
    (ha : NoAtoms (wave w (F.sounds u)).toJordanDecomposition.posPart) (q : Circle) :
    positive (F.sounds (p.sample n)) w q ≤ coeff p * p.η n := by
  have hp := positive_le (p.restart n) p.nonneg (p.grid n).grid.positive.le w q
  rw [positive_zero ha q, zero_add] at hp
  exact hp

/-! Read the initial fronts on a physical set. Splitting a fan preserves
both its sum and its total mass. This identifies the strip data even
before any of the newborn fronts have separated in space. -/

open scoped Classical

def selected (s : Set Circle) (l : List Crossings.Front) : Multiset ℝ :=
  roster (l.filter fun f => decide ((f.x : Circle) ∈ s))

private theorem selected_launch {V : Measure Circle} {bad : Set Circle} {η : ℝ}
    (g : Sampling.CircleMesh V bad η) (f : Circle → List ℝ) (s : Set Circle) :
    selected s (InitialFans.launch g f) =
      ∑ q ∈ g.mesh.nodes.filter (· ∈ s), (f q : Multiset ℝ) := by
  let a (q : Circle) : List ℝ := if q ∈ s then f q else []
  have eq : (InitialFans.launch g f).filter (fun e => decide ((e.x : Circle) ∈ s)) =
      InitialFans.launch g a := by
    rw [InitialFans.launch, List.filter_flatMap, InitialFans.launch]
    refine List.flatMap_congr fun i _ => ?_
    by_cases h : (g.lift i : Circle) ∈ s <;>
      simp [a, Crossings.packet, List.filter_map, Function.comp_def, Sampling.CircleMesh.node, h]
  rw [selected, eq, InitialFans.roster_launch, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q ∈ s <;> simp [a, h]

private theorem selected_sums {m : Sampling.Mesh Circle} {μ ν : SignedMeasure Circle}
    (h : m.Sample μ ν W C ε) (s : Set Circle) (hs : MeasurableSet s)
    (v : Circle → Multiset ℝ) (hv : ∀ q, (v q).sum = μ {q})
    (hm : ∀ q, UnitInteractions.mass (v q) = |μ {q}|) :
    (∑ q ∈ m.nodes.filter (· ∈ s), v q).sum = μ s ∧
    UnitInteractions.mass (∑ q ∈ m.nodes.filter (· ∈ s), v q) =
      μ.totalVariation.real s := by
  let t := m.nodes.filter (· ∈ s)
  have sub : (t : Set Circle) ⊆ s := fun _ hx => (Finset.mem_filter.mp hx).2
  have hz : μ.totalVariation (s \ ↑t) = 0 := by
    apply measure_mono_null _ h.supported
    exact fun _ hx hn => hx.2 (Finset.mem_filter.mpr ⟨hn, hx.1⟩)
  have hμ : μ s = μ (↑t : Set Circle) := by
    rw [← μ.of_add_of_sdiff t.measurableSet hs sub, μ.null_of_totalVariation_zero hz, add_zero]
  have ht : μ.totalVariation.real s = μ.totalVariation.real ↑t := by
    apply sub_eq_zero.mp
    rw [← measureReal_sdiff sub t.measurableSet, measureReal_def, hz, ENNReal.toReal_zero]
  have dis : (t : Set Circle).PairwiseDisjoint (fun q => ({q} : Set Circle)) :=
    fun _ _ _ _ hne => disjoint_singleton.mpr hne
  have eq : (↑t : Set Circle) = ⋃ q ∈ t, ({q} : Set Circle) :=
    (biUnion_of_singleton (t : Set Circle)).symm
  rw [hμ, ht, eq, μ.of_biUnion_finset dis (fun q _ => .singleton q),
    measureReal_biUnion_finset dis (fun q _ => .singleton q)]
  let addSum : Multiset ℝ →+ ℝ := ⟨⟨Multiset.sum, by simp⟩, Multiset.sum_add⟩
  let addMass : Multiset ℝ →+ ℝ :=
    ⟨⟨UnitInteractions.mass, by simp [UnitInteractions.mass]⟩, UnitInteractions.mass_add⟩
  change addSum (∑ q ∈ t, v q) = _ ∧ addMass (∑ q ∈ t, v q) = _
  rw [map_sum, map_sum]
  refine ⟨Finset.sum_congr rfl fun q _ => hv q, Finset.sum_congr rfl fun q _ => ?_⟩
  rw [measureReal_def, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_apply_singleton, toReal_eNorm, Real.norm_eq_abs]
  exact hm q

def family (w : Bool) : Family := if w then .fast else .slow

def component (μ : PrefixLink.Measures) : Family → SignedMeasure Circle
  | .fast => μ.w
  | .slow => μ.z
  | .contact => μ.contact

theorem component_family (μ : PrefixLink.Measures) (w : Bool) :
    component μ (family w) = ArcTransfer.sound μ w := by
  cases w <;> rfl

variable {δ : ℝ}

/-- All three families use the same filter on the launch list. For
contacts the measure on the right is the solver's signed μc. -/
theorem initial_selected (hd : 0 < δ) (a : Family) (s : Set Circle) (hs : MeasurableSet s) :
    let v := selected s (p.initialStage n δ a)
    let μ := component (Sampling.packet (p.sampled n)) a
    v.sum = μ s ∧ UnitInteractions.mass v = μ.totalVariation.real s := by
  have h : (p.grid n).mesh.Sample (component (Sampling.packet (p.sampled n)) a)
      (component (Sampling.packet p.exact) a) p.W p.coeff (p.η n) := by
    cases a with
    | fast => exact (p.signed n).w
    | slow => exact (p.signed n).z
    | contact => exact (p.signed n).k
  have atom (q : Circle) :
      p.atom n a q = component (Sampling.packet (p.sampled n)) a {q} := by
    cases a <;> rfl
  simp only [Sampling.Plan.initialStage, selected_launch]
  exact selected_sums h s hs (fun q => ↑(p.pieces n δ a q))
    (fun q => (Multiset.sum_coe _).trans ((p.pieces_sum n hd a q).trans (atom q)))
    (fun q => (p.pieces_output n hd a q).total.trans (congrArg abs (atom q)))

/-- At each sampling node the contact mass is the absolute difference
of the solver's intermediate entropy traces. -/
theorem node_contact_mass (hd : 0 < δ) {j : ℕ} (hj : j ∈ (p.grid n).grid.I) :
    let g := (p.grid n).grid
    UnitInteractions.mass (selected {(p.grid n).node j} (p.initialStage n δ .contact)) =
      |F.k (u (g.cut j)) (u (g.cut (j+1)))| := by
  refine (initial_selected p n hd .contact _ (measurableSet_singleton _)).2.trans ?_
  rw [measureReal_def, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.variation_apply_singleton, toReal_eNorm, Real.norm_eq_abs]
  exact congrArg abs (p.node_atoms n hj).2.1

/-- Read the principal family in the .w slot in either orientation. -/
def data (stage : Family → List Crossings.Front) (w : Bool) (I : Piece) :
    FiniteStrips.Waves where
  net := (selected (arc w I) (stage (family w))).sum
  mass
    | .w => UnitInteractions.mass (selected (arc w I) (stage (family w)))
    | .z => UnitInteractions.mass (selected (arc w I) (stage (family (!w))))
    | .contact => UnitInteractions.mass (selected (arc w I) (stage .contact))

def exactData (w : Bool) (I : Piece) :=
  ArcTransfer.waves (Sampling.packet p.exact) w (arc w I)

theorem data_eq (hd : 0 < δ) (w : Bool) (hI : Short I) :
    data (p.initialStage n δ) w I =
      ArcTransfer.waves (Sampling.packet (p.sampled n)) w (arc w I) := by
  have hs : MeasurableSet (arc w I) := by
    rw [← carrier_pieceArc w hI]
    exact (pieceArc w hI).measurable
  have hw (b : Bool) := initial_selected p n hd (family b) _ hs
  simp only [component_family] at hw
  refine congrArg₂ FiniteStrips.Waves.mk (hw w).1 (funext ?_)
  intro f
  cases f with
  | w => exact (hw w).2
  | z => exact (hw (!w)).2
  | contact => exact (initial_selected p n hd .contact _ hs).2

theorem sampling (hd : 0 < δ) (w : Bool) (hI : Short I) :
    Upper (data (p.initialStage n δ) w I) (exactData p w I) (coeff p * p.η n) := by
  rw [data_eq p n hd w hI]
  exact upper (p.signed n) p.nonneg (p.grid n).grid.positive.le w hI

private theorem twice_positive (v : Multiset ℝ) :
    2 * (v.map (fun r => max r 0)).sum = UnitInteractions.mass v + v.sum := by
  unfold UnitInteractions.mass
  induction v using Multiset.induction_on with
  | empty => simp
  | cons x v ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]
      linarith only [ih]
    · rw [max_eq_left hx, abs_of_nonneg hx]
      linarith only [ih]

/-- Total strength of the positive fronts starting at x, including
the entire fan when its rarefaction was split into many fronts. -/
def defect (stage : Family → List Crossings.Front) (w : Bool) (x : ℝ) : ℝ :=
  ((selected {project w x} (stage (family w))).map (fun r => max r 0)).sum

theorem defect_eq (hd : 0 < δ) (w : Bool) (x : ℝ) :
    defect (p.initialStage n δ) w x = positive (F.sounds (p.sample n)) w (project w x) := by
  let μ := wave w (F.sounds (p.sample n))
  have eq : component (Sampling.packet (p.sampled n)) (family w) = μ := by
    unfold μ
    rw [(p.sampled n).sounds_eq, component_family]
    rfl
  have h := initial_selected p n hd (family w) _ (measurableSet_singleton (project w x))
  rw [eq] at h
  have ht := twice_positive (selected {project w x} (p.initialStage n δ (family w)))
  rw [h.1, h.2, SignedMeasure.totalVariation, measureReal_add_apply,
    μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton _)] at ht
  change ((selected {project w x} (p.initialStage n δ (family w))).map
    (fun r => max r 0)).sum = μ.toJordanDecomposition.posPart.real {project w x}
  linarith only [ht]

/-- The same bound directly on the positive part of the unsplit
Riemann strength. A negative atom can have arbitrary magnitude. -/
theorem atom_le (w : Bool)
    (ha : NoAtoms (wave w (F.sounds u)).toJordanDecomposition.posPart) (q : Circle) :
    max (p.atom n (family w) q) 0 ≤ coeff p * p.η n := by
  have eq : p.atom n (family w) q = wave w (F.sounds (p.sample n)) {q} := by
    rw [(p.sampled n).sounds_eq]
    cases w <;> rfl
  refine le_trans ?_ (positive_atom_le p n w ha q)
  rw [eq, SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ (measurableSet_singleton _)]
  exact max_le (sub_le_self _ measureReal_nonneg) measureReal_nonneg

theorem defect_le (hd : 0 < δ) (w : Bool) (x : ℝ) :
    defect (p.initialStage n δ) w x ≤ positive (F.sounds u) w (project w x) +
      coeff p * p.η n := by
  rw [defect_eq p n hd]
  exact positive_le (p.restart n) p.nonneg (p.grid n).grid.positive.le w _

theorem defect_le_of_noAtoms (hd : 0 < δ) (w : Bool)
    (ha : NoAtoms (wave w (F.sounds u)).toJordanDecomposition.posPart) (x : ℝ) :
    defect (p.initialStage n δ) w x ≤ coeff p * p.η n := by
  rw [defect_eq p n hd]
  exact positive_atom_le p n w ha _

theorem defect_le_of_simple {G : Gas} (hd : 0 < δ) (w : Bool)
    (hs : PhysicalTimes.Simple G F u) (x : ℝ) :
    defect (p.initialStage n δ) w x ≤ coeff p * p.η n :=
  defect_le_of_noAtoms p n hd w (Sound.SliceLink.noAtoms w hs p.exact) x

/-- All integer translates, in the coordinate of this strip. -/
def sampleSet (w : Bool) : Set ℝ :=
  project w ⁻¹' (↑(p.grid n).mesh.nodes : Set Circle)

theorem sample_countable (w : Bool) : (sampleSet p n w).Countable := by
  let r := Sound.SliceLink.rep w
  refine ((p.grid n).mesh.nodes.countable_toSet.biUnion
    (fun q _ => countable_range fun k : ℤ => r q + (k : ℝ))).mono ?_
  intro x hx
  refine mem_iUnion₂.mpr ⟨project w x, hx, ?_⟩
  have he : (r (project w x) : Circle) = (x : Circle) := by
    have h : project w (r (project w x)) = project w x := Sound.SliceLink.project_rep w _
    cases w <;> simpa [project] using h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k • (1 : ℝ) = x - r (project w x) := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, he, sub_self]
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, by linarith only [hk]⟩

/-- The exact readout is also the one used by the terminal transfer.
Different witnesses for the solver bounds give the same measures. -/
theorem exactData_eq {a k B D : ℝ} (h : RunInput.Exact F u a k B D) (w : Bool) :
    exactData p w = ArcTransfer.exactWaves h w := rfl

theorem control_size :
    p.W.size = (F.measurements u).1.total + (F.measurements u).2 := by
  rw [p.exact.measurements_eq]
  change (Sampling.waveControl p.exact).real univ = p.exact.waves.total + p.exact.K
  rw [Sampling.waveControl, measureReal_add_apply, measureReal_add_apply]
  rfl

/-- Choose a common coefficient from a cap on the original sound and
contact masses. No variation of the sampled data enters this cap. -/
theorem coeff_le {M : ℝ} (hm : (F.measurements u).1.total + (F.measurements u).2 ≤ M) :
    coeff p ≤ p.coeff * M + 4 := by
  rw [coeff, control_size]
  exact add_le_add (mul_le_mul_of_nonneg_left hm p.nonneg) le_rfl

end StripSampling

namespace FiniteStrips

/-- Replace just the three sampling fields. The fan tolerance δ can
differ from the mesh tolerance of the plan. -/
def Run.withSampling {F : RiemannSolver} {u : Profile} (R : Run)
    (p : Sampling.Plan F u) (n : ℕ) (δ : ℝ) (w : Bool) : Run :=
  { R with
    sample := StripSampling.sampleSet p n w
    data := StripSampling.data (p.initialStage n δ) w
    defect := StripSampling.defect (p.initialStage n δ) w }

end FiniteStrips

namespace StripSampling

open FiniteStrips (Short Ends Upper Model Run Local Lift Bounds Clear)
open Sound.SliceLink (project wave)

variable {F : RiemannSolver} {u : Profile} (p : Sampling.Plan F u) (n : ℕ)
  {X : Model} {i : ℕ} {e δ : ℝ} {R : Run}

/-- The three sampling conclusions needed by FiniteStrips.Local. -/
structure Fields (X : Model) (i : ℕ) (e : ℝ) (R : Run) : Prop where
  countable : R.sample.Countable
  positive : X.regular i → ∀ x, R.defect x ≤ X.atom i x + X.C * e
  sampling : ∀ J, Short J → Ends (· ∉ R.sample) J →
    Upper (R.data J) (X.exact i J) (X.C * e)

/-- The exact atom is allowed to be nonzero. The error envelope can
also accommodate a run tolerance larger than the actual mesh size. -/
theorem fields (R : Run) (hd : 0 < δ) (w : Bool)
    (cap : coeff p * p.η n ≤ X.C * e)
    (read : ∀ I, Short I → X.exact i I = exactData p w I)
    (atom : X.regular i → ∀ x, positive (F.sounds u) w (project w x) ≤ X.atom i x) :
    Fields X i e (R.withSampling p n δ w) where
  countable := sample_countable p n w
  positive hr x := (defect_le p n hd w x).trans (add_le_add (atom hr x) cap)
  sampling := by
    intro I hI _
    rw [read I hI]
    exact (sampling p n hd w hI).mono cap

/-- In particular, the tracking model uses the zero function for atom.
At simple starts the no-atoms hypothesis follows from SliceLink.noAtoms. -/
theorem fields_of_noAtoms (R : Run) (hd : 0 < δ) (w : Bool)
    (hc : coeff p ≤ X.C) (he : p.η n ≤ e)
    (read : ∀ I, Short I → X.exact i I = exactData p w I)
    (ha : X.regular i → NoAtoms (wave w (F.sounds u)).toJordanDecomposition.posPart)
    (zero : X.regular i → ∀ x, X.atom i x = 0) :
    Fields X i e (R.withSampling p n δ w) := by
  apply fields p n R hd w (mul_le_mul hc he (p.grid n).grid.positive.le X.C_nonneg) read
  intro hr x
  rw [positive_zero (ha hr), zero hr x]

/-- Assembly with the independent strip estimates and boundary accounting. -/
theorem Fields.toLocal (h : Fields X i e R)
    (order : ∀ t, Lift (R.curve t))
    (side : ∀ t n, Antitone (R.right t n))
    (terminal : ∀ x, X.good (i+1) x → R.curve (X.T (i+1)) x = x)
    (bounded : ∀ x, |R.weight (X.T i) x| ≤ X.W)
    (integrable : ∀ x y, IntervalIntegrable (R.weight (X.T i)) volume x y)
    (bounded_end : ∀ x, R.weight (X.T (i+1)) x ≤ X.W)
    (estimates : ∀ I, Short I → Ends (X.good (i+1)) I → Bounds X i R I e)
    (cost : ∀ I, Short I → Ends (X.good (i+1)) I →
      0 ≤ R.source I ∧ 0 ≤ (R.waves I (X.T i)).V ∧ 0 ≤ (R.waves I (X.T (i+1))).V)
    (gap : ∀ x, ∃ r > 0, Clear R.jump r x)
    (boundary : X.regular i → ∀ I, Short I → Ends (X.good (i+1)) I → ∀ d > 0,
      let y := R.slice I (X.T i)
      Ends (Clear R.jump d) y →
      Upper (R.waves I (X.T i)) (R.data (FiniteStrips.shift d y)) (R.defect y.1 + R.defect y.2)) :
    Local X i e R :=
  ⟨order, side, terminal, bounded, integrable, bounded_end, estimates, cost, h.countable,
    gap, h.positive, boundary, h.sampling⟩

end StripSampling
end PeriodicEuler
end
end
