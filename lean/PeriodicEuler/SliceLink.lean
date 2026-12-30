-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalTimes
public import PeriodicEuler.SignedBalance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler
namespace Sound
open Decay (Piece interval Admissible)
set_option autoImplicit false

/-! The terminal cut in Proposition 3.5 and Corollary 3.7. The strip
coordinate is m for w and -m for z. Reflection changes the location of
a wave and preserves its signed strength. Both cuts put the seam at 1. -/

namespace SliceLink

def wave (w : Bool) (s : ShortLink.Sounds) : SignedMeasure Circle :=
  if w then s.w else s.z

def project (w : Bool) (r : ℝ) : Circle := if w then (r : Circle) else -(r : Circle)

def rep (w : Bool) (q : Circle) : ℝ := periodLift (if w then q else -q)

/-- Physical arcs use the right-continuous trace convention in m. -/
def arc (w : Bool) (I : Piece) : Set Circle :=
  if w then Acoustic.arc I.1 I.2 else Acoustic.arc (-I.2) (-I.1)

variable {r : ℝ} {μ : SignedMeasure Circle}

theorem project_rep (w : Bool) (q : Circle) : project w (rep w q) = q := by
  have he (a : Circle) : (periodLift a : Circle) = a := AddCircle.coe_equivIoc (a := 0)
  cases w <;> simp [project, rep, he]

theorem rep_project (w : Bool) (hr : r ∈ Ioc (0:ℝ) 1) : rep w (project w r) = r := by
  have he : periodLift (r : Circle) = r :=
    AddCircle.equivIoc_coe_of_mem (a := 0) (by simpa using hr)
  cases w <;> simp [project, rep, he]

theorem measurable_rep (w : Bool) : Measurable (rep w) := by
  have h : Measurable periodLift :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable
  cases w
  · exact h.comp measurable_neg
  · exact h

theorem preimage_rep (w : Bool) {s : Set ℝ} (hs : s ⊆ Ioc 0 1) :
    rep w ⁻¹' s = project w '' s := by
  ext q
  constructor
  · exact fun h => ⟨rep w q, h, project_rep w q⟩
  · rintro ⟨x, hx, rfl⟩
    exact show rep w (project w x) ∈ s by rwa [rep_project w (hs hx)]

theorem period (w : Bool) (ν : Measure Circle) :
    (ν.map (rep w)).real (Ioc 0 1) = ν.real univ := by
  have h : rep w ⁻¹' Ioc 0 1 = univ :=
    eq_univ_of_forall fun _ => periodLift_mem _
  rw [map_measureReal_apply (measurable_rep w) measurableSet_Ioc, h]

theorem singular (w : Bool) (μ : SignedMeasure Circle) :
    (μ.toJordanDecomposition.posPart.map (rep w)) ⟂ₘ
      (μ.toJordanDecomposition.negPart.map (rep w)) := by
  obtain ⟨s, hs, hp, hn⟩ := μ.toJordanDecomposition.mutuallySingular
  have proj : Measurable (project w) := by
    have h := (AddCircle.continuous_mk' (1 : ℝ)).measurable
    cases w
    · exact h.neg
    · exact h
  have he : rep w ⁻¹' (project w ⁻¹' s) = s := by
    ext q
    simp only [mem_preimage, project_rep]
  refine ⟨_, proj hs, ?_, ?_⟩
  · rwa [Measure.map_apply (measurable_rep w) (proj hs), he]
  · rwa [Measure.map_apply (measurable_rep w) (proj hs).compl, preimage_compl, he]

private theorem null_singleton {ν : Measure Circle} (h : NoAtoms ν) (q : Circle) : ν {q} = 0 :=
  nonpos_iff_eq_zero.mp (not_lt.mp fun hp => h.not_isAtom _ (Measure.isAtom_singleton_iff.mpr hp))

theorem null_map (w : Bool) {ν : Measure Circle} (h : NoAtoms ν) :
    NullSingletonClass (ν.map (rep w)) := by
  refine ⟨fun x => ?_⟩
  rw [Measure.map_apply (measurable_rep w) (measurableSet_singleton x)]
  refine measure_mono_null ?_ (null_singleton h (project w x))
  intro q hq
  change rep w q = x at hq
  rw [← hq, project_rep]
  exact mem_singleton _

/-- Excluding negative atoms on the chosen period costs a null set. -/
theorem ae_clear (w : Bool) (μ : SignedMeasure Circle) :
    ∀ᵐ r : ℝ, r ∈ Ioc (0:ℝ) 1 → μ.toJordanDecomposition.negPart {project w r} = 0 := by
  let ν := μ.toJordanDecomposition.negPart.map (rep w)
  have hc : {x : ℝ | 0 < ν {x}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (As := fun x : ℝ => {x})
      (fun x => measurableSet_singleton x) (fun _ _ h => disjoint_singleton.mpr h)
  filter_upwards [hc.ae_notMem volume] with x hx
  intro h
  have hz : ν {x} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hx)
  unfold ν at hz
  rwa [Measure.map_apply (measurable_rep w) (measurableSet_singleton x),
    preimage_rep w (singleton_subset_iff.mpr h), image_singleton] at hz

private def half (w : Bool) (I : Piece) : Set ℝ :=
  if w then Ioc I.1 I.2 else Ico I.1 I.2

private theorem measurable_half (w : Bool) (I : Piece) : MeasurableSet (half w I) := by
  cases w
  · exact measurableSet_Ico
  · exact measurableSet_Ioc

private theorem half_arc (w : Bool) (I : Piece) (hI : interval I ⊆ Ioc 0 1) :
    rep w ⁻¹' half w I = arc w I := by
  have sub : half w I ⊆ interval I := by
    cases w
    · exact Ico_subset_Icc_self
    · exact Ioc_subset_Icc_self
  rw [preimage_rep w (sub.trans hI)]
  cases w
  · change (fun x : ℝ => -(x : Circle)) '' Ico I.1 I.2 = Acoustic.arc (-I.2) (-I.1)
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩, AddCircle.coe_neg (1 : ℝ)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, ⟨le_neg.mpr hx.2, neg_lt.mpr hx.1⟩, by simp only [AddCircle.coe_neg, neg_neg]⟩
  · rfl

/-- The closed interval used by the finite selection carries exactly the
physical half-open arc mass when both endpoints avoid atoms. -/
theorem part (w : Bool) (ν : Measure Circle) {I : Piece} (hlt : I.1 < I.2)
    (hI : interval I ⊆ Ioc 0 1) (hl : ν {project w I.1} = 0)
    (hr : ν {project w I.2} = 0) :
    (ν.map (rep w)).real (interval I) = ν.real (arc w I) := by
  have eq (x : ℝ) (hx : x ∈ interval I) :
      ν.map (rep w) {x} = ν {project w x} := by
    rw [Measure.map_apply (measurable_rep w) (measurableSet_singleton x),
      preimage_rep w (singleton_subset_iff.mpr (hI hx)), image_singleton]
  have ha : half w I =ᵐ[ν.map (rep w)] interval I := by
    unfold half
    split
    · exact Ioc_ae_eq_Icc' ((eq _ (left_mem_Icc.mpr hlt.le)).trans hl)
    · exact Ico_ae_eq_Icc' ((eq _ (right_mem_Icc.mpr hlt.le)).trans hr)
  rw [← measureReal_congr ha, map_measureReal_apply (measurable_rep w) (measurable_half w I),
    half_arc w I hI]

theorem parts (w : Bool) (ha : NoAtoms μ.toJordanDecomposition.posPart)
    {I : Piece} (hlt : I.1 < I.2) (hI : interval I ⊆ Ioc 0 1)
    (hl : μ.toJordanDecomposition.negPart {project w I.1} = 0)
    (hr : μ.toJordanDecomposition.negPart {project w I.2} = 0) :
    (μ.toJordanDecomposition.posPart.map (rep w)).real (interval I) =
      μ.toJordanDecomposition.posPart.real (arc w I) ∧
    (μ.toJordanDecomposition.negPart.map (rep w)).real (interval I) =
      μ.toJordanDecomposition.negPart.real (arc w I) :=
  ⟨part w _ hlt hI (null_singleton ha _) (null_singleton ha _), part w _ hlt hI hl hr⟩

theorem signed (w : Bool) (ha : NoAtoms μ.toJordanDecomposition.posPart)
    {I : Piece} (hlt : I.1 < I.2) (hI : interval I ⊆ Ioc 0 1)
    (hl : μ.toJordanDecomposition.negPart {project w I.1} = 0)
    (hr : μ.toJordanDecomposition.negPart {project w I.2} = 0) :
    Decay.signedMass (μ.toJordanDecomposition.posPart.map (rep w))
      (μ.toJordanDecomposition.negPart.map (rep w)) (interval I) = μ (arc w I) := by
  have hm : MeasurableSet (arc w I) := by
    rw [← half_arc w I hI]
    exact measurable_rep w (measurable_half w I)
  obtain ⟨hp, hn⟩ := parts w ha hlt hI hl hr
  rw [Decay.signedMass, hp, hn, μ.apply_eq_posPart_real_sub_negPart_real hm]

variable {G : Gas} {F : RiemannSolver} {u : Profile} {B D : ℝ}

theorem noAtoms (w : Bool) (hs : PhysicalTimes.Simple G F u) (m : F.OnProfile u B D) :
    NoAtoms (wave w (F.sounds u)).toJordanDecomposition.posPart := by
  rw [m.sounds_eq]
  cases w
  · exact (hs.noAtoms m).1
  · exact (hs.noAtoms m).2

/-- The continuity condition on good points in the paper rules out
negative atoms. The point of continuity is in physical coordinates. -/
theorem clear_of_continuous (w : Bool) (hs : PhysicalTimes.Simple G F u)
    (m : F.OnProfile u B D) (hc : ContinuousAt u (if w then r else -r)) :
    (wave w (F.sounds u)).toJordanDecomposition.negPart {project w r} = 0 := by
  let x := if w then r else -r
  have proj : project w r = (x : Circle) := by
    cases w <;> simp [x, project]
  have total : m.acoustic.μw {(x : Circle)} + m.acoustic.μz {(x : Circle)} = 0 := by
    rw [← add_apply, m.acoustic.sum_eq_du, Acoustic.du,
      Acoustic.component_jump m.bv (g := velocity) continuous_fst (Acoustic.velocity_bv m.bv) x,
      show Function.leftLim u x = u x from hc.continuousWithinAt.leftLim_eq, sub_self]
  obtain ⟨hz, hw, _⟩ := hs.atoms m (x : Circle)
  have hzero : wave w (F.sounds u) {(x : Circle)} = 0 := by
    rw [m.sounds_eq]
    cases w
    · change m.acoustic.μz {(x : Circle)} = 0
      linarith only [total, hw, hz]
    · change m.acoustic.μw {(x : Circle)} = 0
      linarith only [total, hw, hz]
  rw [proj]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ (measurableSet_singleton _),
    measureReal_def, null_singleton (noAtoms w hs m), ENNReal.toReal_zero, zero_sub,
    neg_eq_zero] at hzero
  exact hzero

end SliceLink

namespace Tracking
open SliceLink

/-- A terminal hypothesis purely on the solver and the exact net of
the tracking data. Both endpoints of every admissible piece are good. -/
structure SolverSlice (d : Tracking) (F : RiemannSolver) (U : Flow) (w : Bool) (x y : ℝ) : Prop where
  good : ∀ᵐ r : ℝ, d.good x y r
  clear : ∀ r ∈ Ioc (0:ℝ) 1, d.good x y r →
    (wave w (F.sounds (U y))).toJordanDecomposition.negPart {project w r} = 0
  net : ∀ I, Admissible (d.good x y) (Ioc 0 1) I →
    (d.exact y I).net = wave w (F.sounds (U y)) (arc w I)

variable {d : Tracking} {G : Gas} {F : RiemannSolver} {U : Flow} {w : Bool}
  {p : Coefficients} {b k x y B D : ℝ}

/-- Push both parts of the very same solver measure onto the strip cut. -/
def SolverSlice.terminal (h : d.SolverSlice F U w x y) (hs : PhysicalTimes.Simple G F (U y))
    (m : F.OnProfile (U y) B D) (p : Coefficients) (b k : ℝ) :
    Terminal (d.pair p b k x y) 1 (plus (wave w (F.sounds (U y)))) where
  plus := (wave w (F.sounds (U y))).toJordanDecomposition.posPart.map (rep w)
  minus := (wave w (F.sounds (U y))).toJordanDecomposition.negPart.map (rep w)
  posFinite := inferInstance
  negFinite := inferInstance
  noAtoms := null_map w (noAtoms w hs m)
  singular := singular w _
  good := h.good
  signed := by
    intro I hI
    obtain ⟨hlt, hl, hr, hsub⟩ := hI
    exact (h.net I ⟨hlt, hl, hr, hsub⟩).trans
      (signed w (noAtoms w hs m) hlt hsub
        (h.clear _ (hsub (left_mem_Icc.mpr hlt.le)) hl)
        (h.clear _ (hsub (right_mem_Icc.mpr hlt.le)) hr)).symm
  period := period w _

/-- On every admissible closed interval the terminal measures individually
recover the two physical Jordan parts, including for the reflected family. -/
theorem SolverSlice.terminal_parts (h : d.SolverSlice F U w x y)
    (hs : PhysicalTimes.Simple G F (U y)) (m : F.OnProfile (U y) B D)
    (p : Coefficients) (b k : ℝ) {I : Piece} (hI : Admissible (d.good x y) (Ioc 0 1) I) :
    (h.terminal hs m p b k).plus.real (interval I) =
      (wave w (F.sounds (U y))).toJordanDecomposition.posPart.real (arc w I) ∧
    (h.terminal hs m p b k).minus.real (interval I) =
      (wave w (F.sounds (U y))).toJordanDecomposition.negPart.real (arc w I) := by
  obtain ⟨hlt, hl, hr, hsub⟩ := hI
  exact parts w (noAtoms w hs m) hlt hsub
    (h.clear _ (hsub (left_mem_Icc.mpr hlt.le)) hl)
    (h.clear _ (hsub (right_mem_Icc.mpr hlt.le)) hr)

/-- The strengthened edge keeps the original geometry. The terminal
condition now specifies the signed value of every good interval. -/
structure SolverEdge (d : Tracking) (p : Coefficients) (b k x y : ℝ)
    (F : RiemannSolver) (U : Flow) (w : Bool) : Prop where
  geometry : Geometry p (d.pair p b k x y) b k 1
  terminal : d.SolverSlice F U w x y

theorem SolverEdge.edge (h : d.SolverEdge p b k x y F U w)
    (hs : PhysicalTimes.Simple G F (U y)) (m : F.OnProfile (U y) B D) :
    d.Edge p b k x y (plus (wave w (F.sounds (U y)))) :=
  ⟨h.geometry, ⟨SolverSlice.terminal h.terminal hs m p b k⟩⟩

/-- Specialize the two orientations to the pair used by MeasuredTracking. -/
theorem solver_edges {z : Tracking} (hs : PhysicalTimes.Simple G F (U y))
    (m : F.OnProfile (U y) B D) (h : d.SolverEdge p b k x y F U true ∧
      z.SolverEdge p b k x y F U false) :
    d.Edge p b k x y (plus (F.sounds (U y)).w) ∧
      z.Edge p b k x y (plus (F.sounds (U y)).z) :=
  ⟨h.1.edge hs m, h.2.edge hs m⟩

end Tracking
end Sound
end PeriodicEuler
end
end
