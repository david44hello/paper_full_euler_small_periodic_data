-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ArcRuns
public import PeriodicEuler.PhysicalTimes

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler
open EntropySlice (Curves Diffuse BVChain augment lift)

/-- The BV input uses one set of jump graphs and speeds. The full slab starts
at zero for weak balance. Each smaller slab can use its own diffuse measure,
with range in the same gas chart. -/
structure WindowSlicing (G : Gas) (F : RiemannSolver) (U : Flow) (Ω : Set State)
    (p : Parameters) (x T : ℝ) where
  large : ℝ
  B : ℝ
  J : ℝ
  M : ℝ
  d : ℝ
  e : PhysicalTimes.Local G F Ω p.c large B J M d
  speed : ScalarField
  graphs : Curves
  D : Diffuse
  slicing : PhysicalTimes.Slicing (augment G U) U graphs speed D (x+T)
  range : D.range ⊆ lift G '' Ω
  subinterval : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∃ D' : Diffuse,
    D'.range ⊆ lift G '' Ω ∧ BVChain (augment G U) graphs speed D' (x+s) (x+t)

variable {G : Gas} {F : RiemannSolver} {U : Flow} {Ω : Set State}
  {p : Parameters} {x T a k V : ℝ}

/-- Push a putative atom back through the involution. -/
theorem WaveMass.noAtoms_mirror {ν : WaveMass} (h : NoAtoms (ν : Measure Circle)) :
    NoAtoms (ν.mirror : Measure Circle) := by
  constructor
  intro s a
  have atom : Measure.IsAtom ((ν : Measure Circle).map Neg.neg) s := a
  apply h.not_isAtom (Neg.neg ⁻¹' s)
  refine ⟨measurable_neg a.measurableSet,?_,?_⟩
  · rw [← measurableEmbedding_neg.map_apply]
    exact atom.pos
  intro t ht _
  have sub : Neg.neg ⁻¹' t ⊆ s := by
    intro x hx
    have := ht hx
    simpa only [Set.mem_preimage,neg_neg] using this
  have eq : Neg.neg ⁻¹' (Neg.neg ⁻¹' t) = t := by ext; simp
  simpa only [measurableEmbedding_neg.map_apply,eq] using atom.measure_eq_zero_or_eq sub

/-- Use one terminal time for both sound families. The reflected
coordinate preserves each atom's sign and the total variation. -/
def PairRuns.ofSimple {t r B d κ P : ℝ}
    (i : F.OnProfile (U t) B d) (j : F.OnProfile (U r) B d)
    (hi : PhysicalTimes.Simple G F (U t)) (hj : PhysicalTimes.Simple G F (U r))
    (hb : WaveBounds (soundMass (F.W U)) (F.K U) a k r)
    (runs : ∀ z, ArcRuns p (stripMeasure z i.acoustic) (stripMeasure z j.acoustic) κ P V) :
    PairRuns p U (F.W U) t r κ P V a where
  initial := i.acoustic
  terminal := j.acoustic
  matchW := i.W_eq
  signZ := (hj.strengths j).2
  signW := (hj.strengths j).1
  amount := by
    have h : (F.W U r).total ≤ a := hb.1
    rw [j.W_eq] at h
    exact h
  atomless := by
    intro z
    cases z
    · exact (hi.noAtoms i).2
    · change NoAtoms (Sampling.Part.positive.mass (i.acoustic.μz.map Neg.neg) : Measure Circle)
      rw [Sampling.Part.mass_map_neg]
      exact WaveMass.noAtoms_mirror (ν := Sampling.Part.positive.mass i.acoustic.μz) (hi.noAtoms i).1
  strips := runs

namespace WindowSlicing

variable {base : State} {L : LineInput G base} {u : Profile} {R : Set ℝ}
  (w : WindowSlicing G F U Ω p x T)
  (mx : MaximalFlow L u U R) (states : LineRange L Ω) (initial : ∀ y, u y ∈ Ω)
  (hx : 0 ≤ x) (hT : 0 < T) (valid : ∀ s ∈ Icc (0:ℝ) T, RegularTime G U (x+s))

include mx states initial hx hT valid in
/-- Reachability of the right endpoint gives weak balance and the state
range all the way back to zero, including the part before the window. -/
theorem slices :
    ∀ᵐ r : ℝ, r ∈ Icc x (x+T) →
      EntropyProduction.PhysicalSlice G Ω U w.speed r ∧ w.graphs.Covers U r := by
  have reached := (mx.domain _).mp (valid T (right_mem_Icc.mpr hT.le)).1
  have full (r : ℝ) (hr : r ∈ Icc 0 (x+T)) : RegularTime G U r :=
    mx.regular r (mx.graph.downward reached hr)
  exact w.slicing.window w.e w.range (add_nonneg hx hT.le) full
    (fun r hr => mx.range states initial r (full r hr).1) hx le_rfl

/-- Production on each translated subinterval uses the thermodynamic
identities at the precise values supplied by that subinterval's chain rule. -/
def jumps : JumpData G U x T p.c where
  speed := w.speed
  C := w.graphs
  Ω := Ω
  large := w.large
  closed := w.e.solver.closed
  law := w.e.law
  chain := by
    intro s t hs hst ht
    obtain ⟨D, hr, chain⟩ := w.subinterval s t hs hst ht
    exact ⟨D, w.e.thermo D hr chain.inside, chain⟩
  slices := w.slices mx states initial hx hT valid

include mx states initial hx hT valid in
/-- A single exceptional set in relative time suffices for either end
of the comparison and for both sound families. -/
theorem ordinary :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → PhysicalTimes.Ordinary G F Ω U w.speed (x+t) := by
  filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae
    (w.slices mx states initial hx hT valid)] with t ht
  intro hm
  exact w.e.ordinary (ht ⟨by linarith [hm.1], by linarith [hm.2]⟩).1

/-- The remaining strip input is only for the solver's signed measures.
The profile certificates are supplied by the slicing argument. -/
def Runs (a k V : ℝ) : Prop :=
  ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ≤ T →
    ∀ᵐ r ∂volume.restrict (Icc (t + p.τ) (t + 2*p.τ)),
      let P := peak (clusterSize (shift (F.W U) x) p.B) (window (Icc 0 T) (t-1) (t+1))
      ∀ (i : F.OnProfile (U (x+t)) w.B w.d) (j : F.OnProfile (U (x+r)) w.B w.d),
        ∀ z, Nonempty (ArcRuns p (stripMeasure z i.acoustic) (stripMeasure z j.acoustic) (k+a^2) P V)

/-- The two fields used alongside the short-time diagrams, with terminal
mass parameter set to a. -/
structure Result (G : Gas) (F : RiemannSolver) (U : Flow) (p : Parameters)
    (x a k T V : ℝ) where
  jumps : JumpData G U x T p.c
  directions : ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ≤ T →
    ∀ᵐ r ∂volume.restrict (Icc (t + p.τ) (t + 2*p.τ)),
      let P := peak (clusterSize (shift (F.W U) x) p.B) (window (Icc 0 T) (t-1) (t+1))
      Nonempty (PairRuns p U (F.W U) (x+t) (x+r) (k+a^2) P V a)

/-- Construct jump data and both directions on the same window. The
restriction in r is taken after fixing t, as in the forward comparison. -/
def build
    (bounds : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (x+t))
    (runs : w.Runs a k V) : Result G F U p x a k T V where
  jumps := w.jumps mx states initial hx hT valid
  directions := by
    have good := w.ordinary mx states initial hx hT valid
    filter_upwards [good, runs] with t ht strips
    intro ht₁ ht₂
    have ti := ht ⟨by linarith, by linarith⟩
    filter_upwards [strips ht₁ ht₂, ae_restrict_of_ae good, ae_restrict_of_ae bounds,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := t + p.τ) (b := t + 2*p.τ))]
      with r pair hr hb hm
    have hrT : r ∈ Icc (0:ℝ) T :=
      ⟨by linarith [hm.1, p.hτ], by linarith [hm.2, p.hshort]⟩
    have tr := hr hrT
    have i := w.e.profile ti.physical
    have j := w.e.profile tr.physical
    exact ⟨PairRuns.ofSimple i j ti.simple tr.simple (hb hrT) (fun z => (pair i j z).some)⟩

end WindowSlicing
end PeriodicEuler
end
end
