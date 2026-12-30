-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ForwardPartition
public import PeriodicEuler.StripFrame

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace BackData

open CompressionLink (Constants GoodEnds)
open Decay (Piece)
open FiniteStrips (Model Short Ends)
open ForwardPartition (Reading Columns)
open LongWindow (Window)
open Sampling (Part)

set_option autoImplicit false

/-! Backward strips of Lemma 4.6. The short trajectory is read before
the joint selection fixes the terminal layout. Only the parents enter
the long budget. The event record also sees all their subdivisions. -/

variable {w : Window} {c : Constants} {X : Model} {M m i : ℕ} {e : ℝ}
  {J : Finset Arc} {q : Arc → Piece} {μ ν : SignedMeasure Circle} {g : Set ℝ}
  {p : Sound.Coefficients}

/-- Keep the dense run and the sample when specializing to the parent arcs. -/
def row (r : Reading w c X i e)
    (a : Columns r.u r.sample (X.run i e) (X.T i) (X.T (i+1)) J q) :
    BackJoin.Row w.W w.B w.κ c J X i e q where
  ι := r.ι
  ℓ := r.ℓ
  u := r.u
  windows := r.windows
  sample := r.sample
  sections := r.sections
  labels := a.labels
  first := a.first
  final := a.final
  weight₀ := r.weight₀
  weight₁ := r.weight₁
  peak := a.peak
  source := a.source
  initial := a.initial
  terminal := a.terminal
  scale := r.scale
  same := r.same
  threshold := r.threshold
  mesh := r.mesh

/-- The backward budget needs only the restart cost at each start.
The signed measure at the end of the chain will be tested separately. -/
def Readable (w : Window) (c : Constants) (X : Model) (i : ℕ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ e in 𝓝[X.mesh i] 0, FiniteStrips.Local X i e (X.run i e) →
    ∃ r : Reading w c X i e, r.sample.cost ≤ δ

theorem Readable.of_forward (h : ForwardPartition.Readable w c X ν i) :
    Readable w c X i := by
  intro δ hδ
  filter_upwards [h δ hδ] with e he
  intro loc
  obtain ⟨r,cost,_⟩ := he loc
  exact ⟨r,cost⟩

/-- A separate bound at each restart suffices. In particular, the
first restart needs no comparison with the signed terminal measure. -/
theorem Readable.of_bound {K : ℝ} (hk : 0 ≤ K)
    (read : ∀ᶠ e in 𝓝[X.mesh i] 0, FiniteStrips.Local X i e (X.run i e) →
      ∃ r : Reading w c X i e, r.sample.coeff * r.sample.control.size ≤ K) :
    Readable w c X i := by
  let f (a : WaveMass) := 3 * (K + 4) * (a.size + K)^2
  let W := w.W (X.T i)
  let D := max (f W.w + f W.z) 1
  have pos : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  intro δ hδ
  filter_upwards [read, (eventually_le_nhds (div_pos hδ pos)).filter_mono
    nhdsWithin_le_nhds] with e get he
  intro loc
  obtain ⟨r,hK⟩ := get loc
  have cmp (a : WaveMass) :
      ShortLink.restartCoeff r.sample.control r.sample.coeff a ≤ f a := by
    have hw : 0 ≤ a.size := measureReal_nonneg
    have ht : 0 ≤ r.sample.control.size := measureReal_nonneg
    have hc := r.sample.positive
    unfold ShortLink.restartCoeff f
    gcongr
  have le : r.sample.exact.restartCoeff r.sample.control r.sample.coeff ≤ D := by
    rw [ShortLink.Sounds.restartCoeff,r.same]
    exact (add_le_add (cmp W.w) (cmp W.z)).trans (le_max_left _ _)
  exact ⟨r,(mul_le_mul_of_nonneg_right le r.u.he.le).trans
    ((le_div_iff₀' pos).mp (r.mesh.trans he))⟩

/-- Insert a reading from the two-time tracking model at its actual
index. Its local validity on fine meshes comes from the pair inputs. -/
theorem Readable.of_pair {d : Sound.Tracking} {τ : ℕ → ℝ} {b k : ℝ}
    (input : FiniteStrips.Inputs (d.pair p b k (τ i) (τ (i+1))) 0)
    (read : Readable w c (d.pair p b k (τ i) (τ (i+1))) 0) :
    Readable w c (d.model p b k τ) i := by
  intro δ hδ
  filter_upwards [read δ hδ, input.localRun] with e get loc
  intro _
  obtain ⟨r,cost⟩ := get loc
  exact ⟨⟨r.ι,r.ℓ,r.u,r.windows,r.sample,r.sections,r.scale,r.threshold,r.same,r.mesh,
    r.weight₀,r.weight₁,r.regular,r.read⟩,cost⟩

theorem available (ne : J.Nonempty) (h : Readable w c X i) :
    BackJoin.Available w.W w.B w.κ c J X i := by
  intro δ hδ
  filter_upwards [h δ hδ] with e he
  intro loc q layout eligible
  obtain ⟨r,cost⟩ := he loc
  obtain ⟨a⟩ := r.read J ne q layout eligible
  exact ⟨row r a,cost⟩

/-- The signed variation sections and the charge record come from the
same diagram that supplies the short strip's evolution estimates. -/
def incidence {b k : ℝ} {R : FiniteStrips.Run} (f : Sound.Frame p b k X i e R) :
    BackEvolution.Incidence R (X.T i) (X.T (i+1)) (Sound.eligible X i) where
  diagram := f.period.diagram
  n := f.period.n
  record := f.slabs.events f.period.control.labels
  read := f.read
  start := f.first
  last := f.last

/-- Membership in the local mesh is tested only at the chosen start. -/
def Incidences (X : Model) (M : ℕ) : Prop :=
  ∀ i < M, ∀ e ∈ X.mesh i, FiniteStrips.Local X i e (X.run i e) →
    Nonempty (BackEvolution.Incidence (X.run i e) (X.T i) (X.T (i+1)) (Sound.eligible X i))

theorem Incidences.of_frames {b k : ℝ}
    (frames : ∀ i < M, ∀ e ∈ X.mesh i, FiniteStrips.Local X i e (X.run i e) →
      Nonempty (Sound.Frame p b k X i e (X.run i e))) :
    Incidences X M :=
  fun i hi e he loc => (frames i hi e he loc).map incidence

/-- A frame on a single physical pair can be used at any position in
the chain. The run, both times and the terminal tests agree by definition. -/
theorem Incidences.of_pairs {d : Sound.Tracking} {τ : ℕ → ℝ} {b k : ℝ}
    (frames : ∀ i < M, ∀ e ∈ d.mesh (τ i) (τ (i+1)),
      Nonempty (Sound.Frame p b k (d.pair p b k (τ i) (τ (i+1))) 0 e
        (d.run (τ i) (τ (i+1)) e))) :
    Incidences (d.model p b k τ) M := by
  intro i hi e he _
  obtain ⟨f⟩ := frames i hi e he
  have a := incidence f
  exact ⟨a⟩

/-- One clock and one choice of constants for all the terminal families.
The duration is strictly below one so even the first start is in the
open neighbourhood used by the peak. -/
structure Control (w : Window) (c : Constants) (p : Sound.Coefficients)
    (X : Model) (M : ℕ) : Prop where
  last : X.T M = w.t
  duration : w.t - X.T 0 ∈ Ico (1/2) 1
  domain : Icc (X.T 0) w.t ⊆ w.domain
  ordinary : ∀ i < M, LongBudget.Ordinary w.W w.B w.domain (X.T i)
  count : 5 * (M : ℝ) ≤ c.M
  sound : 0 < w.a
  contact : 0 ≤ w.k
  small : 2*w.a + (2*w.k + w.a^2) ≤ p.radius
  steps : M * Sound.runScale w.a w.k ≤ p.radius
  coeff : BackEvolution.coefficient p.c p.C p.W ≤ c.H

/-- Both strip coordinates use the same ordinary times. -/
theorem Control.orient (h : Control w c p X M) (z : Bool) :
    Control (w.orient z) c p X M := by
  refine ⟨h.last,h.duration,h.domain,?_,h.count,h.sound,h.contact,h.small,h.steps,h.coeff⟩
  have eq : clusterSize (w.orient z).W w.B = clusterSize w.W w.B :=
    funext fun t => Waves.clusters_orient _ _ _
  intro i hi
  change LongBudget.Ordinary (w.orient z).W w.B w.domain (X.T i)
  unfold LongBudget.Ordinary
  rw [eq]
  exact h.ordinary i hi

/-- The same cap on five times the step count pays for the change
from the window scale to the evolution scale. -/
theorem steps (hk : 0 ≤ w.k) (count : 5 * (M : ℝ) ≤ c.M) (size : c.M * w.κ ≤ p.radius) :
    M * Sound.runScale w.a w.k ≤ p.radius := by
  have hκ : 0 ≤ w.κ := add_nonneg hk (sq_nonneg _)
  have h : Sound.runScale w.a w.k ≤ 5 * w.κ := by
    unfold Sound.runScale Window.κ
    linarith only [hk]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans
    (by rw [← mul_assoc,mul_comm (M : ℝ)]; exact (mul_le_mul_of_nonneg_right count hκ).trans size)

theorem Control.times (h : Control w c p X M) (inputs : ∀ i < M, FiniteStrips.Inputs X i)
    (i : Fin M) : X.T i ∈ w.domain ∩ Ioo (w.t-1) (w.t+1) := by
  have mono {l r : ℕ} (hl : l ≤ r) (hr : r ≤ M) : X.T l ≤ X.T r := by
    induction r, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih => exact (ih (Nat.le_of_succ_le hr)).trans (inputs r hr).time.le
  have lo := mono (Nat.zero_le i.val) i.isLt.le
  have hi := (mono i.isLt.le le_rfl).trans_eq h.last
  exact ⟨h.domain ⟨lo,hi⟩,by linarith only [lo,h.duration.2],by linarith only [hi]⟩

/-- The endpoint set used in both the shortening and the signed comparison. -/
def points (X : Model) (M : ℕ) (μ : SignedMeasure Circle) : Set ℝ :=
  {x | X.good M x ∧ μ.totalVariation {(x : Circle)} = 0}

/-- Excluding atoms still leaves a dense set on the covering
line, even if the model's good points are not invariant under shifts. -/
theorem dense (μ : SignedMeasure Circle) (good : ∀ᵐ x : ℝ, X.good M x) :
    Dense (points X M μ) := by
  have hc : {z : Circle | 0 < μ.totalVariation {z}}.Countable :=
    Measure.countable_meas_level_set_pos (μ := μ.totalVariation)
      (measurable_id : Measurable (id : Circle → Circle))
  have clear : ∀ᵐ z : Circle, μ.totalVariation {z} = 0 :=
    (hc.ae_notMem volume).mono fun _ hz => nonpos_iff_eq_zero.mp (le_of_not_gt hz)
  have each (k : ℤ) : ∀ᵐ x : ℝ, x ∈ Ioc (k : ℝ) ((k : ℝ)+1) →
      μ.totalVariation {(x : Circle)} = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      ((AddCircle.measurePreserving_mk 1 (k : ℝ)).quasiMeasurePreserving.ae clear)
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [good, ae_all_iff.mpr each] with x hx he
  refine ⟨hx,he (⌈x⌉ - 1) ?_⟩
  push_cast
  exact ⟨sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one x), by simpa using Int.le_ceil x⟩

/-- Only exact data at the final cut enter the measure comparison. -/
structure Terminal (X : Model) (M : ℕ) (μ : SignedMeasure Circle) (g : Set ℝ) : Prop where
  atomless : NoAtoms (Part.positive.mass μ : Measure Circle)
  good : ∀ x ∈ g, X.good M x
  signed : ∀ j, GoodEnds g j → (X.exact M (BackEvolution.ends j)).net = μ j.carrier

/-- Convert a physical right-continuous net to the closed test arcs.
The short intervals can cross the seam of the chosen period. -/
theorem Terminal.of_net (atomless : NoAtoms (Part.positive.mass μ : Measure Circle))
    (sub : g ⊆ points X M μ)
    (net : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good M) I →
      Ends (fun x => μ.totalVariation {MeshLink.proj x} = 0) I →
      (X.exact M I).net = μ (Acoustic.arc I.1 I.2)) :
    Terminal X M μ g := by
  refine ⟨atomless,fun _ hx => (sub hx).1,?_⟩
  intro j hj
  obtain ⟨_,hs,⟨hl,hr⟩,_⟩ := BackEvolution.ends_spec hj
  have lt : (BackEvolution.ends j).1 < (BackEvolution.ends j).2 := by
    obtain ⟨l,_,r,_,hlt,_,eq⟩ := hj
    simpa only [BackEvolution.ends,eq,csInf_Icc hlt.le,csSup_Icc hlt.le] using hlt
  have zero := (sub hl).2
  rw [SignedMeasure.totalVariation,add_apply] at zero
  exact (net _ lt hs ⟨(sub hl).1,(sub hr).1⟩ ⟨(sub hl).2,(sub hr).2⟩).trans
    (BackEvolution.signed_arc atomless hj (nonpos_iff_eq_zero.mp (le_add_self.trans_eq zero)))

theorem Terminal.of_arc (atomless : NoAtoms (Part.positive.mass μ : Measure Circle))
    (sub : g ⊆ points X M μ)
    (net : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good M) I →
      (X.exact M I).net = μ (Acoustic.arc I.1 I.2)) :
    Terminal X M μ g :=
  Terminal.of_net atomless sub (fun I lt hs hg _ => net I lt hs hg)

/-- Reflection turns the right-continuous physical arc into the
left-closed, right-open partition cell in the strip coordinate. -/
theorem reflected_net (μ : SignedMeasure Circle) {I : Piece} (hs : Short I) :
    μ (Acoustic.arc (-I.2) (-I.1)) = μ.map Neg.neg (ForwardPartition.carrier I) := by
  have hm : MeasurableSet (ForwardPartition.carrier I) :=
    MeshLink.proj_meas measurableSet_Ico (Ico_subset_Ico le_rfl hs.2)
  rw [VectorMeasure.map_apply _ measurable_neg hm]
  apply congrArg μ
  ext q
  change q ∈ Acoustic.arc (-I.2) (-I.1) ↔ -q ∈ ForwardPartition.carrier I
  constructor
  · rintro ⟨x,⟨hl,hr⟩,rfl⟩
    exact ⟨-x,⟨le_neg.mpr hr,neg_lt.mpr hl⟩,AddCircle.coe_neg (1 : ℝ)⟩
  · rintro ⟨x,⟨hl,hr⟩,he⟩
    refine ⟨-x,⟨neg_lt_neg hr,neg_le_neg hl⟩,?_⟩
    change (x : Circle) = -q at he
    change ((-x : ℝ) : Circle) = q
    rw [AddCircle.coe_neg,he,neg_neg]

/-- At a simple time the solver supplies atomlessness in either chart.
Here `z` selects the family as in `LongWindow.Strips`, while the physical
tracking data use `true` for the w family. -/
theorem Terminal.of_simple {G : Gas} {F : RiemannSolver} {u : Profile} {B D : ℝ}
    (a : F.OnProfile u B D) (simple : PhysicalTimes.Simple G F u) (z : Bool)
    (net : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good M) I →
      (X.exact M I).net = Sound.SliceLink.wave (!z) (F.sounds u) (Sound.SliceLink.arc (!z) I)) :
    Terminal X M (stripMeasure z a.acoustic) (points X M (stripMeasure z a.acoustic)) := by
  apply Terminal.of_net _ Subset.rfl
  · intro I lt hs hg hz
    rw [net I lt hs hg,a.sounds_eq]
    cases z
    · rfl
    · exact (reflected_net a.acoustic.μz hs).trans (ForwardPartition.arc_eq_carrier hs hz).symm
  · cases z
    · exact (simple.noAtoms a).2
    · change NoAtoms (Part.positive.mass (a.acoustic.μz.map Neg.neg) : Measure Circle)
      rw [Part.mass_map_neg]
      exact WaveMass.noAtoms_mirror (ν := Part.positive.mass a.acoustic.μz) (simple.noAtoms a).1

/-- The evolution and the incidence comparison use the same model. -/
def data (h : Control w c p X (m+1)) (geo : Sound.Geometry p X w.a w.k (m+1))
    (inc : Incidences X (m+1)) (last : Terminal X (m+1) μ g) :
    BackEvolution.Data c μ g X m where
  p := p
  b := w.a
  k := w.k
  geometry := geo
  sound := h.sound
  contact := h.contact
  small := h.small
  count := h.steps
  short := by rw [h.last]; exact h.duration.2.le
  coeff := by rw [geo.lower,geo.upper,geo.weight]; exact h.coeff
  good := last.good
  signed := last.signed
  incidence := inc

/-- One short reading per mesh suffices for every nonempty family.
Disjointness and positivity are used later by the joint selection. -/
theorem families (h : Control w c p X (m+1)) (geo : Sound.Geometry p X w.a w.k (m+1))
    (inc : Incidences X (m+1)) (last : Terminal X (m+1) μ g)
    (read : ∀ i < m+1, Readable w c X i) :
    BackJoin.Families w.W w.B w.a w.k w.T w.t c μ g := by
  intro J ne _ _
  exact ⟨{
    X := X
    m := m
    data := data h geo inc last
    sound := rfl
    contact := rfl
    atomless := last.atomless
    last := h.last
    time := h.duration.1
    count := h.count
    times := h.times geo.inputs
    ordinary := fun i => h.ordinary _ i.isLt
    read := fun i => available ne (read _ i.isLt) }⟩

/-- Directly supplies the backward field of `LongWindow.Direction`.
Use `dense` for the companion field. The signed initial comparison in
a forward reading can use any starting measure. -/
theorem backward (h : Control w c p X (m+1)) (geo : Sound.Geometry p X w.a w.k (m+1))
    (frames : ∀ i < m+1, ∀ e ∈ X.mesh i, FiniteStrips.Local X i e (X.run i e) →
      Nonempty (Sound.Frame p w.a w.k X i e (X.run i e)))
    (atomless : NoAtoms (Part.positive.mass μ : Measure Circle))
    (net : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good (m+1)) I →
      (X.exact (m+1) I).net = μ (Acoustic.arc I.1 I.2))
    (read : ∀ i < m+1, ForwardPartition.Readable w c X ν i) :
    BackJoin.Families w.W w.B w.a w.k w.T w.t c μ (points X (m+1) μ) :=
  families h geo (Incidences.of_frames frames) (Terminal.of_arc atomless Subset.rfl net)
    (fun i hi => Readable.of_forward (read i hi))

/-- The two backward inputs to a direction, using the final exact slice
of the physical tracking data. The profile used by the window can have
different numerical bounds from those of the slice. -/
theorem physical {G : Gas} {F : RiemannSolver} {u : Profile} {B D a k L C : ℝ}
    (h : Control w c p X (m+1)) (geo : Sound.Geometry p X w.a w.k (m+1))
    (inc : Incidences X (m+1)) (good : ∀ᵐ x : ℝ, X.good (m+1) x)
    (profile : F.OnProfile u B D) (simple : PhysicalTimes.Simple G F u) (z : Bool)
    (slice : RunInput.Exact F u a k L C)
    (eq : ∀ I, X.exact (m+1) I = ArcTransfer.exactWaves slice (!z) I)
    (read : ∀ i < m+1, Readable (w.orient z) c X i) :
    let μ := stripMeasure z profile.acoustic
    let g := points X (m+1) μ
    Dense g ∧ BackJoin.Families (w.orient z).W w.B w.a w.k w.T w.t c μ g := by
  refine ⟨dense _ good, families (h.orient z) geo inc (Terminal.of_simple profile simple z ?_) read⟩
  intro I _ _ _
  rw [eq,ArcTransfer.exact_net]

end BackData
end PeriodicEuler
end
end
