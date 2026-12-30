-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BackData
public import PeriodicEuler.ForwardPartition
public import PeriodicEuler.LongChoice
public import PeriodicEuler.MirrorSample
public import PeriodicEuler.LongWindow
public import PeriodicEuler.StripSequence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace WindowAssembly

open CompressionLink (Constants)
open Decay (Piece GoodChain)
open FiniteStrips (Model Short Ends Inputs)
open ForwardPartition (Reading Readable)
open LongWindow (Window)
open Sound (Coefficients Tracking)

set_option autoImplicit false

/-! The two clocks of Theorem 4.1 meet at the measured time t.
All the short runs use relative time and the spatial coordinate of
their strips. In that coordinate z uses the reflected signed sample.
The physical family label of a strip with index z is !z. -/

variable {G : Gas} {F : RiemannSolver} {U : Flow} {u : Profile}
  {w : Window} {p : Coefficients} {c : Constants} {d : Tracking}
  {s t r a k x T V B D e θ : ℝ} {z : Bool} {M i m n : ℕ} {X : Model}

/-- Use the solver's signed waves independently of the numerical
bounds in the certificates for an observed profile. -/
def signed (F : RiemannSolver) (u : Profile) (z : Bool) : SignedMeasure Circle :=
  if z then (F.sounds u).z.map Neg.neg else (F.sounds u).w

theorem signed_eq (h : F.OnProfile u B D) (z : Bool) :
    signed F u z = stripMeasure z h.acoustic := by
  rw [signed,h.sounds_eq]
  cases z <;> rfl

private theorem carrier_net_of_measures (μ ν : SignedMeasure Circle) (z : Bool) {I : Piece}
    (hs : Short I)
    (hz : z = false → Ends (fun y =>
      (if z then Acoustic.mirror ν else μ).totalVariation {MeshLink.proj y} = 0) I) :
    Sound.SliceLink.wave (!z) ⟨μ,ν⟩ (Sound.SliceLink.arc (!z) I) =
      (if z then Acoustic.mirror ν else μ) (ForwardPartition.carrier I) := by
  cases z
  · exact ForwardPartition.arc_eq_carrier hs (hz rfl)
  · exact BackData.reflected_net ν hs

/-- The physical arc is right closed. Reflection reverses this convention.
In the w chart only the values at the two endpoints have to be discarded. -/
theorem carrier_net (h : F.OnProfile u B D) (z : Bool) {I : Piece}
    (hs : Short I)
    (hz : z = false → Ends (fun y => (stripMeasure z h.acoustic).totalVariation {MeshLink.proj y} = 0) I) :
    Sound.SliceLink.wave (!z) (F.sounds u) (Sound.SliceLink.arc (!z) I) =
      stripMeasure z h.acoustic (ForwardPartition.carrier I) := by
  rw [h.sounds_eq]
  exact carrier_net_of_measures h.acoustic.μw h.acoustic.μz z hs hz

/-- Both signed comparisons concern only the principal family.
The sampling plan itself supplies support at its own nodes. -/
structure Matches (z : Bool) (plan : Sampling.Plan F u) (n : ℕ)
    {ε : ℝ} (b : LongBudget.Sample ε) : Prop where
  exact : LongBudget.wave b.exact (!z) = stripMeasure z plan.exact.acoustic
  sampled : LongBudget.wave b.sampled (!z) = stripMeasure z (plan.sampled n).acoustic

def sample (z : Bool) (plan : Sampling.Plan F u) {h : PrefixLink.History}
    (fans : plan.Fans n h) : LongBudget.Sample (plan.η n) :=
  let b := LongBudget.Sample.ofPlan plan fans
  if z then b.reflected else b

private theorem sample_wave {ε : ℝ} (z : Bool) (b : LongBudget.Sample ε)
    (proj : LongBudget.Sample ε → ShortLink.Sounds)
    (href : proj b.reflected = (proj b).reflected) :
    LongBudget.wave (proj (if z then b.reflected else b)) (!z) =
      if z then Acoustic.mirror (proj b).z else (proj b).w := by
  cases z
  · rfl
  · rw [ite_eq_left rfl,href]
    rfl

theorem sample_matches (z : Bool) (plan : Sampling.Plan F u) {h : PrefixLink.History}
    (fans : plan.Fans n h) : Matches z plan n (sample z plan fans) := by
  let b := LongBudget.Sample.ofPlan plan fans
  exact ⟨sample_wave z b LongBudget.Sample.exact rfl,
    sample_wave z b LongBudget.Sample.sampled rfl⟩

theorem sample_same (z : Bool) (plan : Sampling.Plan F u) {h : PrefixLink.History}
    (fans : plan.Fans n h) :
    (sample z plan fans).exact.waves = (F.measurements u).1.orient z := by
  rw [← LongBudget.Sample.ofPlan_exact plan fans]
  cases z
  · rfl
  · simp only [sample,ite_true,LongBudget.Sample.reflected_exact,ShortLink.Sounds.waves,
      Waves.orient,Sampling.Part.mass_map_neg]
    rfl

/-- Recover the signed initial test from the actual launch list.
This includes a collapsed cut and a whole turn on the covering line. -/
def initial {q : Reading w c X i e}
    (f : Sound.Frame.Start F u (!z) X i e (X.run i e))
    (h : Matches z f.plan f.n q.sample) : q.Initial (signed F u z) := by
  have eq : LongBudget.wave q.sample.exact (!z) = signed F u z := by
    rw [h.exact,← signed_eq f.plan.exact,f.same]
  have data (I : Piece) (hs : Short I) :
      ((X.run i e).data I).net = Sound.SliceLink.wave (!z)
        (f.m.F.sounds (f.plan.sample f.n)) (Sound.SliceLink.arc (!z) I) := by
    refine (congrArg (fun R : FiniteStrips.Run => (R.data I).net) f.sample).trans ?_
    change (StripSampling.data (f.plan.initialStage f.n f.δ) (!z) I).net = _
    rw [StripSampling.data_eq f.plan f.n f.positive _ hs,(f.plan.sampled f.n).sounds_eq]
    rfl
  refine ⟨!z,eq,?_⟩
  intro I hs clear
  rw [data I hs,h.sampled]
  apply carrier_net (f.plan.sampled f.n) z hs
  have zero (y : ℝ) (hy : y ∉ (X.run i e).sample) (hw : z = false) :
      (stripMeasure z (f.plan.sampled f.n).acoustic).totalVariation {MeshLink.proj y} = 0 := by
    have w := (f.plan.signed f.n).w.supported
    subst z
    refine measure_mono_null (singleton_subset_iff.mpr ?_) w
    intro hn
    apply hy
    rw [f.sample]
    exact hn
  exact fun hw => ⟨zero _ clear.1 hw,zero _ clear.2 hw⟩

/-- Only the signed net on nondegenerate short intervals with two good
endpoints is used at the last cut. -/
structure ExactAt (F : RiemannSolver) (u : Profile) (z : Bool)
    (X : Model) (M : ℕ) : Prop where
  full : ∀ᵐ y : ℝ, X.good M y
  net : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good M) I →
    (X.exact M I).net = Sound.SliceLink.wave (!z) (F.sounds u) (Sound.SliceLink.arc (!z) I)

theorem ExactAt.of_slice (slice : RunInput.Exact F u a k B D)
    (full : ∀ᵐ y : ℝ, X.good M y)
    (eq : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good M) I →
      X.exact M I = ArcTransfer.exactWaves slice (!z) I) : ExactAt F u z X M := by
  refine ⟨full,?_⟩
  intro I lt hs hg
  rw [eq I lt hs hg,ArcTransfer.exact_net]

/-- The tests on a single short physical run. -/
structure Step (w : Window) (c : Constants) (p : Coefficients) (d : Tracking)
    (F : RiemannSolver) (U : Flow) (z : Bool) (s t : ℝ) : Prop
    extends ExactAt F (U t) z (d.pair p w.a w.k s t) 1 where
  input : Inputs (d.pair p w.a w.k s t) 0
  frames : ∀ e ∈ d.mesh s t,
    Nonempty (Sound.Frame p w.a w.k (d.pair p w.a w.k s t) 0 e (d.run s t e))
  read : Readable (w.orient z) c (d.pair p w.a w.k s t) (signed F (U s) z) 0

/-- A selected sequence gives both the event records and the exact
terminal net. A bound on the sampling coefficient is local to this pair.
The same reading can serve either clock. -/
theorem Step.of_sequence {base : State} {L : Localize.LineSolver G base}
    {A K : ℝ → ℝ} {b H : ℝ} {run : RunInput L F U A K s w.a w.k b}
    {ht : t ∈ Icc s (s+1)} {pick : run.Selected t ht}
    (seq : Sound.Sequence p d (!z) pick)
    (cap : WaveBounds A K w.a w.k s) (time : s < t)
    (simple : PhysicalTimes.Simple G F (U s))
    (read : ∀ᶠ j in atTop, ∃ q : Reading (w.orient z) c (d.pair p w.a w.k s t) 0 (seq.ε j),
      q.sample.coeff * q.sample.control.size ≤ H ∧
      Matches z (seq.sample j).plan (seq.sample j).n q.sample) :
    Step w c p d F U z s t := by
  refine ⟨ExactAt.of_slice (run.exactSlice t ht) seq.full (fun I _ _ _ => seq.exact I),
    seq.inputs cap.1 cap.2 time simple,?_,?_⟩
  · rw [seq.covers]
    rintro _ ⟨j,rfl⟩
    exact ⟨seq.frame j⟩
  · apply Readable.of_bound (le_max_right H 0)
    apply ArcTransfer.eventually_mesh seq.covers.le seq.positive
    filter_upwards [read] with j hj
    intro _
    obtain ⟨q,hq,agree⟩ := hj
    exact ⟨q,hq.trans (le_max_left _ _),fun _ => ⟨initial (seq.sample j) agree⟩⟩

namespace Step

variable {τ : ℕ → ℝ} (h : ∀ i < M, Step w c p d F U z (τ i) (τ (i+1)))

include h

/-- At an interior cut use the preceding pair's good endpoints. All
other fields are local to the following run, with its own mesh. -/
theorem inputs (i : ℕ) (hi : i < M) : Inputs (d.model p w.a w.k τ) i := by
  have g := (h i hi).input
  refine ⟨g.time,?_,fun _ _ => rfl,g.pos,g.small,?_,g.initial,g.terminal,g.limits⟩
  · cases i with
    | zero => exact g.good
    | succ j => exact (h j (Nat.lt_of_succ_lt hi)).full
  filter_upwards [g.localRun] with e a
  refine ⟨a.order,a.side,a.terminal,a.bounded,a.integrable,a.bounded_end,?_,a.cost,
    a.countable,a.gap,fun _ => a.positive (Or.inr trivial),
    fun _ => a.boundary (Or.inr trivial),a.sampling⟩
  intro I hs hg
  have b := a.estimates I hs hg
  exact ⟨b.charges,b.theta,b.differential,b.crossing,b.change⟩

theorem geometry : Sound.Geometry p (d.model p w.a w.k τ) w.a w.k M := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,inputs h,?_,?_⟩
  · intro i hi e he _
    obtain ⟨f⟩ := (h i hi).frames e he
    exact f.fields.2.2
  intro i hi e he _
  obtain ⟨f⟩ := (h i hi).frames e he
  exact ⟨f.fronts⟩

theorem incidence : BackData.Incidences (d.model p w.a w.k τ) M :=
  BackData.Incidences.of_pairs (fun i hi => (h i hi).frames)

/-- Reindex a two-time reading and change the centre of the window.
Only row zero contributes a signed initial test to the forward partition. -/
theorem readings (v : ℝ) (i : ℕ) (hi : i < M) :
    Readable (({w with t := v} : Window).orient z) c (d.model p w.a w.k τ)
      (signed F (U (τ 0)) z) i := by
  intro δ hδ
  have step := h i hi
  filter_upwards [step.read δ hδ,step.input.localRun] with e get loc
  intro _
  obtain ⟨q,hq,start⟩ := get loc
  refine ⟨⟨q.ι,q.ℓ,q.u,q.windows,q.sample,q.sections,q.scale,q.threshold,q.same,
    q.mesh,q.weight₀,q.weight₁,q.regular,q.read⟩,hq,?_⟩
  intro eq
  obtain ⟨⟨b⟩,loss⟩ := start rfl
  subst i
  exact ⟨⟨⟨b.side,b.exact,b.data⟩⟩,loss⟩

end Step

/-- The one size test for the number of short steps pays for the
factor five in the forward crossing rate as well as the backward scale. -/
structure Bounds (w : Window) (c : Constants) (p : Coefficients) : Prop where
  sound : 0 < w.a
  contact : 0 ≤ w.k
  small : 2*w.a + (2*w.k + w.a^2) ≤ p.radius
  size : c.M * w.κ ≤ p.radius
  coeff : BackEvolution.coefficient p.c p.C p.W ≤ c.H

theorem Bounds.forward (h : Bounds w c p) (count : 5 * (M : ℝ) ≤ c.M) :
    M * w.κ ≤ Composite.Runs.threshold (5 * p.rate) p.c p.C := by
  have hk : 0 ≤ w.κ := add_nonneg h.contact (sq_nonneg _)
  have small : 5 * (M : ℝ) * w.κ ≤ Composite.Runs.threshold p.rate p.c p.C :=
    (mul_le_mul_of_nonneg_right count hk).trans
      (h.size.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr := p.crossing
  have hc := p.lower.trans_le p.upper
  unfold Composite.Runs.threshold at small ⊢
  apply (le_div_iff₀ (by positivity)).mpr
  have h' := (le_div_iff₀ (by positivity)).mp small
  linarith only [h',show 0 ≤ (M:ℝ) * w.κ * p.C^2 by positivity]

/-- Both orientations use one list of times and the same peak tests.
The equality at the final index fixes the physical profile being read. -/
structure Clock (w : Window) (c : Constants) (s t : ℝ) (M : ℕ) (τ : ℕ → ℝ) : Prop where
  first : τ 0 = s
  last : τ M = t
  domain : Icc s t ⊆ w.domain
  ordinary : ∀ i < M, LongBudget.Ordinary w.W w.B w.domain (τ i)
  count : 5 * (M : ℝ) ≤ c.M

variable {τ σ : ℕ → ℝ} {P : Parameters}

abbrev Choice (p : Coefficients) (w : Window) (c : Constants) (P : Parameters) (lag : ℝ) :=
  LongChoice.Data c (LongChoice.forwardBound p.c p.C p.W) w.B P.τ P.P P.X P.Y w.κ lag

def center (w : Window) (t : ℝ) : Window := {w with t := t}

theorem Clock.back (h : Clock w c s t M τ) (b : Bounds w c p)
    (time : t - s ∈ Ico (1/2) 1) (d : Tracking) :
    BackData.Control (center w t) c p (d.model p w.a w.k τ) M := by
  refine ⟨h.last,?_,?_,h.ordinary,h.count,b.sound,b.contact,b.small,
    BackData.steps (w := w) b.contact h.count b.size,b.coeff⟩
  · change t - τ 0 ∈ Ico (1/2) 1
    rwa [h.first]
  · change Icc (τ 0) t ⊆ w.domain
    rw [h.first]
    exact h.domain

def Clock.front (h : Clock w c t r M τ) (b : Bounds w c p)
    (l : Choice p w c P (r-t)) (d : Tracking) (z : Bool) :
    ForwardPartition.Control ((center w t).orient z) l.coefficients c
      (d.model p w.a w.k τ) M := by
  obtain ⟨width,decay,weight⟩ := l.control le_rfl
  refine ⟨h.first,?_,?_,?_,h.count,trivial,rfl,?_,p.lower,5*p.rate,
    mul_nonneg (by norm_num) p.crossing,?_,b.forward h.count,width,decay,weight⟩
  · change τ M - τ 0 = _
    rw [h.last,h.first,l.lag]
  · change Icc (τ 0) (τ M) ⊆ w.domain
    rw [h.first,h.last]
    exact h.domain
  · have eq : clusterSize (w.orient z).W w.B = clusterSize w.W w.B :=
      funext fun y => Waves.clusters_orient _ _ _
    intro i hi
    change LongBudget.Ordinary (w.orient z).W w.B w.domain (τ i)
    unfold LongBudget.Ordinary
    rw [eq]
    exact h.ordinary i hi
  · change (2*w.a)^2 ≤ 1
    have hw := l.scale.weight
    unfold Window.κ at hw
    linarith only [hw,b.contact]
  · exact ForwardPartition.runScale_le (X := d.model p w.a w.k τ) w b.contact p.crossing rfl

theorem mass_lt (h : F.OnProfile u B D) (z : Bool)
    (cap : (F.measurements u).1.total < V) :
    (stripMeasure z h.acoustic).totalVariation.real univ < V := by
  rw [h.measurements_eq] at cap
  cases z
  · exact lt_of_le_of_lt (le_add_of_nonneg_right
      (show 0 ≤ WaveMass.size h.acoustic.waves.z from measureReal_nonneg)) cap
  · change WaveMass.size (Acoustic.mass (Acoustic.mirror h.acoustic.μz)) < V
    rw [Acoustic.mass_mirror,WaveMass.mirror_size]
    exact lt_of_le_of_lt (le_add_of_nonneg_left
      (show 0 ≤ WaveMass.size h.acoustic.waves.w from measureReal_nonneg)) cap

/-- Finite data for one orientation of one observed pair. The two
models, their meshes and the number of steps may vary with the pair.
The forward clock uses the same lag as the numerical choice. -/
structure Pair (w : Window) (P : Parameters) (F : RiemannSolver) (U : Flow)
    (r : ℝ) (z : Bool) where
  c : Constants
  p : Coefficients
  X : Model
  Y : Model
  m : ℕ
  n : ℕ
  choice : Choice p w c P (r-w.t)
  past : BackData.Control w c p X (m+1)
  future : ForwardPartition.Control (w.orient z) choice.coefficients c Y (n+1)
  geo : Sound.Geometry p X w.a w.k (m+1)
  inc : BackData.Incidences X (m+1)
  inputs : ∀ a < n+1, Inputs Y a
  back : ExactAt F (U (X.T (m+1))) z X (m+1)
  front : ExactAt F (U (Y.T (n+1))) z Y (n+1)
  read₀ : ∀ a < m+1, BackData.Readable (w.orient z) c X a
  read₁ : ∀ a < n+1, Readable (w.orient z) c Y (signed F (U (Y.T 0)) z) a

/-- Read the terminal data at the actual clock indices. The choice of
lag and the two forward clock equations determine the terminal time r. -/
def direction_of_models {B' D' : ℝ} (h : Pair w P F U r z)
    (i : F.OnProfile (U w.t) B D) (j : F.OnProfile (U r) B' D')
    (simple : PhysicalTimes.Simple G F (U w.t))
    (cap : (F.W U w.t).total < V) :
    LongWindow.Direction (w.orient z) P.τ P.P P.X P.Y r
      (stripMeasure z i.acoustic) (stripMeasure z j.acoustic) V := by
  obtain ⟨c,p,X,Y,m,n,l,past,future,geo,inc,inputs,back,front,read₀,read₁⟩ := h
  have first : Y.T 0 = w.t := future.first
  have last : Y.T (n+1) = r := by
    have duration := future.duration
    rw [first,l.lag] at duration
    exact sub_left_inj.mp duration
  rw [past.last] at back
  rw [last] at front
  rw [first,signed_eq i] at read₁
  have families := BackData.families (past.orient z) geo inc
    (BackData.Terminal.of_simple i simple z back.net) read₀
  refine LongChoice.Data.direction (w := w.orient z) (r := r) l
    (BackData.dense _ back.full) families ?_
  intro J _ _
  refine Eventually.of_forall fun δ hδ =>
    ForwardPartition.available (future.accuracy hδ)
      (MeshLink.accuracy_pos l.coefficients δ hδ) (mass_lt i z cap)
      inputs front.full ?_ read₁
  intro I lt hs hg hz
  exact (front.net I lt hs hg).trans (carrier_net j z hs (fun _ => hz))

theorem Step.terminal (h : ∀ i < n+1, Step w c p d F U z (τ i) (τ (i+1))) :
    ExactAt F (U (τ (n+1))) z (d.model p w.a w.k τ) (n+1) := by
  have a := h n (Nat.lt_succ_self _)
  exact ⟨a.full,a.net⟩

/-- Turn local two-time models into the data for the measured pair.
Only the last short step of each clock provides a terminal identity. -/
def Pair.of_steps {back front : Tracking}
    (b : Bounds w c p) (l : Choice p w c P (r-t))
    (left : Clock w c s t (m+1) τ) (duration : t - s ∈ Ico (1/2) 1)
    (right : Clock w c t r (n+1) σ)
    (before : ∀ a < m+1, Step w c p back F U z (τ a) (τ (a+1)))
    (after : ∀ a < n+1, Step w c p front F U z (σ a) (σ (a+1))) :
    Pair (center w t) P F U r z :=
  ⟨c,p,back.model p w.a w.k τ,front.model p w.a w.k σ,m,n,l,
    left.back b duration back,right.front b l front z,
    Step.geometry before,Step.incidence before,Step.inputs after,
    Step.terminal before,Step.terminal after,
    fun a ha => BackData.Readable.of_forward (Step.readings before t a ha),
    Step.readings after t⟩

/-- The backward end and forward start are tied to the same signed
solver measure. There is no test on the cardinality of a family of arcs.
The backward selection only uses nonempty parents, and the forward
partition handles empty subfamilies on the common clock. -/
def direction {back front : Tracking} {B' D' : ℝ}
    (b : Bounds w c p) (l : Choice p w c P (r-t))
    (left : Clock w c s t (m+1) τ) (duration : t - s ∈ Ico (1/2) 1)
    (right : Clock w c t r (n+1) σ)
    (i : F.OnProfile (U t) B D) (j : F.OnProfile (U r) B' D')
    (simple : PhysicalTimes.Simple G F (U t))
    (cap : (F.W U t).total < V)
    (before : ∀ a < m+1, Step w c p back F U z (τ a) (τ (a+1)))
    (after : ∀ a < n+1, Step w c p front F U z (σ a) (σ (a+1))) :
    LongWindow.Direction ((center w t).orient z) P.τ P.P P.X P.Y r
      (stripMeasure z i.acoustic) (stripMeasure z j.acoustic) V :=
  direction_of_models (Pair.of_steps b l left duration right before after) i j simple cap

/-- The count paid for by the constant on the five possible source rows. -/
def Count (c : Constants) (θ : ℝ) : Prop :=
  ∀ {N : ℕ}, (N : ℝ) ≤ 2 / θ + 1 → 5 * (N : ℝ) ≤ c.M

theorem clock {ok : ℝ → Prop} {edge : ℝ → ℝ → Prop}
    (h : GoodChain w.domain ok edge θ s t M τ)
    (peak : ∀ y, ok y → LongBudget.Ordinary w.W w.B w.domain y)
    (pos : 0 < θ) (count : Count c θ)
    (short : t-s ≤ 1) (steps : M * θ ≤ 2 * (t-s) + θ) : Clock w c s t M τ := by
  refine ⟨h.start,h.finish,?_,fun i hi => peak _ (h.valid i hi.le).2,count ?_⟩
  · have lo := (h.valid 0 (Nat.zero_le _)).1
    have hi := (h.valid M le_rfl).1
    rw [h.start] at lo
    rw [h.finish] at hi
    exact Icc_subset_Icc lo.1 hi.2
  · rw [← sub_le_iff_le_add,le_div_iff₀ pos]
    linarith only [short,steps]

/-- The origin is a placeholder for the centre. All local data are
unchanged when the centre is set to the ordinary time t. -/
def slab (F : RiemannSolver) (U : Flow) (P : Parameters) (x T a k : ℝ) : Window :=
  ⟨shift (F.W U) x,P.B,a,k,T,0⟩

variable {Ω : Set State} (q : WindowSlicing G F U Ω P x T)

/-- Common starts for the two orientations, before the final intervals
or their sampling tolerances have been chosen. -/
def Ordinary (a k t : ℝ) : Prop :=
  PhysicalTimes.Ordinary G F Ω U q.speed (x+t) ∧
  WaveBounds (soundMass (F.W U)) (F.K U) a k (x+t) ∧
  LongBudget.Ordinary (shift (F.W U) x) P.B (Icc 0 T) t

/-- A null set of short terminal times may depend on the fixed start.
The data at a pair consist of finite models in the two strip coordinates. -/
def Models (a k θ : ℝ) (c : Constants) (p : Coefficients) : Prop :=
  ∃ d : Bool → Tracking, ∀ᵐ u : ℝ, u ∈ Icc 0 T → Ordinary q a k u →
    ∀ᵐ v : ℝ, v ∈ Icc 0 T → Ordinary q a k v → v ∈ Ioo u (u+θ) →
      ∀ z, Step (slab F U P x T a k) c p (d z) F (shift U x) z u v

/-- Start with unit runs and strip diagrams on their selected rows.
The subsequence is selected once per physical end time, before either
orientation is read. Each reading is compared with its own launch plan. -/
theorem Models.of_sequences {base : State} {L : Localize.LineSolver G base}
    {b : ℝ} {tracks : Bool → Tracking} (short : θ ≤ 1)
    (supply : ∀ᵐ s : ℝ, s ∈ Icc 0 T → Ordinary q a k s →
      ∃ run : RunInput L F (shift U x) (soundMass (F.W (shift U x))) (F.K (shift U x)) s a k b,
      ∀ᵐ t : ℝ, t ∈ Icc 0 T → Ordinary q a k t → t ∈ Ioo s (s+θ) →
      ∀ ht : t ∈ Icc s (s+1), ∀ pick : Nonempty (run.Selected t ht), ∀ z : Bool,
      ∃ seq : Sound.Sequence p (tracks z) (!z) pick.some, ∃ H : ℝ,
      ∀ᶠ j in atTop, ∃ row : Reading ((slab F U P x T a k).orient z) c
          ((tracks z).pair p a k s t) 0 (seq.ε j),
        row.sample.coeff * row.sample.control.size ≤ H ∧
        Matches z (seq.sample j).plan (seq.sample j).n row.sample) :
    Models q a k θ c p := by
  refine ⟨tracks,?_⟩
  filter_upwards [supply] with s hs
  intro sm ord
  obtain ⟨run,read⟩ := hs sm ord
  filter_upwards [read,run.selected ord.2.1.1 ord.2.1.2] with t get select
  intro tm ot near z
  have ht : t ∈ Icc s (s+1) :=
    ⟨near.1.le,near.2.le.trans (add_le_add_right short _)⟩
  obtain ⟨seq,H,rows⟩ := get tm ot near ht (select ht) z
  exact Step.of_sequence seq ord.2.1 near.1 ord.1.simple rows

/-- Ordinary times can be fixed before either orientation or any
short-run model is chosen. -/
theorem ordinary (ha : 0 ≤ a)
    (physical : ∀ᵐ y : ℝ, y ∈ Icc 0 T → PhysicalTimes.Ordinary G F Ω U q.speed (x+y))
    (caps : ∀ᵐ y : ℝ, y ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (x+y)) :
    ∀ᵐ y : ℝ, y ∈ Icc 0 T → Ordinary q a k y := by
  have peak : ∀ᵐ y : ℝ, LongBudget.Ordinary (shift (F.W U) x) P.B (Icc 0 T) y :=
    LongBudget.ae_ordinary _ ha (caps.mono fun _ h hy => (h hy).1)
  filter_upwards [physical,caps,peak] with y hy hc ho
  exact fun hm => ⟨hy hm,hc hm,ho⟩

/-- A direct route for models supplied separately on each ordinary
pair. The model selection precedes the quantifiers on profile proofs. -/
theorem strips_of_pairs (hv : a < V)
    (ord : ∀ᵐ y : ℝ, y ∈ Icc 0 T → Ordinary q a k y)
    (pairs : ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ≤ T → Ordinary q a k t →
      ∀ᵐ r ∂volume.restrict (Icc (t + P.τ) (t + 2*P.τ)),
        r-t ∈ Icc P.τ (2*P.τ) → Ordinary q a k r →
        ∀ z, Nonempty (Pair (center (slab F U P x T a k) t) P F (shift U x) r z)) :
    LongWindow.Strips q a k V := by
  filter_upwards [pairs,ord] with t get ht
  intro hl hr
  have ot := ht ⟨by linarith only [hl],by linarith only [hr]⟩
  filter_upwards [get hl hr ot,ae_restrict_of_ae ord,
    ae_restrict_mem (μ := volume) (measurableSet_Icc (a := t+P.τ) (b := t+2*P.τ))]
      with r data or' lag
  have inside : r ∈ Icc (0:ℝ) T :=
    ⟨by linarith only [hl,lag.1,P.hτ],by linarith only [hr,lag.2,P.hshort]⟩
  have elapsed : r-t ∈ Icc P.τ (2*P.τ) :=
    ⟨by linarith only [lag.1],by linarith only [lag.2]⟩
  intro _ i j z
  obtain ⟨h⟩ := data elapsed (or' inside) z
  exact ⟨direction_of_models (G := G) (U := shift U x) (z := z) (V := V)
    h i j ot.1.simple (ot.2.1.1.trans_lt hv)⟩

/-- A single short-pair predicate supplies both clocks. First reach
almost every t from the left. Only after t is fixed select the sequence
to its right. The discarded terminal times need no uniformity in t. -/
theorem strips (b : Bounds (slab F U P x T a k) c p)
    (hθ : θ ∈ Ioc (0:ℝ) 1) (count : Count c θ)
    (choices : ∀ l ∈ Icc P.τ (2*P.τ), Nonempty (Choice p (slab F U P x T a k) c P l))
    (hv : a < V)
    (physical : ∀ᵐ y : ℝ, y ∈ Icc 0 T → PhysicalTimes.Ordinary G F Ω U q.speed (x+y))
    (caps : ∀ᵐ y : ℝ, y ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (x+y))
    (models : Models q a k θ c p) : LongWindow.Strips q a k V := by
  let w := slab F U P x T a k
  have ord := ordinary q b.sound.le physical caps
  apply strips_of_pairs q hv ord
  obtain ⟨d,supply⟩ := models
  let edge (u v : ℝ) := v - u < θ → ∀ z, Step w c p (d z) F (shift U x) z u v
  let ok (u : ℝ) := Ordinary q a k u ∧
    ∀ᵐ v : ℝ, v ∈ w.domain → v ∈ Ioo u (u+1) → edge u v
  have good : ∀ᵐ u : ℝ, u ∈ w.domain → ok u := by
    filter_upwards [ord,supply] with u hu hs
    intro mem
    refine ⟨hu mem,?_⟩
    filter_upwards [ord,hs mem (hu mem)] with v hv run
    intro hvT huv small
    exact run hvT (hv hvT) ⟨huv.1,by linarith only [small]⟩
  have pairs : Decay.GoodSteps w.domain ok edge := fun _ _ h => h.2
  have test (y : ℝ) (hy : ok y) : LongBudget.Ordinary w.W w.B w.domain y := hy.1.2.2
  obtain ⟨_,_,left⟩ := Decay.ae_good_chains ordConnected_Icc good pairs hθ.1 hθ.2
  filter_upwards [left,good] with t ht hot
  intro ht₁ ht₂ _
  have tm : t ∈ w.domain := ⟨by linarith only [ht₁],by change t ≤ T; linarith only [ht₂]⟩
  have prev : t-1 ∈ w.domain := ⟨sub_nonneg.mpr ht₁,(sub_le_self _ zero_le_one).trans tm.2⟩
  obtain ⟨s,(_|m),τ,low,high,l,_,lc⟩ := ht tm 1 zero_lt_one prev
  · exact (Nat.not_lt_zero _ l.positive).elim
  have past := clock l test hθ.1 count high.le lc
  obtain ⟨_,_,_,_,right⟩ :=
    Decay.ae_good_chains_from ordConnected_Icc good pairs hθ.1 hθ.2 tm (hot tm)
  filter_upwards [ae_restrict_of_ae right] with r hr
  intro lag _ z
  have short := lag.2.trans P.hshort
  have lt : t < r := sub_pos.mp (P.hτ.trans_le lag.1)
  have rm : r ∈ w.domain := ⟨tm.1.trans lt.le,by change r ≤ T; linarith only [short,ht₂]⟩
  obtain ⟨(_|n),σ,f,_,fc⟩ := hr rm lt
  · exact (Nat.not_lt_zero _ f.positive).elim
  have future := clock f test hθ.1 count short fc
  obtain ⟨choice⟩ := choices _ lag
  exact ⟨Pair.of_steps (back := d z) (front := d z)
    b choice past ⟨low.le,high⟩ future
    (fun a ha => (l.step a ha).2.2 (l.step a ha).2.1 z)
    (fun a ha => (f.step a ha).2.2 (f.step a ha).2.1 z)⟩

end WindowAssembly
end PeriodicEuler
end
end
