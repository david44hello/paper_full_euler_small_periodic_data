-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BackJoin
public import PeriodicEuler.WindowSlicing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace LongWindow
open Sampling (Part)
open CompressionLink (Constants)
open Composite (Runs)

/-! The same neighbouring peak supplies every step of the backward chain
and the two families of forward strips. Use the exact waves at the
ordinary start, independently of the front numbers on later restarts. -/

structure Window where
  W : ℝ → Waves
  B : ℝ
  a : ℝ
  k : ℝ
  T : ℝ
  t : ℝ

namespace Window
variable (w : Window)

def domain := Icc (0:ℝ) w.T
def peakValue := peak (clusterSize w.W w.B) (window w.domain (w.t-1) (w.t+1))
def κ := w.k+w.a^2
def A := 2*w.a

structure Bounded : Prop where
  sound : 0 ≤ w.a
  contact : 0 ≤ w.k
  cap : ∀ᵐ r : ℝ, r ∈ w.domain → (w.W r).total ≤ w.a

theorem Bounded.ordinary {w : Window} (h : w.Bounded) :
    ∀ᵐ r : ℝ, LongBudget.Ordinary w.W w.B w.domain r :=
  LongBudget.ae_ordinary _ h.sound h.cap

end Window

variable {w : Window} {c : Constants} {ι : Type} {J : Finset ι}
  {E V : ℝ} {μ ω : SignedMeasure Circle}

/-- One finite family including all its physical short strips. The same
times are used by every member. The amount of a source and the maximum
width are read from the very same composite runs. -/
structure Family (w : Window) (c : Constants) (J : Finset ι) (E : ℝ) where
  R : ι → Runs
  N : ℕ
  chain : LongBudget.Chain.{0,0,0} J R N
  count : 5*(N:ℝ) ≤ c.M
  scale : ∀ i, LongBudget.Scale (chain.run i).u c w.κ
  acc : LongBudget.Accuracy c J w.κ E
  mesh : ∀ i, Real.sqrt (chain.run i).u.ε ≤ acc.cut
  cost : ∀ i, (chain.run i).sample.cost ≤ acc.e
  start : Fin N → ℝ
  times : ∀ i, start i ∈ w.domain ∩ Ioo (w.t-1) (w.t+1)
  matchTime : ∀ i, ∀ j ∈ J, start i = (R j).T i.val
  ordinary : ∀ i, LongBudget.Ordinary w.W w.B w.domain (start i)
  same : ∀ i, (chain.run i).sample.exact.waves = w.W (start i)
  threshold : ∀ i, (chain.run i).u.B = w.B

namespace Family

variable (h : Family w c J E)

def D (i : ι) := (h.R i).star
def S (i : ι) := (h.R i).sbar w.A

def steps (cap : w.Bounded) : CompressionLink.Steps c J h.D h.S w.κ w.peakValue E :=
  h.chain.atPeak (A := w.A) h.acc h.count (fun _ _ => le_rfl) (fun _ _ => rfl)
    h.scale (by unfold Window.A Window.κ; linarith only [cap.contact]) h.mesh h.cost cap.sound
    cap.cap h.start h.times h.ordinary h.same h.threshold

def stepsOfTrace (cap : w.Bounded) {t : ι → MeshLink.Trace}
    (matchRows : ∀ j ∈ J, t j = MeshLink.Trace.ofRuns (h.R j) w.A) :
    CompressionLink.Steps c J (fun j => (t j).D) (fun j => (t j).S) w.κ w.peakValue E :=
  h.chain.atPeak (A := w.A) h.acc h.count
    (fun j hj => by rw [matchRows j hj]; exact le_rfl)
    (fun j hj => by rw [matchRows j hj]; rfl)
    h.scale (by unfold Window.A Window.κ; linarith only [cap.contact]) h.mesh h.cost cap.sound
    cap.cap h.start h.times h.ordinary h.same h.threshold

end Family

/-- Traces at the adjusted initial cut and at the final incoming cut.
The two maximum-width and decay inequalities are consequences of
the composite estimates. -/
structure Evolution (w : Window) {p : Compression.Scale} (b : MeshLink.Parameters p)
    (R : Runs) where
  rate : ℝ
  η : ℝ
  lo : ℝ
  C : ℝ
  estimate : R.Estimates w.A w.κ rate η lo C
  compat : MeshLink.Compatible b R w.κ rate η lo C

namespace Evolution

variable {p : Compression.Scale} {b : MeshLink.Parameters p} {R : Runs}
  {l r x y : ℝ}

structure Start (h : Evolution w b R) (l r : ℝ) : Prop where
  width : R.D 0 (R.T 0) ≤ b.H*l + b.e
  net : |R.n 0 (R.T 0) - r| ≤ b.e

structure Ends (h : Evolution w b R) (l r x y : ℝ) : Prop where
  width : l ≤ b.H*R.D 0 (R.T 0) + b.e
  net : |R.n 0 (R.T 0) - r| ≤ b.e
  transfer : |R.n (R.M-1) (R.T R.M) - y| ≤ h.C*w.A^2*R.V₁ (R.M-1) + h.η
  finish : R.D (R.M-1) (R.T R.M) ≤ b.H*x + b.e

theorem left (h : Evolution w b R) (s : h.Start l r) :
    MeshLink.Left b (MeshLink.Trace.ofRuns R w.A) l r :=
  h.compat.left h.estimate s.width s.net

theorem right (h : Evolution w b R) (s : h.Ends l r x y) :
    MeshLink.Right b (MeshLink.Trace.ofRuns R w.A) l r x y :=
  h.compat.right h.estimate s.width s.net s.transfer s.finish

end Evolution


variable {p : Compression.Scale} {b : MeshLink.Parameters p} {bad : Set Circle}
  {m : ShockMesh.Mesh ω.totalVariation bad p.ζ} {d : MeshLink.Data m.n} {J₀ : Finset Arc}

structure Forward (w : Window) (m : ShockMesh.Mesh ω.totalVariation bad p.ζ)
    (d : MeshLink.Data m.n) (μ : SignedMeasure Circle) (J : Finset Arc)
    (b : MeshLink.Parameters p) (c : Constants) where
  middle : Family w c (Compression.retained p J (d.initial μ)) p.ζ
  cells : Family w c m.I p.ζ
  midTrace : ∀ j ∈ Compression.retained p J (d.initial μ),
    d.Y j = MeshLink.Trace.ofRuns (middle.R j) w.A
  cellTrace : ∀ i ∈ m.I, d.X i = MeshLink.Trace.ofRuns (cells.R i) w.A
  midEvolution : ∀ j ∈ Compression.retained p J (d.initial μ),
    ∃ h : Evolution w b (middle.R j), h.Start (d.ends j).length (d.sample (d.ends j).middle)
  cellEvolution : ∀ i, ∀ hi : i ∈ m.I, ∃ h : Evolution w b (cells.R i),
    h.Ends (d.div.cell i).length (d.sample (d.div.cell i).carrier)
      (m.arc i hi).length (ω (m.cell i))

def Forward.strips (h : Forward w m d μ J₀ b c) (bound : w.Bounded) :
    MeshLink.Strips m d μ J₀ b c w.κ w.peakValue where
  middle j hj := by
    obtain ⟨e,h₀⟩ := h.midEvolution j hj
    rw [h.midTrace j hj]
    exact e.left h₀
  cells i hi := by
    obtain ⟨e,h₁⟩ := h.cellEvolution i hi
    rw [h.cellTrace i hi]
    exact e.right h₁
  middleSteps := h.middle.stepsOfTrace bound h.midTrace
  cellSteps := h.cells.stepsOfTrace bound h.cellTrace

def Available (w : Window) (μ ω : SignedMeasure Circle) (J : Finset Arc)
    (b : MeshLink.Parameters p) (c : Constants) (V : ℝ) : Prop :=
  ∃ avoid bad : Set Circle, avoid.Countable ∧ volume bad = 0 ∧
    ∀ v : MoveEndpoints.Movement (Part.variation.mass μ) J avoid p.B p.ζ,
    ∀ m : ShockMesh.Mesh ω.totalVariation bad p.ζ,
    ∃ d : MeshLink.Data m.n, d.moved = v.moved ∧ Nonempty (MeshLink.Sample d μ b V) ∧
      Nonempty (Forward w m d μ J b c)

theorem Available.forward (h : Available w μ ω J₀ b c V) (bound : w.Bounded) :
    MeshLink.Available μ ω J₀ b c w.κ w.peakValue V := by
  obtain ⟨avoid,bad,ha,hb,h⟩ := h
  refine ⟨avoid,bad,ha,hb,?_⟩
  intro v m
  obtain ⟨d,move,sample,⟨f⟩⟩ := h v m
  exact ⟨d,move,sample,⟨f.strips bound⟩⟩

/-- Both orientations use the actual lag r−t of the two measured slices.
All three families read their short steps on this window. -/
structure Direction (w : Window) (τ P X Y r : ℝ)
    (μ ω : SignedMeasure Circle) (V : ℝ) where
  const : Constants
  g : Set ℝ
  good : Dense g
  scale : const.Small w.B w.κ
  factor : const.coeff ≤ P
  backward : BackJoin.Families w.W w.B w.a w.k w.T w.t const μ g
  mesh : Compression.Scale
  B : mesh.B = w.B
  K : mesh.K = X
  A : mesh.A = Y
  time : mesh.τ = τ
  coefficients : MeshLink.Parameters mesh
  lag : coefficients.a = r-w.t
  width : const.threshold * w.κ ≤ mesh.ρ
  cell : 8 * const.H ≤ mesh.density / 2
  forward : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ J, w.B * j.length ≤ WaveMass.amount (Part.variation.mass μ) j) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : δ ∈ Ioc 0 (mesh.τ ^ 2),
      Available w μ ω J (MeshLink.accuracy coefficients δ hδ) const V

variable {P : Parameters} {r t x T a k : ℝ} {W : ℝ → Waves}

def Direction.arc (h : Direction w P.τ P.P P.X P.Y r μ ω V) (eq : w.B = P.B)
    (bound : w.Bounded) : ArcRuns P μ ω w.κ w.peakValue V where
  const := h.const
  g := h.g
  good := h.good
  scale := by rw [← eq]; exact h.scale
  factor := h.factor
  backward := h.backward.atPeak h.good bound.cap
  mesh := h.mesh
  B := h.B.trans eq
  K := h.K
  A := h.A
  time := h.time
  coefficients := h.coefficients
  width := h.width
  cell := h.cell
  forward := by
    rw [← eq]
    exact fun J hd hg => (h.forward J hd hg).mono fun _ hδ hi => (hδ hi).forward bound



variable {G : Gas} {F : RiemannSolver} {U : Flow} {Ω : Set State}

/-- Negating the spatial coordinate preserves all scalar window budgets.
The reflected measure is used at each short restart, including its
two initial rosters, so all comparisons are in a single chart. -/
def Window.orient (w : Window) (z : Bool) : Window :=
  {w with W := fun r => (w.W r).orient z}

theorem Window.orient_bound (h : w.Bounded) (z : Bool) : (w.orient z).Bounded := by
  refine ⟨h.sound,h.contact,?_⟩
  filter_upwards [h.cap] with r hr
  intro mem
  exact (Waves.total_orient _ z).trans_le (hr mem)

theorem Window.orient_peak (w : Window) (z : Bool) : (w.orient z).peakValue = w.peakValue := by
  have eq : clusterSize (w.orient z).W w.B = clusterSize w.W w.B :=
    funext fun t => Waves.clusters_orient _ _ _
  unfold Window.peakValue
  change peak (clusterSize (w.orient z).W w.B) _ = _
  rw [eq]
  rfl

def Strips (s : WindowSlicing G F U Ω P x T) (a k V : ℝ) : Prop :=
  ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ≤ T →
    ∀ᵐ r ∂volume.restrict (Icc (t + P.τ) (t + 2*P.τ)),
      let w : Window := ⟨shift (F.W U) x,P.B,a,k,T,t⟩
      ∀ (i : F.OnProfile (U (x+t)) s.B s.d) (j : F.OnProfile (U (x+r)) s.B s.d),
        ∀ z, Nonempty (Direction (w.orient z) P.τ P.P P.X P.Y r
          (stripMeasure z i.acoustic) (stripMeasure z j.acoustic) V)

/-- The absolute caps on the time slab supply the common peak budget
for all five rows of each short step in every disjoint family. -/
theorem Strips.runs {s : WindowSlicing G F U Ω P x T} (h : Strips s a k V)
    (ha : 0 ≤ a) (hk : 0 ≤ k)
    (bounds : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (x+t)) :
    s.Runs a k V := by
  filter_upwards [h] with t ht
  intro hl hr
  let w : Window := ⟨shift (F.W U) x,P.B,a,k,T,t⟩
  have bound : w.Bounded := ⟨ha,hk,bounds.mono fun _ hh hi => (hh hi).1⟩
  filter_upwards [ht hl hr] with r hpair
  intro _ i j z
  obtain ⟨a⟩ := hpair i j z
  have res := a.arc (P := P) rfl (Window.orient_bound bound z)
  rw [Window.orient_peak] at res
  exact ⟨res⟩


end LongWindow
end PeriodicEuler
end
end
