-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SampleTogether
public import PeriodicEuler.CrossingGeometry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PeriodicEuler
open FrontConvergence

namespace Sampling

/-- One mesh per accuracy suffices for the actual sampled state,
its three wave measures and the initial fans. -/
structure Plan (F : RiemannSolver) (u : Profile) where
  Ω : Set State
  B : ℝ
  J : ℝ
  M : ℝ
  D : ℝ
  L : ℝ
  K : ℝ
  solver : SolverEstimates F Ω B J M D
  chart : RiemannChart F Ω L K
  inside : InChart u Ω
  exact : F.OnProfile u B D
  η : ℕ → ℝ
  vanish : Tendsto η atTop (𝓝 0)
  bad : Set Circle
  grid : ∀ n, CircleMesh (combined exact) bad (η n)

namespace Plan

variable {F : RiemannSolver} {u : Profile} {Ω : Set State} {B J M D L K : ℝ}
  {η : ℕ → ℝ} {bad : Set Circle}

theorem exists_plan (solver : SolverEstimates F Ω B J M D) (hd : 0 ≤ D)
    (chart : RiemannChart F Ω L K) (hu : PeriodBV u) (inside : ∀ x, u x ∈ Ω)
    (he : ∀ n, 0 < η n) (vanish : Tendsto η atTop (𝓝 0)) (null : volume bad = 0) :
    ∃ p : Plan F u, p.η = η ∧ p.bad = bad ∧ p.L = L ∧ p.K = K ∧
      ∀ n i, i ≤ (p.grid n).grid.n → ContinuousAt u ((p.grid n).grid.cut i) := by
  have h := solver.onProfile hd hu inside
  choose g hg using fun n => CircleMesh.exists_continuous_mesh (combined h) hu null (he n)
  exact ⟨⟨Ω,B,J,M,D,L,K,solver,chart,inChart_of_closed hu solver.closed
    (range_subset_iff.mpr inside),h,η,vanish,bad,g⟩,rfl,rfl,rfl,rfl,hg⟩

variable (p : Plan F u)

def sample (n : ℕ) : Profile := (p.grid n).sampleProfile u

def W := mass p.exact
def coeff := 2 * p.L * p.K ^ 2

theorem nonneg : 0 ≤ p.coeff :=
  mul_nonneg (mul_nonneg (by norm_num) p.chart.w.nonneg) (sq_nonneg _)

theorem sampled (n : ℕ) : F.OnProfile (p.sample n) p.B p.D :=
  (p.grid n).profile p.solver p.inside.right

theorem initial : Tendsto (fun n => gap 0 1 (p.sample n) u) atTop (𝓝 0) :=
  Drift.Cells.initial p.exact.bv (Eventually.of_forall fun n => (p.sampled n).bv)
    (Eventually.of_forall fun n => (p.grid n).cells) p.vanish

theorem signed (n : ℕ) :
    SignedSamples (p.grid n).mesh (packet (p.sampled n)) (packet p.exact) p.W p.coeff (p.η n) :=
  (p.grid n).samples p.chart p.inside (p.sampled n)

theorem restart (n : ℕ) :
    ShortLink.Sampled (F.sounds (p.sample n)) (F.sounds u) p.W p.coeff (p.η n) := by
  rw [(p.sampled n).sounds_eq,p.exact.sounds_eq]
  exact ⟨_,(p.signed n).w,(p.signed n).z⟩

open UnitInteractions

/-- Splitting is allowed for each newborn rarefaction. The rosters
are counted once at the seam, just as in the signed comparison. -/
structure Fans (n : ℕ) (d : PrefixLink.History) where
  w : Circle → Multiset ℝ
  z : Circle → Multiset ℝ
  wsplit : ∀ q ∈ (p.grid n).mesh.nodes, Output 0 ((p.sampled n).acoustic.μw {q}) (w q)
  zsplit : ∀ q ∈ (p.grid n).mesh.nodes, Output 0 ((p.sampled n).acoustic.μz {q}) (z q)
  sounds : d.sounds 0 = (∑ q ∈ (p.grid n).mesh.nodes, w q) + ∑ q ∈ (p.grid n).mesh.nodes, z q
  contacts : d.contacts 0 = ∑ q ∈ (p.grid n).mesh.nodes, front ((p.sampled n).μc {q})

theorem packets {n : ℕ} {d : PrefixLink.History} {r : OneStep.Run}
    (f : p.Fans n d) (phys : PrefixLink.Physical r d) :
    PrefixLink.Sampled r (F.measurements u).1.total (F.measurements u).2 p.W p.coeff (p.η n) := by
  rw [p.exact.measurements_eq]
  exact PrefixLink.Sampled.of_packets (μ := packet (p.sampled n)) (ν := packet p.exact)
    phys (p.signed n).w (p.signed n).z (p.signed n).k f.wsplit f.zsplit f.sounds f.contacts

end Plan

end Sampling

open PrefixLink.CrossingGeometry

/-- Finite executions with physical samples, labelled binary events,
and a common accuracy envelope. -/
structure Executions (F : RiemannSolver) (U : Flow) (s : ℝ)
    (R : ℕ → OneStep.Run) (err : ℕ → ℝ) (b l c : ℝ)
    (Ω : Set State) (δ chart C : ℝ) where
  scale : OneStep.Scale b l c
  constants : PrefixLink.Constants chart δ C c
  vanish : Tendsto err atTop (𝓝 0)
  mesh : Sampling.Plan F (U s)
  envelope : ∀ᶠ n in atTop, PrefixLink.samplingError mesh.W mesh.coeff (mesh.η n) ≤ err n
  start : ∀ n, (R n).profile s = mesh.sample n
  events : ∀ᶠ n in atTop, ∃ d : Diagram, d.Execution (R n) Ω δ chart C b l ∧
    Nonempty (mesh.Fans n d.history)

namespace Executions
variable {F : RiemannSolver} {U : Flow} {s : ℝ} {R : ℕ → OneStep.Run} {err : ℕ → ℝ}
  {b l c δ chart C : ℝ} {Ω : Set State}
  (h : Executions F U s R err b l c Ω δ chart C)

include h in
theorem labels :
    PrefixLink.Tracking R err (soundMass (F.W U) s) (F.K U s) b l c Ω δ chart C := by
  apply PrefixLink.Tracking.of_diagrams h.scale h.constants h.vanish
  · filter_upwards [h.events,h.envelope] with n hn he
    obtain ⟨d,run,⟨fans⟩⟩ := hn
    have phys := Diagram.physical run.layout run.labels run.reads
    exact ⟨_,_,_,h.mesh.packets fans phys,he⟩
  exact h.events.mono fun _ hh => hh.imp fun _ he => he.1

include h in
theorem initial : Tendsto (fun n => gap 0 1 ((R n).profile s) (U s)) atTop (𝓝 0) :=
  h.mesh.initial.congr (fun n => congrArg (fun v => gap 0 1 v (U s)) (h.start n).symm)

theorem cells (n : ℕ) : Drift.Cells (U s) ((R n).profile s) (h.mesh.η n) := by
  rw [h.start]
  exact (h.mesh.grid n).cells

theorem sampled (n : ℕ) : ShortLink.Sampled (F.sounds ((R n).profile s)) (F.sounds (U s))
    h.mesh.W h.mesh.coeff (h.mesh.η n) := by
  rw [h.start]
  exact h.mesh.restart n

end Executions
end PeriodicEuler
end
end
