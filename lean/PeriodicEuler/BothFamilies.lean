-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ArcRuns
public import PeriodicEuler.LongWindow
public import PeriodicEuler.PhysicalHistory
public import PeriodicEuler.Working
public import PeriodicEuler.ShortLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
open Budget ShortLink

/-- Finite runs for the short-time entropy comparison. The exact and
sampled signed measures use one solver. The approximation and the
time continuity of the exact solution are derived on the closed step. -/
structure ShortDiagrams {G : Gas} {base : State} (L : Localize.LineSolver G base)
    (models : LineModels L) (F : RiemannSolver) (U : Flow) (s : ℝ) (p : Parameters) where
  factors : EntropyStep.Factors
  seq : ShortSequence L models F U s
  ι : ℕ → Type
  labels : ℕ → Type
  u : ∀ n, Dense.Run (ι n)
  time : p.θ ≤ 1
  hd : 864 ≤ factors.dense
  cost : factors.coeff ≤ p.H
  size : ∀ n, (u n).ε = seq.runs.mesh.η n
  strips : ∀ᶠ n in atTop, (u n).B = p.B ∧
    Nonempty (LongBudget.Windows (labels n) (u n)) ∧
    ∀ I, (u n).Eligible I → Nonempty (Dense.Sections (u n)
      (arcSample (F.sounds (seq.V n s)).waves) ((u n).initial I))
  history : ∀ᵐ t : ℝ, t ∈ Ioo s (s + p.θ) → ∀ᶠ n in atTop,
    Nonempty (StripHistory.Observed F factors (u n) (seq.V n s) (seq.V n t))

variable {G : Gas} {base : State} {L : Localize.LineSolver G base} {F : RiemannSolver}
  {models : LineModels L} {U : Flow} {p : Parameters} {x s a k T K₀ B D : ℝ}

/-- The concentration and endpoint convergence estimates use exactly
the same runs as the assigned histories. -/
def ShortDiagrams.runs (d : ShortDiagrams L models F U s p)
    (formula : FrontConvergence.LineErrorFormula L K₀) (hk : 0 ≤ K₀)
    (small : Small base (U s) L.smallRadius)
    (patch : L.Patched (U s) (fun r => U (s+r)))
    (profile : F.OnProfile (U s) B D) : ShortRuns U (F.W U) s p.θ p.B p.H := by
  have sub : Icc s (s+p.θ) ⊆ Icc s (s+1) := Icc_subset_Icc le_rfl (by linarith [d.time])
  have bv (t : ℝ) (ht : t ∈ Icc s (s+p.θ)) : PeriodBV (U t) := by
    have he : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1, by linarith [(sub ht).2]⟩
    simpa only [add_sub_cancel] using patch.periodBV small le_rfl he
  have eq : F.W U s = (F.sounds (U s)).waves := by
    rw [profile.W_eq, profile.sounds_eq]
    rfl
  refine ShortRuns.ofStrips (D := d.seq.runs.mesh.W) (μ := F.sounds) (V := d.seq.V) (u := d.u) (ℓ := d.labels)
    d.hd d.cost bv
    (fun _ ht => d.seq.continuous formula hk small patch ⟨ht.1,(sub (Ioc_subset_Icc_self ht)).2⟩)
    (fun _ ht => d.seq.periodic (sub ht))
    (fun _ ht => d.seq.convergence formula hk small patch (sub ht))
    (d.seq.runs.mesh.vanish.congr fun n => (d.size n).symm)
    (d.strips.mono fun _ h => ⟨h.1,⟨h.2.1.some.short h.2.2⟩⟩)
    eq d.seq.runs.mesh.nonneg (Eventually.of_forall fun n => by
      rw [d.size n]
      exact d.seq.runs.sampled n) (StripHistory.runs ?_)
  filter_upwards [d.history] with t ht
  intro hi
  exact (ht hi).mono fun n hn => hn.map StripHistory.Observed.data

/-- Compressions and rarefactions are measured at the same pair of
times, in the two orientations of sound. The shock sum in this input
is the sum of the actual downward velocity jumps cubed. -/
structure WindowDiagrams {G : Gas} {base : State} (L : Localize.LineSolver G base)
    (models : LineModels L) (F : RiemannSolver) (U : Flow)
    (p : Parameters) (x a k T : ℝ) where
  jumps : JumpData G U x T p.c
  V : ℝ
  M : ℝ
  directions : 0 < a → ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ≤ T →
    ∀ᵐ r ∂volume.restrict (Icc (t + p.τ) (t + 2*p.τ)),
      let P := peak (clusterSize (shift (F.W U) x) p.B) (window (Icc 0 T) (t-1) (t+1))
      Nonempty (PairRuns p U (F.W U) (x+t) (x+r) (k+a^2) P V M)
  short : ∀ s ∈ Icc (0:ℝ) T, soundMass (F.W U) (x+s) ≤ a → F.K U (x+s) ≤ k →
    Nonempty (ShortDiagrams L models F (shift U x) s p)

/-- Signed strips on the physical trajectory. Jump classification,
absence of positive atoms, and terminal signs are deduced using the
chain rule and the physical shock branches of the selected solver. -/
structure WindowInput {G : Gas} {base : State} (L : Localize.LineSolver G base)
    (models : LineModels L) (F : RiemannSolver) (U : Flow) (Ω : Set State) (p : Parameters) (x a k T : ℝ)
    (w : Working G base F Ω p.c) (graphs : Graphs G U Ω x T) where
  V : ℝ
  strips : 0 < a → LongWindow.Strips (graphs.window (p := p) w) a k V
  short : ∀ s ∈ Icc (0:ℝ) T, soundMass (F.W U) (x+s) ≤ a → F.K U (x+s) ≤ k →
    Nonempty (ShortDiagrams L models F (shift U x) s p)

def WindowInput.diagrams {Ω : Set State} {line : LineInput G base}
    {u : Profile} {R : Set ℝ} {w : Working G base F Ω p.c}
    {fans : LineModels line.toLineSolver}
    {g : Graphs G U Ω x T} (d : WindowInput line.toLineSolver fans F U Ω p x a k T w g)
    (mx : MaximalFlow line u U R) (states : LineRange line Ω) (initial : ∀ y, u y ∈ Ω)
    (hx : 0 ≤ x) (hT : 0 < T) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (valid : ∀ s ∈ Icc (0:ℝ) T, RegularTime G U (x+s))
    (bounds : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (x+t)) :
    WindowDiagrams line.toLineSolver fans F U p x a k T := by
  let result := g.window (p := p) w
  exact ⟨result.jumps mx states initial hx hT valid, d.V, a,fun pos =>
    (result.build mx states initial hx hT valid bounds
      ((d.strips pos).runs ha hk bounds)).directions,d.short⟩

theorem WindowDiagrams.account (d : WindowDiagrams L models F U p x a k T)
    (formula : FrontConvergence.LineErrorFormula L K₀) (hk : 0 ≤ K₀)
    (ready : ∀ s ∈ Icc (0:ℝ) T, soundMass (F.W U) (x+s) ≤ a → F.K U (x+s) ≤ k →
      Small base (U (x+s)) L.smallRadius ∧ L.Patched (U (x+s)) (fun r => U (x+s+r)) ∧
      F.OnProfile (U (x+s)) B D)
    (hs : 0 ≤ sourceFactor p.X p.Y * p.error a k ∧
      6 * (sourceFactor p.X p.Y * p.error a k) ≤ 1)
    (ha : 0 ≤ a)
    (hv : ∀ t ∈ Icc (0:ℝ) T, RegularTime G U (x+t))
    (hb : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (x+t)) :
    Nonempty (FrontData (shift U x) (shift (F.W U) x) (shift (F.K U) x) p a k T) := by
  let W := F.W U
  have hd := zero_le_one.trans p.hD
  have bound : ∀ᵐ t : ℝ, t ∈ Icc 0 T →
      clusterSize (shift W x) p.B t ≤ p.D * a^3 := by
    filter_upwards [hb] with t ht using fun hm => cluster_cap p (ht hm).1
  have hp := peak_neighbours (by positivity) bound
  refine ⟨⟨d.jumps.shocks,d.V,5+4*d.M,hs,d.jumps.production hv,?_,?_⟩⟩
  · intro pos
    filter_upwards [hp,d.directions pos] with t peakBound dirs
    intro ht ht'
    have htime : t ∈ Icc (0:ℝ) T := ⟨by linarith,by linarith⟩
    have hsum := peakBound htime
    filter_upwards [dirs ht ht',ae_restrict_of_ae d.jumps.sums,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := t + p.τ) (b := t + 2*p.τ))]
      with r pair heq hr
    have hr' : r ∈ Icc (0:ℝ) T := ⟨by linarith [hr.1,p.hτ],by linarith [hr.2,p.hshort]⟩
    obtain ⟨⟨w⟩,⟨z⟩⟩ := pair.some.both d.jumps.speed
    change HasRuns _ _ _ _ (d.jumps.shocks.cubes r) _ _ _ ∧
      HasRuns _ _ _ _ (d.jumps.shocks.cubes r) _ _ _
    rw [heq hr']
    exact ⟨w.runs ((le_add_of_nonneg_right (concentration_bounds (W (x+t)).z p.B).1).trans hsum),
      (W (x+t)).z.physical (z.runs ((WaveMass.mirror_concentration _ _).trans_le
        ((le_add_of_nonneg_left (concentration_bounds (W (x+t)).w p.B).1).trans hsum)))⟩
  · intro s hm h₁ h₂
    obtain ⟨small, patch, profile⟩ := ready s hm h₁ h₂
    have fixed : L.Patched (shift U x s) (fun r => shift U x (s+r)) := by
      simpa only [shift,add_assoc] using patch
    exact (d.short s hm h₁ h₂).map fun q => q.runs formula hk small fixed profile

end PeriodicEuler
end
end
