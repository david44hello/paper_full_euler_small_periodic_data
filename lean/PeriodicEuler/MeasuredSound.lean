-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SliceLink
public import PeriodicEuler.Working

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
namespace PeriodicEuler
namespace Sound
open RunInput

/-- Tracking in the two directions with the exact Jordan parts of the
physical solver. Local pairs are required only for the countable set of
starts used by the chain selection. -/
structure MeasuredTracking {G : Gas} {base : State} {F : RiemannSolver}
    {Ω : Set State} {c : ℝ} (w : Working G base F Ω c) (p : Coefficients)
    (U : Flow) (b k T : ℝ) (graphs : Graphs G U Ω 0 T) where
  interaction : ℝ → ℕ → ℝ
  observations : ℝ → ℕ → FiniteMeasure ℝ
  pair : ℝ → ℝ → Prop
  available : ∀ x, ∀ᵐ y : ℝ, pair x y
  one : 1 ≤ p.L
  size : w.box.fits p.L
  room : w.pressure.room p.L
  tracking : ∀ Z : Set ℝ, Z.Countable → ∃ z₁ z₂ : Tracking,
    ∀ x ∈ Z, x ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) b k x →
      PhysicalTimes.Ordinary G F Ω U graphs.speed x →
      ∀ y ∈ Icc 0 T, y ∈ Ioo x (x+1) → PhysicalTimes.Ordinary G F Ω U graphs.speed y →
      pair x y → y ∉ range (interaction x) → (∀ n, (observations x n : Measure ℝ) {y} = 0) →
        z₁.SolverEdge p b k x y F U true ∧ z₂.SolverEdge p b k x y F U false

variable {G : Gas} {base : State} {F : RiemannSolver} {U : Flow} {p : Coefficients}
  {Ω : Set State} {c B ρ b k T : ℝ} {w : Working G base F Ω c}

theorem WaveInputs.of_measures (hB : p.bound ≤ B) (hr : ρ ≤ p.radius)
    (inside : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ Ω)
    (supply : 0 < b → 0 ≤ k → 2*b + (2*k + b^2) ≤ ρ → 0 < T →
      (∀ r ∈ Icc 0 T, RegularTime G U r) → ∃ graphs, Nonempty (MeasuredTracking w p U b k T graphs)) :
    WaveInputs G U (soundMass (F.W U)) (F.K U) B ρ b k T := by
  intro hb hk hs hT valid
  obtain ⟨graphs,⟨d⟩⟩ := supply hb hk hs hT valid
  have slicing : PhysicalTimes.Slicing (EntropySlice.augment G U) U graphs.curves
      graphs.speed graphs.D T := by simpa only [zero_add] using graphs.slicing
  let raw := slicing.times w.laws graphs.range hT.le valid
    (fun t ht => inside t ht.1 (valid t ht)) d.interaction d.observations
  let times : Times T := { raw with pair := d.pair, available := d.available }
  let A := soundMass (F.W U)
  let K := F.K U
  obtain ⟨Z, hz, hchain⟩ := times.starts (WaveBounds A K b k)
  obtain ⟨w₁, z₁, tracks⟩ := d.tracking Z hz
  have edge (x : ℝ) (hx : x ∈ Z) (ht : x ∈ Icc (0:ℝ) T) (cap : WaveBounds A K b k x)
      (simple : times.simple x) (y : ℝ) (hy : y ∈ Icc (0:ℝ) T) (hty : y ∈ Ioo x (x+1))
      (good : times.good x y) :=
    let ord : PhysicalTimes.Ordinary G F Ω U graphs.speed y := good.1
    Tracking.solver_edges ord.simple (w.laws.profile ord.physical)
      (tracks x hx ht cap simple y hy hty good.1 good.2.2
        (fun hm => good.2.1 (Or.inl hm)) (fun n => nonpos_iff_eq_zero.mp
          (le_of_not_gt fun hn => good.2.1 (Or.inr (mem_iUnion.mpr ⟨n,hn⟩)))))
  let good (x y : ℝ) := y ∈ Ioo x (x+1) ∧ times.good x y ∧ ∀ v ∈ Z, times.good v y
  refine ⟨⟨fun y => plus (F.sounds (U y)).w, fun y => plus (F.sounds (U y)).z,
    good, ?_, ?_, ?_⟩⟩
  · filter_upwards [times.jumps] with y hy
    intro hmem hbound
    have hsmall : A y ≤ 1 := hbound.1.trans (by
      linarith only [hs.trans (hr.trans (min_le_left _ _)), hb, hk, sq_nonneg b])
    have measured := w.box.exact d.size (valid y hmem).1
      (fun x => w.covers (inside y hmem.1 (valid y hmem) x))
    have ord : PhysicalTimes.Ordinary G F Ω U graphs.speed y := hy hmem
    have hp := w.pressure.exact_pressure d.room measured
      (fun x => w.covers (inside y hmem.1 (valid y hmem) x)) ord.simple le_rfl 0
    rw [measured.profile.sounds_eq]
    exact balance_of_pressure hp d.one hsmall ((le_max_left _ _).trans hB)
  · intro x hx _
    have hne : ∀ᵐ y : ℝ, y ≠ x+1 := by rw [ae_iff]; simp
    filter_upwards [times.ae_good x, times.ae_all hz, hne] with y hy hall hneq
    intro hm hyT
    have hy' : y ∈ Icc 0 T := ⟨hx.1.trans hm.1.le, hyT⟩
    exact ⟨⟨hm.1, hm.2.lt_of_ne hneq⟩, hy hy', hall hy'⟩
  · intro x y M hx hy bounds runs hm
    obtain ⟨_, _, _, hend, hall⟩ := runs.last
    obtain ⟨τ, ⟨hτ, hZ⟩, he, ht⟩ := hchain y hall hend.1 x M hx hy bounds runs
    have steps (i : ℕ) (hi : i < M) := by
      obtain ⟨hi₀, hsi⟩ := hτ.valid i hi.le
      obtain ⟨hlt, hlt', hg⟩ := hτ.step i hi
      exact edge (τ i) (hZ i hi).1 hi₀ (hZ i hi).2 hsi (τ (i+1)) (hτ.valid _ hi).1
        ⟨hlt, by linarith only [hlt']⟩ hg
    have hl := sub_pos.mpr runs.lt
    have htime : (y-x)/2 ≤ τ M - τ 0 := by rw [he]; exact ht
    have hw := Tracking.decay (q := fun r => plus (F.sounds (U r)).w)
      (fun i hi => (steps i hi).1) hτ.positive hb hk (hs.trans hr) (hm.trans hr) hB hl htime
    have hz' := Tracking.decay (q := fun r => plus (F.sounds (U r)).z)
      (fun i hi => (steps i hi).2) hτ.positive hb hk (hs.trans hr) (hm.trans hr) hB hl htime
    rw [he] at hw hz'
    exact ⟨hw, hz'⟩

end Sound
end PeriodicEuler
end
end
