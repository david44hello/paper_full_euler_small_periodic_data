-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Finite
public import PeriodicEuler.Startup
public import PeriodicEuler.Sound
public import PeriodicEuler.Long

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

variable {G : Gas} {u : Profile} {U : Flow} {A K : ℝ → ℝ}
    {δ L C η₀ r η Γ a k : ℝ}

theorem Controlled.restrict {s t : ℝ} (h : Controlled G U A K a k t) (hst : s ≤ t) :
    Controlled G U A K a k s := by
  have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) hst
  refine ⟨fun x hx => h.valid _ (hsub hx),h.start,?_⟩
  filter_upwards [h.bounds] with x hx using fun hmem => hx (hsub hmem)

/-- At the chosen sizes the same trajectory is controlled on every
finite interval. No exceptional set depends on an uncountable family. -/
theorem Estimates.all_times (est : Estimates G u U A K δ L C η₀ r)
    (hd : 0 < δ) (hL : 0 < L) (hΓ : 0 < Γ) (hη : 0 < η) (he : η ≤ η₀)
    (h : BootstrapSize δ L C r η Γ) :
    ∀ T ≥ 0, Controlled G U A K (Γ * δ) (2 * L * δ) T := by
  have hb : 0 < Γ * δ / 2 := by positivity
  have hl : 0 ≤ 3 * L * δ / 2 := by positivity
  have hstep := est.localStep _ _ hb hl
    ((add_le_add h.restart.sound_le h.restart.contact_le).trans h.total)
  have hinit : WaveBounds A K (Γ * δ / 2) (3 * L * δ / 2) 0 :=
    ⟨est.init.1.trans h.start, est.init.2.trans (by linarith [mul_pos hL hd])⟩
  intro T hT
  suffices ∃ t, T < t ∧ Controlled G U A K (Γ * δ) (2 * L * δ) t by
    obtain ⟨t,hlt,hrun⟩ := this
    exact hrun.restrict hlt.le
  apply continuation h.restart hinit hstep _ _ hT
  intro t ht hrun
  have hs := est.sound _ _ _ _ (by positivity) (by positivity) h.total ht hη he h.scale hrun
  have hk := est.contacts _ _ _ (by positivity) (by positivity) h.total ht hrun
  filter_upwards [hs,hk] with s hs' hk'
  intro hmem
  exact ⟨(hs' hmem).trans ((add_le_add_left (add_le_add_left est.init.1 _) _).trans h.improveA),
    (hk' hmem).trans ((add_le_add_left est.init.2 _).trans h.improveK)⟩

theorem ae_of_intervals {P : ℝ → Prop}
    (h : ∀ T > (0:ℝ), ∀ᵐ t : ℝ, t ≤ T → P t) :
    ∀ᵐ t : ℝ, P t := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h (n + 1) (by positivity))] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n (by linarith)

variable {W : ℝ → Waves} {p : Parameters}

def SegmentFamily (G : Gas) (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Parameters) (δ a k : ℝ) :=
  ∀ T : ℝ, 0 < T → Nonempty (Segment G U W K p δ a k T)

/-- Use the finite-interval result at a countable sequence of horizons.
On the interior both the entropy increment and the peak window agree. -/
theorem SegmentFamily.control (hf : SegmentFamily G U W K p δ a k)
    (ha : 0 ≤ a) (run : ∀ T ≥ 0, Controlled G U (fun t => (W t).total) K a k T) :
    ClusterControl (Ici 0) (clusterSize W p.B) (Budget.periodEntropy U)
      p.factor (sourceFactor p.X p.Y * p.error a k) (p.D * a^3) (p.D * δ^2) := by
  have fin (T : ℝ) (ht : 0 < T) := (hf T ht).some.control ha ht.le (run T ht.le)
  have h1 := fin 1 one_pos
  refine ⟨fun _ _ _ hx _ => hx,h1.coeff,h1.small,h1.cap,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    have h0 : 0 ≤ y := hy
    have h := (fin (y+1) (by linarith)).entropy hx hy hxy
    simpa only [stoppedMean,min_eq_left (show x ≤ y+1 by linarith),
      min_eq_left (show y ≤ y+1 by linarith)] using h
  · intro t ht
    have h := (fin (t+1) (by linarith)).gain t ht
    simpa only [stoppedMean,min_eq_left (show t ≤ t+1 by linarith),
      min_eq_left (show 0 ≤ t+1 by linarith)] using h
  · apply ae_of_intervals
    intro T hT
    filter_upwards [(fin T hT).bounded] with t ht using fun hut hm => ht ⟨hm,hut⟩
  · apply ae_of_intervals
    intro T hT
    filter_upwards [(fin (T+1) (by linarith)).interior] with t ht
    intro htT ht1 _
    have hw : window (Icc 0 (T+1)) (t-1) (t+1) = window (Ici 0) (t-1) (t+1) := by
      ext x
      simp only [window,mem_inter_iff,mem_Icc,mem_Ici]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1, h.2.2.trans (by linarith)⟩,h.2⟩
    have hi := ht ht1 ⟨by linarith,by linarith⟩
    simpa only [hw,stoppedMean,min_eq_left (show t+1 ≤ T+1 by linarith),
      min_eq_left (show t ≤ T+1 by linarith)] using hi

theorem SegmentFamily.short (hf : SegmentFamily G U W K p δ a k)
    (run : ∀ T ≥ 0, Controlled G U (fun t => (W t).total) K a k T) :
    ∀ᵐ s : ℝ, 0 ≤ s → ∀ t ∈ Icc s (s + p.θ),
      VarLe (field U entropy t - field U entropy s) (p.H * clusterSize W p.B s) := by
  apply ae_of_intervals
  intro T hT
  have hθ := p.hθ
  obtain ⟨d⟩ := hf (T+p.θ) (by positivity)
  filter_upwards [(run _ (show 0 ≤ T+p.θ by positivity)).bounds] with s hs
  intro hsT hs0 t ht
  have hm : s ∈ Icc 0 (T+p.θ) := ⟨hs0,by linarith⟩
  exact d.shortStep s hm (hs hm).1 (hs hm).2 t ht (ht.2.trans (by linarith))

end PeriodicEuler
end
end
