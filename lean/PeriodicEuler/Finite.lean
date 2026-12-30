-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Accounting
public import PeriodicEuler.EntropyVariation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler
open Budget

/-- Constants in the entropy and cluster estimates, fixed before the
data. The coefficient of the neighbouring peaks is scaled separately. -/
structure Parameters where
  B : ℝ
  τ : ℝ
  θ : ℝ
  c : ℝ
  X : ℝ
  Y : ℝ
  P : ℝ
  D : ℝ
  H : ℝ
  hτ : 0 < τ
  hshort : 2 * τ ≤ 1
  hθ : 0 < θ
  hc : 0 < c
  hD : 1 ≤ D
  hH : 0 ≤ H

def Parameters.factor (p : Parameters) := 110592 / p.τ * p.c⁻¹
def Parameters.error (p : Parameters) (a k : ℝ) := p.P * (k + a^2)^3
def Parameters.total (p : Parameters) := contactFactor p.θ p.H p.factor p.D

def stoppedMean (U : Flow) (T t : ℝ) := periodEntropy U (min t T)

/-- Data still required from front tracking for one controlled time
interval. The input for each test family concerns only that family. -/
structure FrontData (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Parameters)
    (a k T : ℝ) where
  F : Shocks ℕ
  V : ℝ
  L : ℝ
  small : 0 ≤ sourceFactor p.X p.Y * p.error a k ∧
    6 * (sourceFactor p.X p.Y * p.error a k) ≤ 1
  production : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    F.OnInterval p.c s t ∧ F.ChainRule U s t
  runs : 0 < a → ∀ᵐ t : ℝ, 1 ≤ t → t+1 ≤ T →
    ∀ᵐ r ∂volume.restrict (Icc (t + p.τ) (t + 2*p.τ)),
      let R := p.error a k * peak (clusterSize W p.B) (window (Icc 0 T) (t - 1) (t + 1))
      HasRuns (W t).w p.B p.X p.Y (F.cubes r) R V L ∧
      HasRuns (W t).z p.B p.X p.Y (F.cubes r) R V L
  histories : ∀ s ∈ Icc 0 T, (W s).total ≤ a → K s ≤ k →
    Nonempty (ShortRuns U W s p.θ p.B p.H)

structure Segment (G : Gas) (U : Flow) (W : ℝ → Waves) (K : ℝ → ℝ) (p : Parameters)
    (δ a k T : ℝ) extends FrontData U W K p a k T where
  thermal : Thermal G U T δ p.D
  initialJump : variation (field U entropy 0) ≤ K 0 + p.D * a^3
  contactJump : ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ variation (field U entropy t) + p.D * a^3

variable {G : Gas} {U : Flow} {W : ℝ → Waves} {K : ℝ → ℝ} {p : Parameters} {δ a k T : ℝ}

theorem Segment.shortStep (d : Segment G U W K p δ a k T)
    (s : ℝ) (hs : s ∈ Icc 0 T) (ha : (W s).total ≤ a) (hk : K s ≤ k)
    (t : ℝ) (ht : t ∈ Icc s (s+p.θ)) (_hT : t ≤ T) :
    VarLe (field U entropy t - field U entropy s) (p.H * clusterSize W p.B s) :=
  (d.histories s hs ha hk).some.step t ht

theorem cluster_cap (p : Parameters) {w : Waves} (h : w.total ≤ a) :
    w.clusters p.B ≤ p.D * a^3 := by
  have hp : 0 ≤ w.total := add_nonneg measureReal_nonneg measureReal_nonneg
  exact ((w.bound p.B).2.trans (pow_le_pow_left₀ hp h 3)).trans
    (le_mul_of_one_le_left (pow_nonneg (hp.trans h) 3) p.hD)

theorem Segment.control_of_bounds (d : Segment G U W K p δ a k T) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (h : ∀ᵐ t : ℝ, t ∈ Icc 0 T → (W t).total ≤ a) :
    ClusterControl (Icc 0 T) (clusterSize W p.B) (stoppedMean U T)
      p.factor (sourceFactor p.X p.Y * p.error a k) (p.D * a^3) (p.D * δ^2) := by
  have hD := zero_le_one.trans p.hD
  have hc := p.hc
  apply ClusterControl.of_pay (D := Icc 0 T) (σ := d.F.cubes) (C := 110592) (B := p.c⁻¹) p.hτ p.hshort (by norm_num)
    (by positivity) (fun x y hy hx hxy => ⟨hx,hxy.trans hy.2⟩) d.small (by positivity)
  · intro x hx y _ hxy
    obtain ⟨hb,hch⟩ := d.production (min x T) (min y T) (le_min hx hT)
      (min_le_min_right _ hxy) (min_le_right _ _)
    exact (hb.budget hch).1
  · intro t ht
    unfold stoppedMean
    rw [min_eq_left hT]
    exact d.thermal.gain _ ⟨le_min ht hT,min_le_right _ _⟩
  · filter_upwards [h] with t ht using fun hm => cluster_cap p (ht hm)
  · apply Eventually.of_forall
    intro t ht hmem
    obtain ⟨hb,hch⟩ := d.production t (t+1) (by linarith) (by linarith) hmem.2
    unfold stoppedMean
    rw [min_eq_left hmem.2,min_eq_left (show t ≤ T by linarith [hmem.2])]
    exact (hb.budget hch).2
  · rcases ha.eq_or_lt with hz|pos
    · subst a
      filter_upwards [h] with t ht
      intro h1 hm
      have le : clusterSize W p.B t ≤ 0 := by
        simpa [clusterSize] using cluster_cap p (ht ⟨by linarith only [h1],by linarith only [hm.2]⟩)
      have hp : IsPeak (clusterSize W p.B) (window (Icc 0 T) (t-1) (t+1))
          (peak (clusterSize W p.B) (window (Icc 0 T) (t-1) (t+1))) := by
        apply peak_spec (le_refl (0:ℝ))
        filter_upwards [h] with y hy
        intro mem
        simpa [clusterSize] using cluster_cap p (hy mem.1)
      exact Eventually.of_forall fun r => le.trans (add_nonneg
        (mul_nonneg (by norm_num) (d.F.cubes_nonneg r)) (mul_nonneg d.small.1 hp.nonneg))
    filter_upwards [d.runs pos] with t ht
    intro h1 hm
    filter_upwards [ht h1 hm.2] with r hr
    rw [mul_assoc (sourceFactor p.X p.Y)]
    exact Waves.payment hr.1 hr.2

theorem Segment.control (d : Segment G U W K p δ a k T) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (h : Controlled G U (fun t => (W t).total) K a k T) :
    ClusterControl (Icc 0 T) (clusterSize W p.B) (stoppedMean U T)
      p.factor (sourceFactor p.X p.Y * p.error a k) (p.D * a^3) (p.D * δ^2) := by
  apply d.control_of_bounds ha hT
  filter_upwards [h.bounds] with t ht using fun hm => (ht hm).1

theorem Segment.contacts (d : Segment G U W K p δ a k T) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (h : Controlled G U (fun t => (W t).total) K a k T) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → K t ≤ K 0 + p.total * (δ^2 + a^3) := by
  apply contact_on_interval (d.control ha hT h) p.hθ p.hH (zero_le_one.trans p.hD) ha
    (fun t ht => (h.valid t ht).1.entropy_profile) _ _ d.initialJump d.contactJump
  · intro t ht htT
    apply (d.shortStep 0 (left_mem_Icc.mpr hT) h.start.1 h.start.2 t
      (by simpa using ht) htT).weaken
    exact mul_le_mul_of_nonneg_left (cluster_cap p h.start.1) p.hH
  · filter_upwards [h.bounds] with s hs
    exact fun hm => d.shortStep s hm (hs hm).1 (hs hm).2

end PeriodicEuler
end
end
