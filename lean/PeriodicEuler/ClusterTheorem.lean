-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Prepared
public import PeriodicEuler.SharpSum

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
namespace PeriodicEuler
open Budget

/-- The interior estimate and both sums. I is the interval for the
entropy supremum and D the domain of the peak windows. The two
multipliers in the chain of inequalities can differ. -/
structure ClusterEstimates (U : Flow) (W : ℝ → Waves) (B C C' a k δ : ℝ)
    (D I : Set ℝ) : Prop where
  interior : ∀ᵐ t : ℝ, 1 ≤ t → t + 1 ∈ D →
    ∃ P, IsPeak (clusterSize W B) (window D (t-1) (t+1)) P ∧
      clusterSize W B t ≤ C * (periodEntropy U (t+1) - periodEntropy U t) +
        C * (k+a^2)^3 * P
  peaks : ∀ n : ℕ, IsPeak (clusterSize W B) (window D n (n+1)) (unitPeaks W B D n)
  empty : ∀ n : ℕ, volume (window D n (n+1)) = 0 → unitPeaks W B D n = 0
  summable : Summable (unitPeaks W B D)
  sharp : (∑' n, unitPeaks W B D n) ≤ C * (entropyGainSup U I + a^3)
  budget : C * (entropyGainSup U I + a^3) ≤ C' * (δ^2 + a^3)

def Parameters.clusterConstant (p : Parameters) :=
  max p.sumConstant (max p.factor (sourceFactor p.X p.Y * p.P))

theorem Parameters.clusterConstant_pos (p : Parameters) : 0 < p.clusterConstant :=
  p.sumConstant_pos.trans_le (le_max_left _ _)

variable {U : Flow} {W : ℝ → Waves} {p : Parameters} {a k δ : ℝ}
  {D I : Set ℝ} {E : ℝ → ℝ}

theorem ClusterEstimates.of_control
    (ctrl : ClusterControl D (clusterSize W p.B) E p.factor
      (sourceFactor p.X p.Y * p.error a k) (p.D*a^3) (p.D*(2*δ)^2))
    (sharp : SharpSum U W p (2*δ) a D I)
    (energy : ∀ t ∈ D, E t = periodEntropy U t) (ha : 0 ≤ a) (hk : 0 ≤ k) :
    ClusterEstimates U W p.B p.clusterConstant (p.clusterConstant*(4*p.D)) a k δ D I := by
  have hC := p.clusterConstant_pos
  have grow : p.factor ≤ p.clusterConstant := (le_max_left _ _).trans (le_max_right _ _)
  have cost : sourceFactor p.X p.Y * p.P ≤ p.clusterConstant :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_,sharp.isPeak,sharp.eq_zero_of_null,sharp.summable,?_,?_⟩
  · filter_upwards [ctrl.interior] with t ht
    intro ht₀ ht₁
    have ht' : t ∈ D := ctrl.initial ht₁ (by linarith) (by linarith)
    have gain : 0 ≤ E (t+1) - E t := sub_nonneg.mpr (ctrl.entropy
      (show 0 ≤ t by linarith) (show 0 ≤ t+1 by linarith) (by linarith : t ≤ t+1))
    obtain ⟨P,hP,h⟩ := ht ht₀ ht₁
    refine ⟨P,hP,h.trans ?_⟩
    rw [← energy _ ht₁,← energy _ ht',Parameters.error,← mul_assoc (sourceFactor _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_right grow gain)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost (by positivity)) hP.nonneg)
  · exact sharp.sharp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg sharp.gain_nonneg (by positivity)))
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [sharp.gain_le,mul_le_mul_of_nonneg_right p.hD (pow_nonneg ha 3),
      pow_nonneg ha 3]

variable {G : Gas} {base : State} {F : RiemannSolver} {L : LineInput G base}
  {ch : ThermalChart G base} {r B : ℝ}

/-- Each threshold has common constants for every eligible datum,
every capped window and the half-line, including a zero cap. -/
def ClusterClaimAt (L : LineInput G base) (F : RiemannSolver) (B : ℝ) : Prop :=
  ∃ C C' η : ℝ, 0 < C ∧ 0 < C' ∧ 0 < η ∧
    ∀ a k δ, 0 ≤ a → 0 ≤ k → a+k ≤ η → δ ≤ η →
    ∀ u : Profile, (∀ x, dist (u x) base ≤ δ) → ∀ U R, MaximalFlow L u U R →
      (∀ T > 0, Controlled G U (soundMass (F.W U)) (F.K U) a k T →
        ClusterEstimates U (F.W U) B C C' a k δ (Icc 0 T) (Ico 0 T)) ∧
      ((∀ T ≥ 0, Controlled G U (soundMass (F.W U)) (F.K U) a k T) →
        ClusterEstimates U (F.W U) B C C' a k δ (Ici 0) (Ici 0))

theorem Prepared.cluster_claim (p : Prepared L F ch.d ch.A ch.H r B) : ClusterClaimAt L F B := by
  let q := p.q.p.toParameters
  have hC := q.clusterConstant_pos
  have hD := zero_lt_one.trans_le q.hD
  refine ⟨q.clusterConstant,q.clusterConstant * (4*q.D),min p.cap p.q.p.d₀,
    hC,by positivity,lt_min p.cap_pos p.q.p.initial,?_⟩
  intro a k δ ha hk small le u close U R mx
  have step {T : ℝ} := p.segment (T := T) mx close (le.trans (min_le_right _ _)) ha hk
    (small.trans (min_le_left _ _))
  rw [← p.threshold]
  constructor
  · intro T hT ht
    obtain ⟨seg⟩ := step hT ht
    exact ClusterEstimates.of_control (seg.control ha hT.le ht) (seg.sharpSum hT ht)
      (fun _ h => by rw [stoppedMean,min_eq_left h.2]) ha hk
  · intro ctrl
    have seg : SegmentFamily G U (F.W U) (F.K U) q (2*δ) a k :=
      fun T hT => step hT (ctrl T hT.le)
    exact ClusterEstimates.of_control (seg.control ha ctrl) (seg.sharpSum ctrl)
      (fun _ _ => rfl) ha hk

/-- Theorem 4.1 and Corollary 4.2 on the trajectories constructed
from one fixed line theory. PeriodicData supplies the finite drawings. -/
theorem periodic_clusters (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (finite : FiniteConstruction gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ B₀ ≥ (1:ℝ),
      ∀ B ≥ B₀, ClusterClaimAt (line.solver r hr) gas.solver.F B := by
  obtain ⟨ch⟩ := gas.thermal_chart
  obtain ⟨r,hr,_,B₀,hB₀,family⟩ := finite.prepare slice (H := ch.H) ch.hd ch.bounds
  exact ⟨r,hr,B₀,hB₀,fun B hB => Prepared.cluster_claim (ch := ch) (family B hB).some⟩

end PeriodicEuler
end
end
