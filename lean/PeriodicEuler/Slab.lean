-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Working

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff
namespace PeriodicEuler
open FrontConvergence

/-- The time and slice bounds of the line semigroup on one compact
window. The constant can depend on the particular line solution. -/
def LineBounds {G : Gas} {base : State} (L : LineInput G base) :=
  ∀ V, L.line V → ∃ K : ℝ, 0 ≤ K ∧
    (∀ t ∈ Icc (0:ℝ) 1, VarLe (V t) K) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → gap 0 1 (V s) (V t) ≤ K * (t-s)

structure Slab (U : Flow) (T K : ℝ) : Prop where
  nonneg : 0 ≤ K
  tv : ∀ t ∈ Icc 0 T, VarLe (U t) K
  time : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → gap 0 1 (U s) (U t) ≤ K * (t-s)

variable {G : Gas} {base : State} {L : LineInput G base} {u : Profile} {U V : Flow}
  {R : Set ℝ} {s t r a b K H : ℝ}

theorem Slab.step (prev : Slab U s K) (hs : 0 ≤ s) (hr : r ∈ Icc (0:ℝ) 1)
    (bv : ∀ t ∈ Icc 0 (s+r), PeriodBV (U t))
    (new : Slab (fun z => U (s+z)) 1 H) : Slab U (s+r) (max K H) := by
  have right (a b : ℝ) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ s+r) :
      gap 0 1 (U a) (U b) ≤ max K H * (b-a) := by
    have hh := new.time (a-s) (b-s) (sub_nonneg.mpr ha)
      (sub_le_sub_right hab s) (by linarith [hr.2])
    rw [add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hab))
  have left (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s) :
      gap 0 1 (U a) (U b) ≤ max K H * (b-a) :=
    (prev.time a b ha hab hb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hab))
  refine ⟨prev.nonneg.trans (le_max_left _ _),?_,?_⟩
  · intro t ht
    rcases le_total t s with he | he
    · exact (prev.tv t ⟨ht.1,he⟩).weaken (le_max_left _ _)
    have h := new.tv (t-s) ⟨sub_nonneg.mpr he, by linarith [ht.2,hr.2]⟩
    rw [add_sub_cancel] at h
    exact h.weaken (le_max_right _ _)
  intro a b ha hab hb
  rcases le_total b s with h | h
  · exact left a b ha hab h
  rcases le_total s a with h' | h'
  · exact right a b h' hab hb
  refine (gap_triangle (bv a ⟨ha,hab.trans hb⟩) (bv s ⟨hs,h.trans hb⟩)
    (bv b ⟨ha.trans hab,hb⟩)).trans ?_
  exact (add_le_add (left a s ha h' le_rfl) (right s b le_rfl h hb)).trans_eq (by ring)

/-- Line estimates pass to the periodic trajectory on each reached
slab by finite concatenation. The bound need not be uniform in T. -/
theorem MaximalFlow.slab (mx : MaximalFlow L u U R) (line : LineBounds L)
    (ht : t ∈ R) : ∃ K, Slab U t K := by
  refine mx.graph.induction_on (P := fun y => ∃ K, Slab U y K) ?_ ?_ ht
  · have hu := (mx.regular 0 mx.graph.zero_mem).1
    let e := eVariationOn (U 0) (Icc 0 1)
    refine ⟨e.toReal,ENNReal.toReal_nonneg,?_,?_⟩
    · intro a ha
      rw [le_antisymm ha.2 ha.1]
      exact ⟨ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal hu.2.2).symm.le⟩
    intro a b h₁ h₂ h₃
    have : a = b := by linarith
    simp [this,gap]
  intro s hs ih δ small hd patch r hr
  obtain ⟨K,hK⟩ := ih
  obtain ⟨V,hV,agree⟩ := patch.two_periods small hd
  obtain ⟨H,hn,hv,lip⟩ := line V hV
  have last : s+r ∈ R := (mx.graph.restart hs small hd).1
    ⟨le_add_of_nonneg_right hr.1,add_le_add_right hr.2 _⟩
  have same (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : EqOn (U (s+a)) (V a) (Icc (0:ℝ) 1) :=
    (agree a ha).mono (Icc_subset_Icc le_rfl (by norm_num : (1:ℝ) ≤ 2))
  refine ⟨_,hK.step (mx.graph.nonneg hs) hr
    (fun t ht => (mx.regular _ (mx.graph.downward last ht)).1) (H := H) ⟨hn,?_,?_⟩⟩
  · intro a ha
    exact ⟨hn,(eVariationOn.congr (same a ha)).le.trans (hv a ha).2⟩
  intro a b ha hab hb
  refine le_trans (le_of_eq ?_) (lip a b ha hab hb)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  exact congrArg₂ dist (same _ ⟨ha,hab.trans hb⟩ hx) (same _ ⟨ha.trans hab,hb⟩ hx)

open EntropySlice (Curves Diffuse Variables BVChain)

/-- The cylinder BV assertion, reduced to an interior formula in Background.
It concerns arbitrary periodic paths with bounded spatial variation
and Lipschitz time dependence in L¹, under a smooth change of variables.
No gas law, equation, entropy sign or wave estimate enters it. -/
def CylinderSlicing : Prop :=
  ∀ (U : Flow) (V : Set State) (T K : ℝ), IsCompact V → 0 < T →
    Slab U T K → (∀ t ∈ Icc 0 T, PeriodBV (U t)) → (∀ t ∈ Icc 0 T, ∀ x, U t x ∈ V) →
    ∀ f : State → Variables, (∀ y ∈ V, ContDiffAt ℝ 1 f y) →
      ∃ (curves : Curves) (speed : ScalarField),
        (∀ᵐ t ∂volume.restrict (Icc 0 T), curves.Covers U t) ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∃ D : Diffuse,
          D.range ⊆ f '' V ∧ BVChain (fun r x => f (U r x)) curves speed D s t

theorem MaximalFlow.graphs {Ω : Set State} {F : RiemannSolver} {c : ℝ}
    (mx : MaximalFlow L u U R) (line : LineBounds L) (slice : CylinderSlicing)
    (w : Working G base F Ω c) (compact : IsCompact Ω)
    (inside : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ Ω)
    {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (ht : RegularTime G U (x+T)) :
    Nonempty (Graphs G U Ω x T) := by
  have last := (mx.domain _).mp ht.1
  obtain ⟨K,slab⟩ := mx.slab line last
  have valid (t : ℝ) (h : t ∈ Icc 0 (x+T)) := mx.regular t (mx.graph.downward last h)
  have smooth (y : State) (hy : y ∈ Ω) : ContDiffAt ℝ 1 (EntropySlice.lift G) y := by
    have vol : ContDiffAt ℝ 1 G.volumeAt y :=
      ((w.laws.regular y hy).vol_smooth.comp y contDiffAt_snd).of_le (by simp)
    exact (vol.prodMk contDiffAt_snd.snd).prodMk (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have total := add_pos_of_nonneg_of_pos hx hT
  obtain ⟨C,speed,cover,chain⟩ := slice U Ω _ _ compact total slab (fun t h => (valid t h).1)
    (fun t h => inside _ h.1 (valid t h)) _ smooth
  obtain ⟨D,range,full⟩ := chain 0 (x+T) le_rfl total.le le_rfl
  exact ⟨speed,C,D,⟨full,cover⟩,range, fun s t hs hst ht =>
    chain _ _ (add_nonneg hx hs) (add_le_add_right hst _) (add_le_add_right ht _)⟩

end PeriodicEuler
end
end
