-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Maximal
public import PeriodicEuler.Glue

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace PeriodicEuler

/-- The E2 and E3 line hypotheses used for localization. Neither
periodic existence nor continuation on the circle is an input. -/
structure LineInput (G : Gas) (base : State) extends Localize.LineSolver G base where
  resume : toLineSolver.Resumable
  weak : ∀ V, line V → ∀ t ∈ Icc (0 : ℝ) 1, WeakPeriod.LocalLaws G V t
  rightL1 : ∀ V, line V → ∀ t ∈ Ico (0 : ℝ) 1,
    Tendsto (fun s => eLpNorm (V s - V t) 1 (volume.restrict (Icc (0:ℝ) 1)))
      (𝓝[>] t) (𝓝 0)

variable {G : Gas} {base : State} {L : LineInput G base} {u : Profile} {U : Flow}
  {R : Set ℝ} {δ s t : ℝ}

/-- The exterior of the maximal interval is a convention for a total
Lean function. No estimate below requires bounds on an unreached slice. -/
structure MaximalFlow (L : LineInput G base) (u : Profile) (U : Flow) (R : Set ℝ) : Prop where
  graph : Maximal.Trajectory L.toLineSolver u U R
  domain : ∀ t, PeriodBV (U t) ↔ t ∈ R
  regular : ∀ t ∈ R, RegularTime G U t

theorem LineInput.maximal (L : LineInput G base) (hu : Small base u δ)
    (hd : δ ≤ L.smallRadius) : ∃ U R, MaximalFlow L u U R := by
  obtain ⟨V,S,h,_,hdm⟩ := Maximal.exists_maximal L.toLineSolver L.resume hu
  refine ⟨V,S,h,hdm,fun t ht => h.regular_of_join L.weak hu hd ?_ ht⟩
  exact fun _ _ hs hr => RegularTime.join hs hr

namespace MaximalFlow
variable (h : MaximalFlow L u U R)
include h

theorem extend (hs : s ∈ R) (small : Small base (U s) δ) (hd : δ ≤ L.smallRadius) :
    ∀ t ∈ Icc s (s+1), RegularTime G U t :=
  fun _ ht => h.regular _ ((h.graph.restart hs small hd).1 ht)

theorem interval (hs : 0 ≤ s) (hT : t ∈ R) (hst : s < t) :
    ∃ a : ℝ, 0 ≤ a ∧ s - a ∈ Ico (0:ℝ) 1 ∧
      ∃ V, L.line V ∧ ∀ r ∈ Icc (0:ℝ) 1, EqOn (U (a+r)) (V r) (Icc 0 2) := by
  refine h.graph.induction_on (P := fun b => s < b →
    ∃ a : ℝ, 0 ≤ a ∧ s - a ∈ Ico (0:ℝ) 1 ∧
      ∃ V, L.line V ∧ ∀ r ∈ Icc (0:ℝ) 1, EqOn (U (a+r)) (V r) (Icc 0 2)) ?_ ?_ hT hst
  · intro hbad; linarith
  · intro a ha ih ε hsmall hbound patch r hr hlt
    by_cases hsa : s < a
    · exact ih hsa
    · exact ⟨a,h.graph.nonneg ha,⟨sub_nonneg.mpr (le_of_not_gt hsa),by linarith [hr.2]⟩,
        patch.two_periods hsmall hbound⟩

theorem rightL1 (all : ∀ r ≥ 0, PeriodBV (U r)) : RightL1 U := by
  intro s hs
  have ht : s+1 ∈ R := (h.domain _).mp (all _ (by linarith))
  obtain ⟨a,_,ha,V,hV,matchV⟩ := h.interval hs ht (by linarith)
  have htend : Tendsto (fun r => r-a) (𝓝[>] s) (𝓝[>] (s-a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using sub_lt_sub_right (show s < r from hr) a
  have hm (r : ℝ) (hr : r-a ∈ Icc (0:ℝ) 1) :
      U r =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] V (r-a) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    apply Eventually.of_forall
    intro x hx
    have hf := matchV _ hr (Icc_subset_Icc le_rfl (by norm_num : (1:ℝ) ≤ 2) hx)
    rwa [add_sub_cancel] at hf
  apply ((L.rightL1 V hV _ ha).comp htend).congr'
  filter_upwards [htend.eventually (Ioo_mem_nhdsGT ha.2)] with r hr
  apply eLpNorm_congr_ae
  have hp : 0 ≤ r-a := ha.1.trans hr.1.le
  filter_upwards [hm r ⟨hp,hr.2.le⟩, hm s (Ico_subset_Icc_self ha)] with x hx hy
  simp only [Pi.sub_apply,hx,hy]

end MaximalFlow
end PeriodicEuler
end
end
