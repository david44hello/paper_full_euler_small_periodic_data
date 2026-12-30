-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageCap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PassageCap PrefixLink.CrossingGeometry

private theorem trackingAt_of_window
    {ν : ℕ → Limits.Sound} {t m B : ℝ}
    {w : ℕ → FiniteMeasure ℝ} {W : FiniteMeasure ℝ}
    (hB : 0 < B)
    (hw : Tendsto w atTop (𝓝 W))
    (hW : (W : Measure ℝ) {t} = 0)
    (hwin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      Limits.V (ν n) (Ioo (m-ρ) (m+ρ)) ≤
        B * (w n : Measure ℝ).real (Icc (t-B*ρ) (t+B*ρ))) :
    Limits.TrackingAt ν t m := by
  have he : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds
  refine ⟨w,W,B,fun _ => 0,hw,hW,hB,he,?_⟩
  simpa only [add_zero] using hwin

theorem PassageCap.window_select {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {R : ℕ → OneStep.Run} {err : ℕ → ℝ} {D : ℕ → Diagram}
    {a k b l c δ L C B s : ℝ} {p : ℕ → ℝ → RunInput.Row}
    (h : PrefixLink.Tracking R err a k b l c Ω δ L C)
    (ha : a ≤ b) (hk : k ≤ l)
    (runs : ∀ᶠ q in atTop, (D q).Execution (R q) Ω δ L C b l ∧ Travel (D q) (R q).last C)
    (hB : 0 < B) (f : ℕ → Limits.Frozen)
    (localBound : ∀ t ∈ Ioo s (s+1), (∀ q, t ∉ events (D q) (R q).last s) →
      ∀ z m : ℝ, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ q in atTop,
        Limits.V ((p q t).lift z) (Ioo (m-ρ) (m+ρ)) ≤ B *
          (((crossing (D q) (R q).last s m).map Subtype.val : Measure ℝ).real
            (Icc (t-B*ρ) (t+B*ρ)) +
           ((changes (D q) (R q).last s).map Subtype.val : Measure ℝ).real
            (Icc (t-B*ρ) (t+B*ρ)))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      ∀ z ∈ Ioo (0:ℝ) 1, ∀ j, ∀ m ∈ ((f j).clamp z).cuts,
        Limits.TrackingAt (fun n => (p (σ n) t).lift z) t m := by
  obtain ⟨σ, μ, hσ, hlim, hgood⟩ := PassageCap.select h ha hk runs s f
  refine ⟨σ, hσ, ?_⟩
  have avoid (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by
    simp [ae_iff]
  filter_upwards [hgood, avoid s, avoid (s+1)] with t ht hleft hright
  intro hts z _ j m hm
  have hti : t ∈ Ioo s (s+1) :=
    ⟨lt_of_le_of_ne hts.1 hleft.symm, lt_of_le_of_ne hts.2 hright⟩
  let i : RunInput.CutIndex f := some ⟨j, ⟨m, hm⟩⟩
  let w (n : ℕ) (u : RunInput.CutIndex f) : FiniteMeasure ℝ :=
    (PassageCap.time (D (σ n)) (R (σ n)).last s f u).map Subtype.val
  have hsum : Tendsto (fun n => w n i + w n none) atTop
      (𝓝 (μ i + μ none)) :=
    (hlim i).add (hlim none)
  have hnull : ((μ i + μ none : FiniteMeasure ℝ) : Measure ℝ) {t} = 0 := by
    rw [FiniteMeasure.toMeasure_add, add_apply,
      ht.1 i, ht.1 none, add_zero]
  refine trackingAt_of_window hB hsum hnull ?_
  filter_upwards [localBound t hti ht.2 z m] with ρ hρ
  filter_upwards [hσ.tendsto_atTop.eventually hρ] with n hn
  rw [FiniteMeasure.toMeasure_add, measureReal_add_apply]
  exact hn

end PeriodicEuler
end
end
