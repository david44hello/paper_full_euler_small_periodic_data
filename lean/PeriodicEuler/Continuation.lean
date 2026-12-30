-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Constant

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler

/-- Restart on the next unit interval at a time where the improved
estimates hold. The two inequalities here have the increments of Lemma 5.2. -/
def Restart (G : Gas) (U : Flow) (A K : ℝ → ℝ) (b l C : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → (s = 0 ∨ RegularTime G U s) → WaveBounds A K b l s →
    (∀ t ∈ Icc s (s + 1), RegularTime G U t) ∧
    (∀ᵐ t : ℝ, t ∈ Icc s (s + 1) →
      WaveBounds A K (A s + C * (l + b^2) * b) (K s + C * b^3) t)

/-- Scalar margins for restarting with the smaller sound and contact bounds b,l. -/
structure Margins (a k b l C : ℝ) : Prop where
  sound : b + C * (l + b^2) * b ≤ a
  contact : l + C * b^3 ≤ k
  sound_le : b ≤ a
  contact_le : l ≤ k

theorem exists_good_time {p : ℝ → Prop} {x y : ℝ} (hxy : x < y) (hp : ∀ᵐ t : ℝ, p t) :
    ∃ t ∈ Ioo x y, p t :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo x y) ≠ 0 by rw [Real.volume_Ioo]; exact
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne') (ae_restrict_of_ae hp)

theorem continuation {G : Gas} {U : Flow} {A K : ℝ → ℝ} {a k b l C : ℝ}
    (m : Margins a k b l C) (h0 : WaveBounds A K b l 0)
    (step : Restart G U A K b l C)
    (improve : ∀ T : ℝ, 0 < T → Controlled G U A K a k T →
      ∀ᵐ s : ℝ, s ∈ Icc 0 T → WaveBounds A K b l s) :
    ∀ t : ℝ, 0 ≤ t → ∃ T : ℝ, t < T ∧ Controlled G U A K a k T := by
  have hstart : WaveBounds A K a k 0 := ⟨h0.1.trans m.sound_le, h0.2.trans m.contact_le⟩
  have extend (s : ℝ) (hs : 0 ≤ s) (hv : s = 0 ∨ RegularTime G U s)
      (h : WaveBounds A K b l s) :
      (∀ t ∈ Icc s (s + 1), RegularTime G U t) ∧
      (∀ᵐ t : ℝ, t ∈ Icc s (s + 1) → WaveBounds A K a k t) := by
    obtain ⟨hval, he⟩ := step s hs hv h
    refine ⟨hval, ?_⟩
    filter_upwards [he] with t ht
    intro hts
    exact ⟨(ht hts).1.trans ((add_le_add_left h.1 _).trans m.sound),
      (ht hts).2.trans ((add_le_add_left h.2 _).trans m.contact)⟩
  have run (n : ℕ) : Controlled G U A K a k (1 + (n : ℝ) / 2) := by
    induction n with
    | zero =>
      obtain ⟨hv, he⟩ := extend 0 le_rfl (Or.inl rfl) h0
      simp only [zero_add] at hv he
      simpa using (show Controlled G U A K a k 1 from ⟨hv, hstart, he⟩)
    | succ n ih =>
      let T := 1 + (n : ℝ) / 2
      have hT : 1 ≤ T := by unfold T; linarith [(Nat.cast_nonneg (α := ℝ) n)]
      obtain ⟨s, ⟨hs,hs'⟩, better⟩ := exists_good_time
        (show T - 1/2 < T by linarith) (improve T (by linarith) ih)
      have hs0 : 0 ≤ s := by linarith
      have hsT : s ∈ Icc 0 T := ⟨hs0,hs'.le⟩
      obtain ⟨hv, he⟩ := extend s hs0 (Or.inr (ih.valid s hsT)) (better hsT)
      rw [Nat.cast_succ, show 1 + ((n : ℝ) + 1)/2 = T + 1/2 by unfold T; ring]
      refine ⟨?_, hstart, ?_⟩
      · rintro t ⟨ht,ht'⟩
        by_cases h : t ≤ T
        · exact ih.valid t ⟨ht,h⟩
        · exact hv t ⟨by linarith, by linarith⟩
      · filter_upwards [ih.bounds, he] with t hprev hnext
        rintro ⟨ht,ht'⟩
        by_cases h : t ≤ T
        · exact hprev ⟨ht,h⟩
        · exact hnext ⟨by linarith, by linarith⟩
  intro t _
  obtain ⟨n, hn⟩ := exists_nat_gt (2*t)
  exact ⟨_, by linarith, run n⟩

/-- The lower semicontinuity principle required at an arbitrary time. -/
def LowerVariation (U : Flow) : Prop :=
  ∀ t b : ℝ, 0 ≤ t → (∀ ε : ℝ, 0 < ε →
    ∃ s ∈ Ioo t (t + ε), VarLe (U s) b) → VarLe (U t) b

/-- Continuation and the passage from almost every to every time, with
the input inequalities for the trajectory displayed separately. -/
theorem global_of_estimates {G : Gas} {u : Profile} {U : Flow} {A K : ℝ → ℝ}
    {a k b l C V : ℝ} (hu : U 0 = u)
    (m : Margins a k b l C) (h0 : WaveBounds A K b l 0)
    (step : Restart G U A K b l C)
    (improve : ∀ T : ℝ, 0 < T → Controlled G U A K a k T →
      ∀ᵐ s : ℝ, s ∈ Icc 0 T → WaveBounds A K b l s)
    (variation : ∀ t : ℝ, 0 ≤ t → RegularTime G U t →
      WaveBounds A K a k t → VarLe (U t) V)
    (lsc : (∀ t ≥ 0, PeriodBV (U t)) → LowerVariation U) : GlobalBound G u U V := by
  have run := continuation m h0 step improve
  have valid (t : ℝ) (ht : 0 ≤ t) : RegularTime G U t := by
    obtain ⟨T, hT, hr⟩ := run t ht
    exact hr.valid t ⟨ht,hT.le⟩
  refine ⟨⟨hu,valid⟩, fun t ht => lsc (fun s hs => (valid s hs).1) t V ht ?_⟩
  · intro ε hε
    obtain ⟨T, hT, hr⟩ := run (t + ε) (by linarith)
    obtain ⟨s, hs, h⟩ := exists_good_time (show t < t + ε by linarith) hr.bounds
    have hm : s ∈ Icc 0 T := ⟨ht.trans hs.1.le, hs.2.le.trans hT.le⟩
    exact ⟨s,hs,variation s hm.1 (hr.valid _ hm) (h hm)⟩

end PeriodicEuler
end
end
