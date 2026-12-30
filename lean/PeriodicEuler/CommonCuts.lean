-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FreezeEntropy

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace PeriodicEuler
open Localize RunInput Limits

namespace Limits.Frozen

/-- Two consecutive periods need a single extra cut. -/
def join (f g : Frozen) : Frozen where
  S x := if x ≤ 1 then f.S x else g.S x
  cuts := insert 1 (f.cuts ∪ g.cuts)
  flat := by
    intro x y hxy h z hz
    by_cases hy : y ≤ 1
    · rw [ite_eq_left hy,ite_eq_left (hz.2.trans hy)]
      exact f.flat x y hxy (fun m hm => h m (by simp [hm])) z hz
    · have hx : 1 ≤ x := by
        by_contra! hx
        exact h 1 (Finset.mem_insert_self ..) ⟨hx,lt_of_not_ge hy⟩
      rw [ite_eq_right hy,ite_eq_right (not_le.mpr (hx.trans_lt hz.1))]
      exact g.flat x y hxy (fun m hm => h m (by simp [hm])) z hz

/-- Clamping to any subinterval preserves the same finite cut set.
Only cuts strictly between the tested points matter. -/
def clamp (f : Frozen) (z : ℝ) : Frozen where
  S x := f.S (clampAt z (z+1) x)
  cuts := f.cuts
  flat := by
    intro x y hxy h w hw
    have mono := clamp_mono z (z+1)
    rcases (mono hw.2).eq_or_lt with he | hlt
    · rw [he]
    have upper : clampAt z (z+1) w < z+1 := lt_of_lt_of_le hlt
      (max_le (by linarith) (min_le_right _ _))
    have lower : z < clampAt z (z+1) y := lt_of_le_of_lt (le_max_left _ _) hlt
    have le : w ≤ clampAt z (z+1) w := by unfold clampAt at *; grind
    have ge : clampAt z (z+1) y ≤ y := by unfold clampAt at *; grind
    exact f.flat x y hxy h _ ⟨hw.1.trans_le le,hlt.le.trans ge⟩ |>.trans
      (f.flat x y hxy h _ ⟨hw.1.trans_le (le.trans hlt.le),ge⟩).symm

end Limits.Frozen

namespace RunInput

/-- A common sequence of tests before the period cut is chosen.
It is valid for all lifts starting in [0,1]. -/
def FrozenFor (u : Profile) (f : ℕ → Frozen) : Prop :=
  ∀ z ∈ Icc (0:ℝ) 1, ∀ (j : ℕ) x, |leftEntropy u z x - ((f j).clamp z).S x| ≤
    1 / ((j : ℝ) + 1)

theorem common_frozen {u : Profile} (hu : PeriodBV u) : ∃ f, FrozenFor u f := by
  obtain ⟨f,hf⟩ := frozen_exists hu 0
  obtain ⟨g,hg⟩ := frozen_exists hu 1
  refine ⟨fun j => (f j).join (g j), ?_⟩
  intro z hz j x
  let a := clampAt z (z+1) x
  have ha : a ∈ Icc z (z+1) := ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  change |entropy (Function.leftLim u a) - (if a ≤ 1 then (f j).S a else (g j).S a)| ≤ _
  split
  next h =>
    have hx : a ∈ Icc (0:ℝ) (0+1) := ⟨hz.1.trans ha.1, by simpa using h⟩
    simpa only [leftEntropy,clamp_eq hx] using hf j a
  next h =>
    have hx : a ∈ Icc (1:ℝ) (1+1) := ⟨(not_le.mp h).le, ha.2.trans (add_le_add_left hz.2 _)⟩
    simpa only [leftEntropy,clamp_eq hx] using hg j a

/-- Index zero (none) records changes. The other indices count the
passages at the cuts of the chosen approximations. -/
abbrev CutIndex (f : ℕ → Frozen) := Option (Σ j : ℕ, ↥(f j).cuts)

structure Passages (s : ℝ) (p : ℕ → ℝ → Row) (f : ℕ → Frozen) (err : ℕ → ℝ) where
  time : ℕ → CutIndex f → FiniteMeasure (Icc s (s+1))
  cap : NNReal
  bound : ∀ n i, (time n i).mass ≤ cap
  events : ℕ → Finset ℝ
  c : ℝ
  positive : 0 < c
  follow : ∀ t ∈ Ioo s (s+1), (∀ n, t ∉ events n) →
    ∀ z ∈ Ioo (0:ℝ) 1, ∀ (j : ℕ) (m : ↥(f j).cuts),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∃ g : Following,
      V ((p n t).lift z) (Ioo (m.val-ρ) (m.val+ρ)) ≤ g.G 0 + err n ∧
      g.passages ≤ c * ((time n (some ⟨j,m⟩)).map Subtype.val : Measure ℝ).real
        (Icc (t-c*ρ) (t+c*ρ)) ∧
      g.changes ≤ c * ((time n none).map Subtype.val : Measure ℝ).real (Icc (t-c*ρ) (t+c*ρ))

/-- Select the subsequence before choosing the observation time, the
period cut, or the subsequence for pointwise convergence of the states. -/
theorem Passages.select {s : ℝ} {p : ℕ → ℝ → Row} {f : ℕ → Frozen} {err : ℕ → ℝ}
    (d : Passages s p f err) (he : Tendsto err atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      ∀ z ∈ Ioo (0:ℝ) 1, ∀ j, ∀ m ∈ ((f j).clamp z).cuts,
        TrackingAt (fun n => (p (σ n) t).lift z) t m := by
  obtain ⟨σ,L,hσ,weak,good⟩ := weak_subsequence d.time d.events d.bound
  refine ⟨σ,hσ,?_⟩
  have avoid (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
  filter_upwards [good, avoid s, avoid (s+1)]
    with t ht hl hr
  intro h z hz j m hm
  let i : CutIndex f := some ⟨j,⟨m,hm⟩⟩
  apply TrackingAt.of_following (weak i) (weak none) (ht.1 i) (ht.1 none) d.positive
    (he.comp hσ.tendsto_atTop)
  have hi : t ∈ Ioo s (s+1) := ⟨h.1.lt_of_ne (Ne.symm hl),h.2.lt_of_ne hr⟩
  filter_upwards [d.follow t hi ht.2 z hz j ⟨m,hm⟩] with ρ hp
  exact hσ.tendsto_atTop.eventually hp

end RunInput
end PeriodicEuler
end
end
