-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicEuler

/-! Scalar tail estimates for Theorem 5.5(iii). Here A and K are the
essential suprema over the remaining half-line, starting at time s. -/

variable {α k Kinf C C₂ C₃ η₀ κ₀ : ℝ} {A K : ℝ → ℝ}

/-- Absorb the quadratic contact term in the first estimate, with C₃ = 4C. -/
theorem tail_contact_le (hC : 0 ≤ C) (hk : 0 ≤ k) (hsmall : 4 * C * k ≤ 1)
    (h : k ≤ Kinf + C * (α + k)^2) :
    k ≤ 2 * Kinf + 4 * C * α^2 := by
  linarith only [h, mul_nonneg hC (sq_nonneg (α - k)),
    mul_le_mul_of_nonneg_right hsmall hk]

/-- The entropy difference estimate can have its own constant E. -/
theorem tail_entropy_le {D E : ℝ} (hα : 0 ≤ α) (hk : 0 ≤ k) (hE : 0 ≤ E)
    (hsmall : 4 * C * α ≤ 1) (h : k ≤ 2 * Kinf + 4 * C * α^2)
    (hD : D ≤ E * (α + k)^2) :
    D ≤ 4 * E * (Kinf + α)^2 := by
  have hsum : α + k ≤ 2 * (Kinf + α) := by
    linarith only [h, mul_le_mul_of_nonneg_right hsmall hα]
  calc
    D ≤ E * (α + k)^2 := hD
    _ ≤ E * (2 * (Kinf + α))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hα hk) hsum 2) hE
    _ = _ := by ring

/-- Proposition 5.3(ii) in terms of the two tail suprema. The parameter k
is any upper bound on the contact tail at s. -/
def TailSoundBound (A K : ℝ → ℝ) (C₂ η₀ κ₀ : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → 0 < A s → ∀ k η : ℝ, 0 ≤ k → K s ≤ k →
    0 < η → η ≤ η₀ → k + (A s)^2 ≤ κ₀ * η →
    A (s + η / (4 * (k + (A s)^2))) ≤ C₂ / η * (k + (A s)^2) + C₂ * η * A s

/-- Characterization of the essential supremum on each future half-line. -/
def IsTailSup (f A : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ b : ℝ, A s ≤ b ↔ ∀ᵐ r : ℝ, s ≤ r → f r ≤ b

theorem isTailSup_essSup {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ᵐ r : ℝ, 0 ≤ r → 0 ≤ f r ∧ f r ≤ M) :
    IsTailSup f (fun s => essSup f (volume.restrict (Ici s))) := by
  intro s hs b
  have h : ∀ᵐ r ∂volume.restrict (Ici s), 0 ≤ f r ∧ f r ≤ M := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hf] with r hr using fun hsr => hr (hs.trans hsr)
  change essSup f (volume.restrict (Ici s)) ≤ b ↔ ∀ᵐ r : ℝ, r ∈ Ici s → f r ≤ b
  rw [← ae_restrict_iff' measurableSet_Ici]
  constructor
  · intro hb
    have hub : Filter.IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Ici s))) f :=
      ⟨M, h.mono fun _ hr => hr.2⟩
    exact (ae_le_essSup hub).mono fun _ hr => hr.trans hb
  · intro hb
    have : NeZero (volume.restrict (Ici s)) :=
      ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ici]⟩
    exact essSup_le_of_ae_le b hb (Filter.isCoboundedUnder_le_of_eventually_le _
      (x := 0) (h.mono fun _ hr => hr.1))

theorem IsTailSup.antitoneOn {f : ℝ → ℝ} (h : IsTailSup f A) : AntitoneOn A (Ici 0) := by
  intro s hs t ht hst
  apply (h t ht _).mpr
  filter_upwards [(h s hs _).mp le_rfl] with r hr using fun htr => hr (hst.trans htr)

theorem IsTailSup.nonneg {f : ℝ → ℝ} (h : IsTailSup f A)
    (hf : ∀ᵐ r : ℝ, 0 ≤ r → 0 ≤ f r) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ A s := by
  have : NeZero (volume.restrict (Ici s)) :=
    ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ici]⟩
  have hbounds : ∀ᵐ r ∂volume.restrict (Ici s), 0 ≤ f r ∧ f r ≤ A s := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hf, (h s hs _).mp le_rfl] with r hr hr'
    exact fun hsr => ⟨hr (hs.trans hsr), hr' hsr⟩
  obtain ⟨_, h₁, h₂⟩ := hbounds.exists
  exact h₁.trans h₂

/-- Apply the finite-interval Proposition 5.3(ii) with the same bounds
on each interval. A countable exhaustion handles its exceptional sets. -/
theorem tailSoundBound_of_ae {f g : ℝ → ℝ} (hf : IsTailSup f A) (hg : IsTailSup g K)
    (sound : ∀ s T a k η : ℝ, 0 ≤ s → 0 < a → 0 ≤ k → 0 < η → η ≤ η₀ →
      0 < k + a^2 → k + a^2 ≤ κ₀ * η → s + η / (4 * (k + a^2)) ≤ T →
      (∀ᵐ r : ℝ, r ∈ Icc s T → f r ≤ a ∧ g r ≤ k) →
      ∀ᵐ r : ℝ, r ∈ Icc (s + η / (4 * (k + a^2))) T →
        f r ≤ C₂ / η * (k + a^2) + C₂ * η * a) :
    TailSoundBound A K C₂ η₀ κ₀ := by
  intro s hs ha k η hk hks hη hη₀ hκ
  let t := s + η / (4 * (k + (A s)^2))
  have ht : 0 ≤ t := by unfold t; positivity
  apply (hf t ht _).mpr
  have h (n : ℕ) : ∀ᵐ r : ℝ, r ∈ Icc t (t + n) →
      f r ≤ C₂ / η * (k + (A s)^2) + C₂ * η * A s := by
    apply sound s (t + n) (A s) k η hs ha hk hη hη₀ (by positivity) hκ
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
    filter_upwards [(hf s hs _).mp le_rfl, (hg s hs k).mp hks] with r hr hr'
    exact fun hmem => ⟨hr hmem.1, hr' hmem.1⟩
  filter_upwards [ae_all_iff.mpr h] with r hr
  intro htr
  obtain ⟨n, hn⟩ := exists_nat_gt (r - t)
  exact hr n ⟨htr, by linarith only [hn]⟩

/-- The waiting time is at most L / α with C₄ = C₃ + 2. -/
def tailL (C₂ C₃ : ℝ) : ℝ := C₂ * (C₃ + 2)

/-- Simultaneously enforce the admissible range of η and C₂η ≤ 1/4. -/
def tailEtaCap (C₂ η₀ : ℝ) : ℝ := min η₀ (1 / (4 * C₂))

def tailLambda (C₂ C₃ η₀ : ℝ) : ℝ := 8 * tailL C₂ C₃ / tailEtaCap C₂ η₀

/-- Uniform upper bound on A for the halving step, independent of Kinf. -/
def tailRadius (C₂ C₃ η₀ κ₀ : ℝ) : ℝ :=
  min (tailEtaCap C₂ η₀ / (8 * tailL C₂ C₃)) (4 * C₂ * κ₀)

theorem tailL_pos (h₂ : 0 < C₂) (h₃ : 0 ≤ C₃) : 0 < tailL C₂ C₃ := by
  unfold tailL
  positivity

theorem tailLambda_pos (h₂ : 0 < C₂) (h₃ : 0 ≤ C₃) (hη₀ : 0 < η₀) :
    0 < tailLambda C₂ C₃ η₀ := by
  unfold tailLambda tailL tailEtaCap
  positivity

theorem tailRadius_pos (h₂ : 0 < C₂) (h₃ : 0 ≤ C₃) (hη₀ : 0 < η₀) (hκ₀ : 0 < κ₀) :
    0 < tailRadius C₂ C₃ η₀ κ₀ := by
  unfold tailRadius tailL tailEtaCap
  positivity

/-- The second estimate in Theorem 5.5(iii). At the chosen η, each
term of Proposition 5.3(ii) costs at most one quarter of the sound tail. -/
theorem tail_halving {s : ℝ} (h₂ : 0 < C₂) (h₃ : 0 ≤ C₃) (hη₀ : 0 < η₀)
    (hInf : 0 ≤ Kinf) (hA : AntitoneOn A (Ici 0)) (sound : TailSoundBound A K C₂ η₀ κ₀)
    (hs : 0 ≤ s) (hk : K s ≤ 2 * Kinf + C₃ * (A s)^2)
    (hsmall : A s ≤ tailRadius C₂ C₃ η₀ κ₀)
    (hhigh : tailLambda C₂ C₃ η₀ * Kinf < A s) :
    A (s + tailL C₂ C₃ / A s) ≤ A s / 2 := by
  let α := A s
  let L := tailL C₂ C₃
  let θ := tailEtaCap C₂ η₀
  let k := 2 * Kinf + C₃ * α^2
  let κ := k + α^2
  let η := 4 * L / α * (Kinf + α^2)
  have hL : 0 < L := tailL_pos h₂ h₃
  have hθ : 0 < θ := lt_min hη₀ (by positivity)
  have hα : 0 < α := lt_of_le_of_lt
    (mul_nonneg (tailLambda_pos h₂ h₃ hη₀).le hInf) hhigh
  have hk₀ : 0 ≤ k := by unfold k; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hid : η * α = 4 * L * (Kinf + α^2) := by
    unfold η
    rw [mul_right_comm, div_mul_cancel₀ _ hα.ne']
  -- Each summand in η is at most θ / 2.
  have hcap : η ≤ θ := by
    have h₁ : 8 * L * Kinf ≤ α * θ := by
      apply (div_le_iff₀ hθ).mp
      rw [← div_mul_eq_mul_div]
      exact hhigh.le
    have h₂' : α * (8 * L) ≤ θ :=
      (le_div_iff₀ (by positivity : 0 < 8 * L)).mp (le_min_iff.mp hsmall).1
    apply le_of_mul_le_mul_right _ hα
    linarith only [hid, h₁, mul_le_mul_of_nonneg_right h₂' hα.le]
  have hlow : Kinf + α^2 ≤ κ := by
    unfold κ k
    linarith only [hInf, mul_nonneg h₃ (sq_nonneg α)]
  have hupp : κ ≤ (C₃ + 2) * (Kinf + α^2) := by
    unfold κ k
    linarith only [mul_nonneg h₃ hInf, sq_nonneg α]
  have hcharge : 4 * C₂ * κ ≤ η * α := by
    rw [hid]
    unfold L tailL
    linarith only [mul_le_mul_of_nonneg_left hupp h₂.le]
  have hadm : κ ≤ κ₀ * η := by
    have ha : α ≤ 4 * C₂ * κ₀ := (le_min_iff.mp hsmall).2
    apply le_of_mul_le_mul_left _ (show 0 < 4 * C₂ by positivity)
    linarith only [hcharge, mul_le_mul_of_nonneg_left ha hη.le]
  have hwait : η / (4 * κ) ≤ L / α := by
    rw [div_le_div_iff₀ (by positivity) hα]
    linarith only [hid, mul_le_mul_of_nonneg_left hlow hL.le]
  have hfirst : C₂ / η * κ ≤ α / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hη]
    linarith only [hcharge]
  have hsecond : C₂ * η ≤ 1 / 4 := by
    have h := hcap.trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * C₂)).mp h]
  calc
    A (s + L / α) ≤ A (s + η / (4 * κ)) :=
      hA (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) (by gcongr)
    _ ≤ C₂ / η * κ + C₂ * η * α :=
      sound s hs hα k η hk₀ hk hη (hcap.trans (min_le_left _ _)) hadm
    _ ≤ α / 2 := by
      linarith only [hfirst, mul_le_mul_of_nonneg_right hsecond hα.le]

/-- Iterate the halving estimate up to time t. If the rate fails, the
invariant s * A s ≤ L allows one more step before t, at every stage.
Each such step takes at least L / A 0 units of time. -/
theorem tail_iteration {b L t : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hA : AntitoneOn A (Ici 0))
    (half : ∀ s : ℝ, 0 ≤ s → b < A s → A (s + L / A s) ≤ A s / 2)
    (ht : 0 < t) :
    A t ≤ b + 2 * L / t := by
  by_contra! hbad
  have high : b < A t := lt_trans (lt_add_of_pos_right _ (by positivity)) hbad
  have hAt := hb.trans_lt high
  have hA₀ := hAt.trans_le (hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le)
  have hgap : 2 * L < t * A t := by
    rw [mul_comm t, ← div_lt_iff₀ ht]
    linarith only [hb, hbad]
  have hstep₀ : 0 < L / A 0 := div_pos hL hA₀
  have steps (n : ℕ) : ∃ s : ℝ, n * (L / A 0) ≤ s ∧ s ≤ t ∧ s * A s ≤ L := by
    induction n with
    | zero => exact ⟨0, by simp, ht.le, by simpa using hL.le⟩
    | succ n ih =>
      obtain ⟨s, hmin, hst, hinv⟩ := ih
      have hs : 0 ≤ s := le_trans (by positivity) hmin
      have hts := hA (mem_Ici.mpr hs) (mem_Ici.mpr ht.le) hst
      have hpos := hAt.trans_le hts
      have hsum : (s + L / A s) * A s ≤ 2 * L := by
        rw [add_mul, div_mul_cancel₀ _ hpos.ne']
        linarith only [hinv]
      refine ⟨s + L / A s, ?_, ?_, ?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add hmin (div_le_div_of_nonneg_left hL.le hpos
          (hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs))
      · exact le_of_mul_le_mul_right
          (hsum.trans (hgap.le.trans (mul_le_mul_of_nonneg_left hts ht.le))) hpos
      · have hh := half s hs (high.trans_le hts)
        linarith only [hsum, mul_le_mul_of_nonneg_left hh
          (show 0 ≤ s + L / A s by positivity)]
  obtain ⟨n, hn⟩ := exists_nat_gt (t / (L / A 0))
  obtain ⟨s, hs, hst, -⟩ := steps n
  exact ((div_lt_iff₀ hstep₀).mp hn).not_ge (hs.trans hst)

/-- Combined scalar rate from the unabsorbed contact inequality and
Proposition 5.3(ii). By monotonicity both smallness tests are at time zero. -/
theorem tail_decay {t : ℝ} (hC : 0 ≤ C) (h₂ : 0 < C₂) (hη₀ : 0 < η₀)
    (hInf : 0 ≤ Kinf) (hA : AntitoneOn A (Ici 0)) (hK : AntitoneOn K (Ici 0))
    (hk : ∀ s : ℝ, 0 ≤ s → 0 ≤ K s)
    (hsmallK : 4 * C * K 0 ≤ 1) (hsmallA : A 0 ≤ tailRadius C₂ (4 * C) η₀ κ₀)
    (contact : ∀ s : ℝ, 0 ≤ s → K s ≤ Kinf + C * (A s + K s)^2)
    (sound : TailSoundBound A K C₂ η₀ κ₀) (ht : 0 < t) :
    A t ≤ tailLambda C₂ (4 * C) η₀ * Kinf + 2 * tailL C₂ (4 * C) / t := by
  have h₃ : 0 ≤ 4 * C := by positivity
  refine tail_iteration (mul_nonneg (tailLambda_pos h₂ h₃ hη₀).le hInf)
    (tailL_pos h₂ h₃) hA ?_ ht
  intro s hs hhigh
  have hks := hK (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have has := hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hbound := tail_contact_le hC (hk s hs)
    ((mul_le_mul_of_nonneg_left hks h₃).trans hsmallK) (contact s hs)
  exact tail_halving h₂ h₃ hη₀ hInf hA sound hs hbound (has.trans hsmallA) hhigh

end PeriodicEuler
end
end
