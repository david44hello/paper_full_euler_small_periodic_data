-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ActualPhi

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler

set_option autoImplicit false

/-! # The contact term in the comparison of two sounds

Use the pressure of the outer left state as the lower limit throughout
the interaction. The pressure offset and the signed contact strength
vary independently in the rectangle of the mean value estimate. -/

/-- Reversing the orientation of φ preserves the rectangle and its bound. -/
theorem Interaction.ContactPhi.neg {L δ l c : ℝ} (h : ContactPhi L δ l c) :
    ContactPhi L δ l (-c) := by
  obtain ⟨F,p,hF,hp,hz,rfl⟩ := h
  refine ⟨-F,p,⟨fun q hq => (hF.diff q hq).neg, ?_⟩,hp,?_,?_⟩
  · intro q hq r hr
    rw [fderiv_neg, fderiv_neg, neg_sub_neg, norm_sub_rev]
    exact hF.lip q hq r hr
  · intro t ht
    simp only [Pi.neg_apply, hz t ht, neg_zero]
  · simp only [Pi.neg_apply, neg_sub, neg_sub_neg]

namespace ContactPotential
open ActualPhi Interaction

variable {G : Gas} {base : State}

/-- The parameters are the lower pressure and the left entropy.
The two arguments of the resulting function are offsets. -/
def potential (G : Gas) (a q : ℝ × ℝ) : ℝ :=
  primitive G a.1 (a.1 + q.1) (a.2 + q.2)

@[simp] theorem axis (G : Gas) (a : ℝ × ℝ) (t : ℝ) :
    potential G a (0,t) = 0 := by
  simp [potential]

private theorem offset_le {a b x t d : ℝ} (ha : dist a x ≤ d / 2) (hb : dist b x ≤ d / 2)
    (ht : t ∈ uIcc 0 (b - a)) : dist t 0 ≤ d := by
  have h : dist b a ≤ d := (dist_triangle_right b a x).trans
    ((add_le_add hb ha).trans (by linarith))
  rw [Real.dist_eq] at h ⊢
  exact (abs_sub_left_of_mem_uIcc ht).trans (by rwa [sub_zero])

/-- The derivative with respect to both offsets is locally Lipschitz
jointly with the parameters. One constant works for every rectangle
whose two opposite corners lie in the indicated pressure-entropy box. -/
theorem regular (gas : G.Regular base) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ L ≥ B, ∀ a ∈ closedBall base.2 d,
      ∀ b ∈ closedBall base.2 d,
        Interaction.Regular (potential G a) L (b.1 - a.1) (b.2 - a.2) := by
  let o := (base.2, (0 : ℝ × ℝ))
  let i := fun w : (ℝ × ℝ) × ℝ × ℝ => (w.1.1, w.1 + w.2)
  have hi : i o = (pressure base,base.2) := by simp [i, o, pressure]
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (potential G)) o := by
    have h : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => primitive G z.1 z.2.1 z.2.2) (i o) :=
      hi.symm ▸ smooth_primitive gas
    exact h.comp o (f := i) (by unfold i; fun_prop)
  have hD : ContDiffAt ℝ 1 (fun w : (ℝ × ℝ) × ℝ × ℝ =>
      fderiv ℝ (potential G w.1) w.2) o :=
    ContDiffAt.fderiv (f := fun w => potential G w.1) (g := Prod.snd)
      (hs.comp (o,o.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  obtain ⟨K,V,hV,hK⟩ := hD.exists_lipschitzOnWith
  have hs₁ : ContDiffAt ℝ 1 (Function.uncurry (potential G)) o := hs.of_le (by simp)
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV (hs₁.eventually (by simp)))
  refine ⟨r / 2, half_pos hr, max 1 K, le_max_left _ _, ?_⟩
  intro L hL a ha b hb
  simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at ha hb
  have hm (q : ℝ × ℝ) (hq : q ∈ uIcc 0 (b.1 - a.1) ×ˢ uIcc 0 (b.2 - a.2)) :
      (a,q) ∈ closedBall o r := by
    simp only [o, mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨⟨ha.1.trans (half_le_self hr.le), ha.2.trans (half_le_self hr.le)⟩,
      offset_le ha.1 hb.1 hq.1, offset_le ha.2 hb.2 hq.2⟩
  constructor
  · intro q hq
    exact (h (hm q hq)).2.differentiableAt_one.comp q
      (differentiableAt_const a |>.prodMk differentiableAt_id)
  · intro q hq z hz
    have hl := hK.dist_le_mul _ (h (hm q hq)).1 _ (h (hm z hz)).1
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, dist_eq_norm] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) (norm_nonneg _))

/-- Both orientations of the actual jump at a contact. Take p₀ to be
the pressure of the outer left state. Velocity does not enter φ, so
only the pressure and entropy equations of the contact are needed.
The geometric pressure bound is the only condition on δ. -/
theorem uniform (gas : G.Regular base) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ (δ L : ℝ), B ≤ L →
      ∀ p₀ ∈ closedBall (pressure base) d, ∀ x ∈ closedBall base d,
        ∀ y ∈ closedBall base d, ∀ l : ℝ, pressure x = pressure y →
          entropy y - entropy x = l → |pressure x - p₀| ≤ L * δ →
          ContactPhi L δ l (phi G p₀ y - phi G p₀ x) ∧
          ContactPhi L δ l (phi G p₀ x - phi G p₀ y) := by
  obtain ⟨d,hd,B,hB,h⟩ := regular gas
  refine ⟨d,hd,B,hB,?_⟩
  intro δ L hL p₀ hp x hx y hy l hxy hl hoff
  subst l
  simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at hx hy
  have ha : (p₀,entropy x) ∈ closedBall base.2 d := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le hp hx.2.2
  have hb : (pressure x,entropy y) ∈ closedBall base.2 d := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le hx.2.1 hy.2.2
  have hj : ContactPhi L δ (entropy y - entropy x) (phi G p₀ y - phi G p₀ x) := by
    refine ⟨potential G (p₀,entropy x), pressure x - p₀, h L hL _ ha _ hb, hoff,
      fun t _ => axis G _ t, ?_⟩
    simp only [potential, phi, add_sub_cancel, add_zero, hxy]
  exact ⟨hj, by simpa only [neg_sub] using hj.neg⟩

/-- The outer left state fixes the reference pressure. The Boolean
selects w as primary when true and z when false, as in TwoSounds. -/
theorem oriented (gas : G.Regular base) :
    ∃ d > 0, ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ L : ℝ), K ≤ L →
      ∀ U ∈ closedBall base d, ∀ A ∈ closedBall base d, ∀ B ∈ closedBall base d,
        ∀ l : ℝ, pressure A = pressure B → entropy B - entropy A = l →
          |pressure A - pressure U| ≤ L * δ → ∀ fast : Bool,
          ContactPhi L δ l (if fast then phi G (pressure U) B - phi G (pressure U) A
            else phi G (pressure U) A - phi G (pressure U) B) := by
  obtain ⟨d,hd,K,hK,h⟩ := uniform gas
  refine ⟨d,hd,K,hK,?_⟩
  intro δ L hL U hU A hA B hB l hp hl hoff fast
  have h₀ : pressure U ∈ closedBall (pressure base) d := by
    simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at hU
    exact hU.2.1
  obtain ⟨hw,hz⟩ := h δ L hL _ h₀ A hA B hB l hp hl hoff
  cases fast
  · exact hz
  · exact hw

end ContactPotential
end PeriodicEuler
end
end
