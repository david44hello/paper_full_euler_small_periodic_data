-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis
public import PeriodicEuler.Budget

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace PeriodicEuler

/-! Shock production for Lemma 2.8. The jump convention is right minus left.
We first compute the isentropic trapezoid error, then restore the entropy
change in both energy and pressure. All intermediate derivatives are taken
inside a single neighbourhood of the reference state.

At coincident states the coefficient of the signed velocity drop cubed is
`p_vv / (12 * e_S * (-p_v))`. Its positivity persists for nearby states
even when the four mean value points vary independently. -/

namespace EntropyProduction

/-- The three Euler jump conditions in mass coordinates. -/
structure RankineHugoniot (G : Gas) (L R : State) (s : ℝ) : Prop where
  mass : s * (G.volumeAt R - G.volumeAt L) = velocity L - velocity R
  momentum : s * (velocity R - velocity L) = pressure R - pressure L
  energy : s * (G.energyAt R - G.energyAt L) =
    pressure R * velocity R - pressure L * velocity L

variable {G : Gas} {base L R : State} {s : ℝ}

/-- Eliminate kinetic energy. Stationary contacts need no energy division. -/
theorem RankineHugoniot.hugoniot (h : RankineHugoniot G L R s) (hs : s ≠ 0) :
    G.energy (G.volumeAt R, entropy R) - G.energy (G.volumeAt L, entropy L) +
      (pressure L + pressure R) * (G.volumeAt R - G.volumeAt L) / 2 = 0 := by
  apply mul_left_cancel₀ hs
  have he := h.energy
  unfold Gas.energyAt at he
  linear_combination he - (velocity R + velocity L) / 2 * h.momentum +
    (pressure L + pressure R) / 2 * h.mass

section Scalar

variable {e p : ℝ → ℝ} {a b : ℝ}

/-- The trapezoid remainder for the integral of pressure, with primitive
`-e`. Subtract the fitted cubic and apply Rolle twice. -/
private theorem trapezoid_lt (hab : a < b)
    (he : ∀ x ∈ Icc a b, HasDerivAt e (-p x) x)
    (hp : ∀ x ∈ Icc a b, DifferentiableAt ℝ p x)
    (hp' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv p) x) :
    ∃ x ∈ Icc a b, e b - e a + (p a + p b) * (b - a) / 2 =
      deriv (deriv p) x / 12 * (b - a) ^ 3 := by
  let k := (e b - e a + (p a + p b) * (b - a) / 2) / (b - a) ^ 3
  let f := fun x => e x - e a + (p a + p x) * (x - a) / 2 - k * (x - a) ^ 3
  let g := fun x => (p a - p x + (x - a) * deriv p x) / 2 - 3 * k * (x - a) ^ 2
  let j := fun x => (x - a) * (deriv (deriv p) x / 2 - 6 * k)
  have hf (x) (hx : x ∈ Icc a b) : HasDerivAt f (g x) x := by
    have hd := (hasDerivAt_id' x).sub_const a
    have hq := (hp x hx).hasDerivAt
    unfold f g
    convert (((he x hx).sub_const (e a)).add
      (((hq.const_add (p a)).mul hd).div_const 2)).sub ((hd.pow 3).const_mul k) using 1
    ring
  have hg (x) (hx : x ∈ Icc a b) : HasDerivAt g (j x) x := by
    have hd := (hasDerivAt_id' x).sub_const a
    have hq := (hp x hx).hasDerivAt
    unfold g j
    convert ((((hq.const_sub (p a)).add
      (hd.mul (hp' x hx).hasDerivAt)).div_const 2).sub
        ((hd.pow 2).const_mul (3 * k))) using 1
    ring
  have hk : k * (b - a) ^ 3 = e b - e a + (p a + p b) * (b - a) / 2 :=
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hab.ne'))
  have hfab : f a = f b := by simp [f, hk]
  obtain ⟨y, hy, hgy⟩ := exists_hasDerivAt_eq_zero (f' := g) hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hfab
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
  have hgy' : g a = g y := by rw [hgy]; simp [g]
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2.le
  obtain ⟨x, hx, hj⟩ := exists_hasDerivAt_eq_zero (f' := j) hy.1
    (fun x hx => (hg x (hsub hx)).continuousAt.continuousWithinAt) hgy'
    (fun x hx => hg x (hsub (Ioo_subset_Icc_self hx)))
  have hz := (mul_eq_zero.mp hj).resolve_left (sub_ne_zero.mpr hx.1.ne')
  have hval : deriv (deriv p) x / 12 = k := by linarith only [hz]
  exact ⟨x, hsub (Ioo_subset_Icc_self hx), by rw [hval, hk]⟩

/-- Signed version for either order of the specific volumes. -/
theorem trapezoid (he : ∀ x ∈ uIcc a b, HasDerivAt e (-p x) x)
    (hp : ∀ x ∈ uIcc a b, DifferentiableAt ℝ p x)
    (hp' : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (deriv p) x) :
    ∃ x ∈ uIcc a b, e b - e a + (p a + p b) * (b - a) / 2 =
      deriv (deriv p) x / 12 * (b - a) ^ 3 := by
  rcases lt_trichotomy a b with h | h | h
  · rw [uIcc_of_le h.le] at *
    exact trapezoid_lt h he hp hp'
  · subst b
    exact ⟨a, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge h.le] at *
    obtain ⟨x, hx, hval⟩ := trapezoid_lt h he hp hp'
    exact ⟨x, hx, by linear_combination -hval⟩

private theorem secant {f : ℝ → ℝ} (h : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x) :
    ∃ x ∈ uIcc a b, f b - f a = deriv f x * (b - a) := by
  have aux {u v : ℝ} (huv : u < v) (hf : ∀ x ∈ Icc u v, DifferentiableAt ℝ f x) :
      ∃ x ∈ Icc u v, f v - f u = deriv f x * (v - u) := by
    obtain ⟨x, hx, hd⟩ := exists_deriv_eq_slope f huv
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
    exact ⟨x, Ioo_subset_Icc_self hx, ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hd).symm⟩
  rcases lt_trichotomy a b with h' | h' | h'
  · rw [uIcc_of_le h'.le] at h ⊢
    exact aux h' h
  · subst b
    exact ⟨a, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge h'.le] at h ⊢
    obtain ⟨x, hx, hd⟩ := aux h' h
    exact ⟨x, hx, by linear_combination -hd⟩

end Scalar

private abbrev Point := ℝ × ℝ
private def dV (f : Point → ℝ) (z : Point) := deriv (fun v => f (v, z.2)) z.1
private def dS (f : Point → ℝ) (z : Point) := deriv (fun t => f (z.1, t)) z.2
private def P (G : Gas) (z : Point) := G.p z.1 z.2

private theorem smooth_dV {f : Point → ℝ} {z : Point} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dV f) z := by
  let F := fun (q : Point) (v : ℝ) => f (v, q.2)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z, z.1) :=
    h.comp (z, z.1) (f := fun w : Point × ℝ => (w.2, w.1.2)) (by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun q : Point => fderiv ℝ (F q) q.1) z :=
    ContDiffAt.fderiv (f := F) (g := Prod.fst) hF contDiffAt_fst (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem smooth_dS {f : Point → ℝ} {z : Point} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dS f) z := by
  let F := fun (q : Point) (t : ℝ) => f (q.1, t)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z, z.2) :=
    h.comp (z, z.2) (f := fun w : Point × ℝ => (w.1.1, w.2)) (by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun q : Point => fderiv ℝ (F q) q.2) z :=
    ContDiffAt.fderiv (f := F) (g := Prod.snd) hF contDiffAt_snd (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem smooth_P {z : Point} (h : ContDiffAt ℝ ∞ G.energy z) :
    ContDiffAt ℝ ∞ (P G) z := (smooth_dV h).neg

/-- The entropy coefficient in the energy jump includes the vertical
pressure increment times half the volume change. -/
private def heat (G : Gas) (d : ℝ) (z w : Point) :=
  dS G.energy z + dS (P G) w * d / 2

/-- The four mean value points sample p_vv, p_v, e_S and p_S, respectively.
The coefficients k and B satisfy [S] = -k [v]^3 and s² [v] = B [v]. -/
private def Coefficients (G : Gas) (c C : ℝ) (a x y z w : Point) : Prop :=
  let d := w.1 - a.1
  let q := heat G d z w
  let k := dV (dV (P G)) x / 12 / q
  let B := -dV (P G) y + dS (P G) w * k * d ^ 2
  0 < q ∧ 0 < B ∧ c ≤ k / B ∧ k / B ≤ C

private abbrev Samples := Point × Point × Point × Point × Point

/-- Continuity at coincident states gives bounds independent of the
particular intermediate points, including a positive heat coefficient. -/
private theorem coefficient_bounds {o : Point} (he : ContDiffAt ℝ ∞ G.energy o)
    (ht : 0 < dS G.energy o) (hp : dV (P G) o < 0) (hpp : 0 < dV (dV (P G)) o) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧
      ∀ a ∈ Metric.ball o r, ∀ x ∈ Metric.ball o r, ∀ y ∈ Metric.ball o r,
        ∀ z ∈ Metric.ball o r, ∀ w ∈ Metric.ball o r, Coefficients G c C a x y z w := by
  let b : Samples := (o, o, o, o, o)
  let d := fun t : Samples => t.2.2.2.2.1 - t.1.1
  let q := fun t : Samples => heat G (d t) t.2.2.2.1 t.2.2.2.2
  let k := fun t : Samples => dV (dV (P G)) t.2.1 / 12 / q t
  let B := fun t : Samples => -dV (P G) t.2.2.1 + dS (P G) t.2.2.2.2 * k t * d t ^ 2
  have hq : 0 < q b := by simpa [q, heat, d, b] using ht
  have hk : 0 < k b := div_pos (div_pos hpp (by norm_num)) hq
  have hB : 0 < B b := by simpa [B, d, b] using hp
  have hR : 0 < k b / B b := div_pos hk hB
  have hP := smooth_P he
  have cd : ContinuousAt d b := by unfold d; fun_prop
  have cp : ContinuousAt (fun t : Samples => dS (P G) t.2.2.2.2) b :=
    (smooth_dS hP).continuousAt.comp_of_eq (continuousAt_snd (p := b)).snd.snd.snd rfl
  have cq : ContinuousAt q b :=
    ((smooth_dS he).continuousAt.comp_of_eq (continuousAt_snd (p := b)).snd.snd.fst rfl).add
      ((cp.mul cd).div_const 2)
  have ck : ContinuousAt k b :=
    (((smooth_dV (smooth_dV hP)).continuousAt.comp_of_eq
      (continuousAt_snd (p := b)).fst rfl).div_const 12).div cq hq.ne'
  have cB : ContinuousAt B b :=
    ((smooth_dV hP).continuousAt.comp_of_eq (continuousAt_snd (p := b)).snd.fst rfl).neg.add
      ((cp.mul ck).mul (cd.pow 2))
  have cR : ContinuousAt (fun t => k t / B t) b := ck.div cB hB.ne'
  let c := (k b / B b) / 2
  let C := k b / B b + 1
  have hc : 0 < c := half_pos hR
  have hC : k b / B b < C := lt_add_one _
  have hnear : ∀ᶠ t in 𝓝 b, Coefficients G c C t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    filter_upwards [cq.eventually (lt_mem_nhds hq), cB.eventually (lt_mem_nhds hB),
      cR.eventually (lt_mem_nhds (show c < k b / B b from half_lt_self hR)),
      cR.eventually (gt_mem_nhds hC)] with t h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, le_of_lt h₃, le_of_lt h₄⟩
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, c, C, hr, hc, hR.trans hC, ?_⟩
  intro a ha x hx y hy z hz w hw
  apply hrb (show (a, x, y, z, w) ∈ Metric.ball b r from ?_)
  simp only [Metric.mem_ball, b, Prod.dist_eq, max_lt_iff] at ha hx hy hz hw ⊢
  exact ⟨ha, hx, hy, hz, hw⟩

/-- No cancellation by the size of the jump is needed. The same identity
therefore covers coincident volumes. -/
private theorem production_algebra {d T q K v p u : ℝ}
    (hq : 0 < q) (hB : 0 < -v + p * (K / q) * d ^ 2)
    (hm : s * d = u) (he : q * T + K * d ^ 3 = 0)
    (hp : s * (-u) = v * d + p * T) :
    -s * T = (K / q) / (-v + p * (K / q) * d ^ 2) * u ^ 3 := by
  let k := K / q
  let B := -v + p * k * d ^ 2
  have hT : T = -k * d ^ 3 := by
    apply mul_left_cancel₀ hq.ne'
    have hk : q * k = K := mul_div_cancel₀ _ hq.ne'
    linear_combination he + d ^ 3 * hk
  have hs : B * d = s ^ 2 * d := by
    unfold B
    rw [hT] at hp
    linear_combination hp - s * hm
  change -s * T = k / B * u ^ 3
  rw [hT, ← hm, div_mul_eq_mul_div, eq_div_iff hB.ne']
  linear_combination s * k * d ^ 2 * hs

private theorem diff_v {f : Point → ℝ} {v t : ℝ} (h : ContDiffAt ℝ ∞ f (v, t)) :
    DifferentiableAt ℝ (fun x => f (x, t)) v :=
  (h.differentiableAt (by simp)).comp v
    (f := fun x => (x, t)) (by fun_prop)

private theorem diff_s {f : Point → ℝ} {v t : ℝ} (h : ContDiffAt ℝ ∞ f (v, t)) :
    DifferentiableAt ℝ (fun x => f (v, x)) t :=
  (h.differentiableAt (by simp)).comp t
    (f := fun x => (v, x)) (by fun_prop)

/-- Restore the entropy jump by taking vertical secants at the right
volume. The pressure secant also occurs in the momentum equation. -/
private theorem production_of_box {a b A D u c C : ℝ} {W : Set Point}
    (he : ∀ z ∈ W, ContDiffAt ℝ ∞ G.energy z)
    (hc : ∀ l ∈ W, ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, ∀ w ∈ W,
      Coefficients G c C l x y z w)
    (hbox : ∀ v ∈ uIcc a b, ∀ t ∈ uIcc A D, (v, t) ∈ W)
    (hm : s * (b - a) = u)
    (hp : s * (-u) = G.p b D - G.p a A)
    (hH : G.energy (b, D) - G.energy (a, A) + (G.p a A + G.p b D) * (b - a) / 2 = 0) :
    ∃ R ∈ Icc c C, -s * (D - A) = R * u ^ 3 := by
  have hv (x) (hx : x ∈ uIcc a b) := he _ (hbox x hx A left_mem_uIcc)
  have ht (x) (hx : x ∈ uIcc A D) := he _ (hbox b right_mem_uIcc x hx)
  have hE (x) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun v => G.energy (v, A)) (-G.p x A) x := by
    rw [Gas.p, neg_neg]
    exact (diff_v (hv x hx)).hasDerivAt
  have hP (x) (hx : x ∈ uIcc a b) : DifferentiableAt ℝ (fun v => G.p v A) x :=
    diff_v (smooth_P (hv x hx))
  have hP' (x) (hx : x ∈ uIcc a b) :
      DifferentiableAt ℝ (deriv (fun v => G.p v A)) x :=
    diff_v (smooth_dV (smooth_P (hv x hx)))
  obtain ⟨x, hx, htrap⟩ := trapezoid hE hP hP'
  obtain ⟨y, hy, hpv⟩ := secant hP
  obtain ⟨z, hz, hes⟩ := secant (f := fun t => G.energy (b, t))
    (fun t h => diff_s (ht t h))
  obtain ⟨w, hw, hps⟩ := secant (f := fun t => G.p b t)
    (fun t h => diff_s (smooth_P (ht t h)))
  obtain ⟨hq, hB, hlow, hhigh⟩ := hc (a, A) (hbox a left_mem_uIcc A left_mem_uIcc)
    (x, A) (hbox x hx A left_mem_uIcc) (y, A) (hbox y hy A left_mem_uIcc)
    (b, z) (hbox b right_mem_uIcc z hz) (b, w) (hbox b right_mem_uIcc w hw)
  refine ⟨_, ⟨hlow, hhigh⟩, production_algebra hq hB hm ?_ ?_⟩
  · change (deriv (fun t => G.energy (b, t)) z + deriv (fun t => G.p b t) w * (b - a) / 2) *
      (D - A) + deriv (deriv (fun v => G.p v A)) x / 12 * (b - a) ^ 3 = 0
    linear_combination hH - htrap - hes - (b - a) / 2 * hps
  · change s * (-u) = deriv (fun v => G.p v A) y * (b - a) +
      deriv (fun t => G.p b t) w * (D - A)
    linear_combination hp + hpv + hps

private theorem box_mem {a b A D r : ℝ} {o : Point}
    (ha : (a, A) ∈ Metric.ball o r) (hb : (b, D) ∈ Metric.ball o r) :
    ∀ v ∈ uIcc a b, ∀ t ∈ uIcc A D, (v, t) ∈ Metric.ball o r := by
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at ha hb ⊢
  intro v hv t ht
  exact ⟨(convex_ball o.1 r).ordConnected.uIcc_subset ha.1 hb.1 hv,
    (convex_ball o.2 r).ordConnected.uIcc_subset ha.2 hb.2 ht⟩

/-- Uniform signed cubic identity. Neither the shock family nor bounds on
its speed are part of the input. -/
structure ProductionLaw (G : Gas) (V : Set State) (c C : ℝ) : Prop where
  positive : 0 < c
  upper_pos : 0 < C
  factor : ∀ {L R : State} {s : ℝ}, L ∈ V → R ∈ V → RankineHugoniot G L R s →
    ∃ k ∈ Icc c C, -s * (entropy R - entropy L) = k * (velocity L - velocity R) ^ 3

end EntropyProduction

open EntropyProduction

/-- Local Euler production law at a regular gas state, with the pressure
chart and all derivative bounds obtained from `Gas.Regular`. -/
theorem Gas.Regular.exists_shockProduction {G : Gas} {base : State} (h : G.Regular base) :
    ∃ V ∈ 𝓝 base, ∃ c C : ℝ, ProductionLaw G V c C := by
  obtain ⟨U, hU, ho, he, _, hsign, hinv⟩ := h.localLaw
  let lift : State → Point := fun z => (G.volumeAt z, entropy z)
  let o := lift base
  have hv : ContinuousAt G.vol base.2 := h.chart
  have hl : ContinuousAt lift base := (hv.comp continuousAt_snd).prodMk continuousAt_snd.snd
  obtain ⟨ht, hp, hpp⟩ := hsign o ho
  obtain ⟨r, c, C, hr, hc, hC, hcoef⟩ := coefficient_bounds (G := G) (o := o)
    (he.contDiffAt (hU.mem_nhds ho)) ht hp hpp
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds (show o ∈ U from ho)) (Metric.ball_mem_nhds o hr))
  let W := Metric.ball o δ
  let V := {z : State | lift z ∈ W ∧ G.p (G.volumeAt z) (entropy z) = pressure z}
  have hV : V ∈ 𝓝 base := by
    filter_upwards [hl.preimage_mem_nhds (Metric.ball_mem_nhds o hδ),
      (continuousAt_snd (p := base)).tendsto.eventually hinv] with z hz hz'
    exact ⟨hz, hz'.2.2⟩
  have hsmall : W ⊆ Metric.ball o r := fun _ hz => (hsub hz).2
  have hsmooth (z) (hz : z ∈ W) := he.contDiffAt (hU.mem_nhds (hsub hz).1)
  refine ⟨V, hV, c, C, hc, hC, ?_⟩
  intro L R s hL hR hj
  by_cases hs : s = 0
  · have hu := hj.mass
    rw [hs, zero_mul] at hu
    have ho' : o ∈ Metric.ball o r := Metric.mem_ball_self hr
    have hle := hcoef o ho' o ho' o ho' o ho' o ho'
    exact ⟨_, ⟨hle.2.2.1, hle.2.2.2⟩, by rw [hs, ← hu]; simp⟩
  · apply production_of_box hsmooth
      (fun l hl x hx y hy z hz w hw => hcoef l (hsmall hl) x (hsmall hx) y (hsmall hy)
        z (hsmall hz) w (hsmall hw))
      (box_mem hL.1 hR.1) hj.mass
    · rw [neg_sub, hR.2, hL.2]
      exact hj.momentum
    · rw [hL.2, hR.2]
      exact hj.hugoniot hs

/-- A closed neighbourhood also contains the left traces of BV profiles
taking values in it. -/
theorem Gas.Regular.exists_shockProduction_ball {G : Gas} {base : State} (h : G.Regular base) :
    ∃ δ > 0, ∃ c C : ℝ, ProductionLaw G (Metric.closedBall base δ) c C := by
  obtain ⟨V, hV, c, C, law⟩ := h.exists_shockProduction
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  exact ⟨δ, hδ, c, C, law.positive, law.upper_pos,
    fun hL hR => law.factor (hsub hL) (hsub hR)⟩

namespace EntropyProduction

variable {G : Gas} {V : Set State} {L R : State} {s c C : ℝ}

/-- Near the constant state, entropy admissibility of an Euler jump
is equivalent to nonincrease of the velocity. -/
theorem ProductionLaw.admissible_iff (law : ProductionLaw G V c C)
    (hL : L ∈ V) (hR : R ∈ V) (h : RankineHugoniot G L R s) :
    0 ≤ -s * (entropy R - entropy L) ↔ velocity R ≤ velocity L := by
  obtain ⟨k, hk, he⟩ := law.factor hL hR h
  have hk' := law.positive.trans_le hk.1
  rw [he, mul_nonneg_iff_of_pos_left hk', (show Odd 3 by decide).pow_nonneg_iff, sub_nonneg]

/-- Two-sided estimate for a compressive shock of either family.
A stationary contact has zero on all three sides. -/
theorem ProductionLaw.shock (law : ProductionLaw G V c C)
    (hL : L ∈ V) (hR : R ∈ V) (h : RankineHugoniot G L R s)
    (hu : velocity R ≤ velocity L) :
    c * |velocity R - velocity L| ^ 3 ≤ -s * (entropy R - entropy L) ∧
    -s * (entropy R - entropy L) ≤ C * |velocity R - velocity L| ^ 3 := by
  obtain ⟨k, hk, he⟩ := law.factor hL hR h
  rw [he, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
  have hpos := pow_nonneg (sub_nonneg.mpr hu) 3
  exact ⟨mul_le_mul_of_nonneg_right hk.1 hpos, mul_le_mul_of_nonneg_right hk.2 hpos⟩

/-- Extend over two periods before clipping so the point at zero has
its physical left trace. Summability follows from the variation measure
of the state-valued profile. -/
private theorem bv_traces {u : Profile} (hu : PeriodBV u) :
    (∀ x ∈ Ico (0 : ℝ) 1, Tendsto u (𝓝[<] x) (𝓝 (Function.leftLim u x))) ∧
    Summable (fun x : Ico (0 : ℝ) 1 => dist (u x) (Function.leftLim u x)) := by
  have hminus : BoundedVariationOn u (Icc (-1) 0) := by
    have hshift : u ∘ (fun x => x + 1) = u := funext hu.1
    have hmono : Monotone (fun x : ℝ => x + 1) := fun _ _ h => add_le_add_left h _
    have hmaps : MapsTo (fun x => x + 1) (Icc (-1 : ℝ) 0) (Icc 0 1) := by
      rintro x ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    have hle := eVariationOn.comp_le_of_monotoneOn u _ (hmono.monotoneOn _) hmaps
    rw [hshift] at hle
    exact ne_top_of_le_ne_top hu.2.2 hle
  have hb : BoundedVariationOn u (Icc (-1) 1) := by
    have h := eVariationOn.Icc_add_Icc u (show (-1 : ℝ) ≤ 0 by norm_num)
      zero_le_one (mem_univ _)
    simp only [univ_inter] at h
    unfold BoundedVariationOn
    rw [← h]
    exact ENNReal.add_ne_top.mpr ⟨hminus, hu.2.2⟩
  let clip := fun x : ℝ => min (max x (-1)) 1
  have hm : Monotone clip := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
  have hi : MapsTo clip univ (Icc (-1) 1) :=
    fun _ _ => ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hf : BoundedVariationOn (u ∘ clip) univ :=
    ne_top_of_le_ne_top hb (eVariationOn.comp_le_of_monotoneOn u clip (hm.monotoneOn _) hi)
  have he (x) (hx : x ∈ Ico (0 : ℝ) 1) : u ∘ clip =ᶠ[𝓝 x] u := by
    filter_upwards [Ioo_mem_nhds (show -1 < x by linarith [hx.1]) hx.2] with y hy
    simp only [Function.comp_apply, clip, max_eq_left hy.1.le, min_eq_left hy.2.le]
  have hleft (x) (hx : x ∈ Ico (0 : ℝ) 1) :
      Tendsto u (𝓝[<] x) (𝓝 (Function.leftLim (u ∘ clip) x)) :=
    (hf.tendsto_leftLim x).congr' ((he x hx).filter_mono nhdsWithin_le_nhds)
  constructor
  · intro x hx
    rw [leftLim_eq_of_tendsto (hleft x hx)]
    exact hleft x hx
  · let μ := hf.vectorMeasure.variation
    have hmass (x : Ico (0 : ℝ) 1) :
        dist (u x) (Function.leftLim u x) = μ.real {(x : ℝ)} := by
      have hr : Function.rightLim (u ∘ clip) x = u x := by
        apply rightLim_eq_of_tendsto
        exact ((hu.2.1 x).tendsto.mono_left
          (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr'
            ((he x x.property).symm.filter_mono nhdsWithin_le_nhds)
      rw [measureReal_def, BoundedVariationOn.variation_vectorMeasure_singleton,
        hr, leftLim_eq_of_tendsto (hleft x x.property), toReal_eNorm, dist_eq_norm]
    simp_rw [hmass]
    apply summable_of_sum_le (c := μ.real univ) (fun _ => measureReal_nonneg)
    intro F
    exact sum_measureReal_le_measureReal_univ (fun x _ => measurableSet_singleton (x : ℝ))
      (by intro i _ j _ hij; exact disjoint_singleton.mpr (mt Subtype.ext hij))

open Budget

/-- Data on an ordinary time slice. At a contact the speed is zero.
The admissibility condition can equivalently be supplied via
`ProductionLaw.admissible_iff`. -/
structure PhysicalSlice (G : Gas) (V : Set State) (U : Flow) (speed : ScalarField) (t : ℝ) :
    Prop where
  bv : PeriodBV (U t)
  inside : ∀ x, U t x ∈ V
  jump : ∀ x ∈ Ico (0 : ℝ) 1,
    RankineHugoniot G (Function.leftLim (U t) x) (U t x) (speed t x) ∧
      velocity (U t x) ≤ velocity (Function.leftLim (U t) x)

variable {U : Flow} {speed : ScalarField} {t : ℝ}

/-- Both parts of the pointwise production hypothesis in the budget.
The upper cubic bound and spatial BV give summability of the density. -/
theorem ProductionLaw.pointwise (law : ProductionLaw G V c C) (hV : IsClosed V)
    (h : PhysicalSlice G V U speed t) :
    Summable ((Shocks.ofFlow U speed).density t) ∧
      ∀ x, c * |(Shocks.ofFlow U speed).strength t x| ^ 3 ≤
        (Shocks.ofFlow U speed).density t x := by
  let F := Shocks.ofFlow U speed
  let d := fun x : Ico (0 : ℝ) 1 => dist (U t x) (Function.leftLim (U t) x)
  obtain ⟨hlim, hsum⟩ := bv_traces h.bv
  have hb (x : Ico (0 : ℝ) 1) :
      c * |F.strength t x| ^ 3 ≤ F.density t x ∧ F.density t x ≤ C * d x ^ 3 := by
    have hx := hlim x x.property
    have hL := hV.mem_of_tendsto hx (Eventually.of_forall h.inside)
    obtain ⟨hj, hu⟩ := h.jump x x.property
    obtain ⟨hlo, hhi⟩ := law.shock hL (h.inside x) hj hu
    have component (g : State → ℝ) (hg : Continuous g) :
        Function.leftLim (field U g t) x = g (Function.leftLim (U t) x) :=
      leftLim_eq_of_tendsto ((hg.tendsto _).comp hx)
    have he : F.density t x = -speed t x * (entropy (U t x) -
        entropy (Function.leftLim (U t) x)) := by
      change -speed t x * (field U entropy t x - Function.leftLim (field U entropy t) x) = _
      rw [component entropy continuous_snd.snd]
      rfl
    have hs : F.strength t x = |velocity (U t x) - velocity (Function.leftLim (U t) x)| := by
      change max (Function.leftLim (field U velocity t) x - velocity (U t x)) 0 = _
      rw [component velocity continuous_fst, max_eq_left (sub_nonneg.mpr hu),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
    have hd : |velocity (U t x) - velocity (Function.leftLim (U t) x)| ≤ d x := by
      rw [← Real.dist_eq]
      exact le_max_left _ _
    rw [he, hs, abs_abs]
    exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hd 3) law.upper_pos.le)⟩
  refine ⟨?_, fun x => (hb x).1⟩
  let M := ∑' x, d x
  have hd (x) : d x ≤ M := hsum.le_tsum x (fun _ _ => dist_nonneg)
  have hnonneg (x) : 0 ≤ F.density t x :=
    (mul_nonneg law.positive.le (pow_nonneg (abs_nonneg _) _)).trans (hb x).1
  refine Summable.of_nonneg_of_le hnonneg (fun x => (hb x).2.trans ?_)
    (hsum.mul_left (C * M ^ 2))
  change C * d x ^ 3 ≤ C * M ^ 2 * d x
  rw [show d x ^ 3 = d x ^ 2 * d x by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (hd x) 2) law.upper_pos.le) dist_nonneg

/-- The remaining inputs to `OnInterval` are the time regularity of the
two sums and the identification of ordinary slices almost everywhere. -/
theorem ProductionLaw.onInterval (law : ProductionLaw G V c C) (hV : IsClosed V)
    (hslice : ∀ᵐ r ∂volume.restrict (Icc s t), PhysicalSlice G V U speed r)
    (hm : AEStronglyMeasurable (Shocks.ofFlow U speed).cubes (volume.restrict (Icc s t)))
    (hi : IntegrableOn (Shocks.ofFlow U speed).rate (Icc s t)) :
    (Shocks.ofFlow U speed).OnInterval c s t :=
  ⟨law.positive, hm, hi, hslice.mono fun _ hr => law.pointwise hV hr⟩

end EntropyProduction
end PeriodicEuler
end
end
