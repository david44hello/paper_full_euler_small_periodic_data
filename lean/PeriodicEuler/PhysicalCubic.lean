-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ActualPhi
public import PeriodicEuler.Reanchor
public import PeriodicEuler.GasSolver

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
namespace PhysicalCubic
open PhysicalTimes Interaction ActualPhi

set_option autoImplicit false

/-! # The two sound laws in left-state coordinates

The w curve is prescribed at its right end. We change coordinates only
in its shock terms. The identities use the actual entropy at each end
and one freely chosen reference pressure for the whole state box. -/

variable {G : Gas} {base l r : State} {Ω : Set State} {p₀ δ L σ : ℝ}

/-- Left-to-right increments across one sound wave. -/
structure Change (G : Gas) (p₀ L σ Δφ ΔS : ℝ) (l r : State) : Prop where
  velocity : PeriodicEuler.velocity r - PeriodicEuler.velocity l = σ
  phi : ActualPhi.phi G p₀ r - ActualPhi.phi G p₀ l = Δφ
  entropy : PeriodicEuler.entropy r - PeriodicEuler.entropy l = ΔS
  dist : dist r l ≤ L * |σ|

/-- The same four functions apply to all waves in the box. Their state
argument is always the left endpoint, also for the backward w curve. -/
structure Laws (m : GasSolver G base) (Ω : Set State) (δ L p₀ : ℝ) where
  rz : Cubic Ω δ L
  sz : Cubic Ω δ L
  rw : Cubic Ω δ L
  sw : Cubic Ω δ L
  z : ∀ {σ : ℝ} {l r : State}, |σ| ≤ δ → l ∈ Ω → r ∈ Ω → r = zEnd m.curves (σ,l) →
    Change G p₀ L σ (-σ + rz.jump σ l) (sz.jump σ l) l r
  w : ∀ {σ : ℝ} {l r : State}, |σ| ≤ δ → l ∈ Ω → r ∈ Ω → l = wStart m.curves (σ,r) →
    Change G p₀ L σ (σ + rw.jump σ l) (sw.jump σ l) l r

private theorem displacement (s : Cubic Ω δ L) (hL : 1 ≤ L) (hδ : δ ≤ 1)
    (hσ : |σ| ≤ δ) (hl : l ∈ Ω) (hv : velocity r - velocity l = σ)
    (hp : |pressure r - pressure l| ≤ L * |σ|)
    (hs : entropy r - entropy l = s.jump σ l) : dist r l ≤ L * |σ| := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |velocity r - velocity l| (max |pressure r - pressure l|
    |entropy r - entropy l|) ≤ _
  rw [hv, hs]
  refine max_le (le_mul_of_one_le_left (abs_nonneg _) hL) (max_le hp ((s.size hσ hl).trans ?_))
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hL)
  rw [pow_succ]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hσ.trans hδ))

/-- In this intermediate formula x is the prescribed endpoint. The z
terms are already jumps. The two w factors take the shock magnitude. -/
private def Branches (m : GasSolver G base) (K : ℝ) (f : Param → ℝ) (s : ℝ × State → ℝ)
    (q : Param) (rz sz : ℝ) : Prop :=
  let σ := q.1
  let p := q.2.1
  let x := q.2.2
  let z := zEnd m.curves (σ,x)
  let w := wStart m.curves (σ,x)
  phi G p z - phi G p x = -σ + rz ∧
  entropy z - entropy x = sz ∧
  phi G p x - phi G p w = σ + shock σ ^ 3 * f (shock σ,p,w) ∧
  entropy x - entropy w = shock σ ^ 3 * s (shock σ,w) ∧
  |pressure z - pressure x| ≤ K * |σ| ∧
  |pressure x - pressure w| ≤ K * |σ|

private theorem expansions (m : GasSolver G base) :
    ∃ (K : ℝ) (fz sz fw : Param → ℝ) (sw : ℝ × State → ℝ),
      ContDiffAt ℝ ∞ fz (0,pressure base,base) ∧
      ContDiffAt ℝ ∞ sz (0,pressure base,base) ∧
      ContDiffAt ℝ ∞ fw (0,pressure base,base) ∧ ContDiffAt ℝ ∞ sw (0,base) ∧
      ∀ᶠ q : Param in 𝓝 (0,pressure base,base),
        Branches m K fw sw q (shock q.1 ^ 3 * fz q) (shock q.1 ^ 3 * sz q) := by
  have gas := m.estimates.regular base (mem_closedBall_self m.positive.le)
  obtain ⟨fz,b,hz,hb,hφ⟩ := jump_expansions gas m.smooth m.factorZ
  obtain ⟨e⟩ := Reanchor.exists_chart m.smooth m.factorZ
  obtain ⟨fw,hw,href⟩ := e.cubic_ref hb
  obtain ⟨sw,hs,hS⟩ := Reanchor.entropy_jump m.smooth m.factorZ
  obtain ⟨Kz,_,_,_,hpz⟩ := m.curves.z.bounds
  obtain ⟨Kw,_,_,_,hpw⟩ := m.curves.w.bounds
  let wave := fun q : Param => (q.1,q.2.2)
  have ht : ContDiffAt ℝ ∞ wave (0,pressure base,base) :=
    contDiffAt_fst.prodMk contDiffAt_snd.snd
  refine ⟨max Kz Kw, fz, m.curves.z.factor ∘ wave, fw, sw, hz,
    m.factorZ.comp (0,pressure base,base) (f := wave) ht, hw, hs, ?_⟩
  have h := ht.continuousAt.tendsto
  filter_upwards [hφ, href, h.eventually hS, h.eventually hpz, h.eventually hpw]
    with q hj he hs' hzp hwp
  refine ⟨hj.1, add_sub_cancel_left _ _, hj.2.trans (congrArg (q.1 + ·) he), hs', ?_, ?_⟩
  · change |pressure q.2.2 + m.curves.z.dp (wave q) - pressure q.2.2| ≤ _
    rw [add_sub_cancel_left]
    exact hzp.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · change |pressure q.2.2 - (pressure q.2.2 - m.curves.w.dp (wave q))| ≤ _
    rw [sub_sub_cancel]
    exact hwp.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Choose the neighborhood and the lower bound on L before fixing
the strength cutoff, reference pressure or convex state domain. -/
theorem uniform (m : GasSolver G base) :
    ∃ d > 0, d ≤ m.radius ∧ ∃ B : ℝ, 1 ≤ B ∧
      ∀ (δ L : ℝ), δ ≤ d → B ≤ L → ∀ p₀ ∈ closedBall (pressure base) d,
        ∀ Ω ⊆ closedBall base d, Convex ℝ Ω → Nonempty (Laws m Ω δ L p₀) := by
  obtain ⟨K,fz,sz,fw,sw,hfz,hsz,hfw,hsw,he⟩ := expansions m
  obtain ⟨a,ha,A,hA,hz⟩ := signed_cubic_pair (x := (pressure base,base))
    (P := Branches m K fw sw) hfz hsz he
  obtain ⟨b,hb,B,_,hw⟩ := cubic_box (x := (pressure base,base)) (hfw.of_le (by simp))
  obtain ⟨c,hc,C,_,hs⟩ := cubic_box (x := base) (hsw.of_le (by simp))
  let d := min m.radius (min 1 (min a (min b c)))
  have hd : 0 < d := lt_min m.positive (lt_min zero_lt_one (lt_min ha (lt_min hb hc)))
  have ⟨hm,h1,da,db,dc⟩ : d ≤ m.radius ∧ d ≤ 1 ∧ d ≤ a ∧ d ≤ b ∧ d ≤ c := by
    simp only [← le_min_iff]
    exact le_rfl
  refine ⟨d,hd,hm,max A (max K (max B C)),hA.trans (le_max_left _ _),?_⟩
  intro δ L hδ hL p₀ hp Ω hΩ hconv
  simp only [max_le_iff] at hL
  obtain ⟨la,lk,lb,lc⟩ := hL
  have hL := hA.trans la
  obtain ⟨gz,tz,h⟩ := hz δ L (hδ.trans da) la
  have hp' := closedBall_subset_closedBall da hp
  have sub := hΩ.trans (closedBall_subset_closedBall da)
  obtain ⟨rz,hrz⟩ := cubic_slice gz hp' sub hconv
  obtain ⟨sz',hsz'⟩ := cubic_slice tz hp' sub hconv
  obtain ⟨gw,hgw⟩ := hw δ L (hδ.trans db) lb _ (closedBall_subset_closedBall db)
    (convex_closedBall _ d)
  obtain ⟨rw,hrw⟩ := cubic_slice gw hp hΩ hconv
  obtain ⟨sw',hsw'⟩ := hs δ L (hδ.trans dc) lc Ω (hΩ.trans (closedBall_subset_closedBall dc)) hconv
  have laws (σ : ℝ) (hσ : |σ| ≤ δ) (x : State) (hx : x ∈ Ω) :=
    h σ hσ (p₀,x) (by rw [mem_closedBall, Prod.dist_eq]; exact max_le hp' (sub hx))
  refine ⟨⟨rz,sz',rw,sw',?_,?_⟩⟩
  · rintro σ l r hσ hl _ rfl
    obtain ⟨hφ,hS,_,_,hzp,_⟩ := laws σ hσ l hl
    have hv : velocity (zEnd m.curves (σ,l)) - velocity l = σ := add_sub_cancel_left _ _
    have hS' : entropy (zEnd m.curves (σ,l)) - entropy l = sz'.jump σ l :=
      hS.trans (hsz' σ l).symm
    refine ⟨hv, hφ.trans (congrArg (-σ + ·) (hrz σ l).symm), hS', ?_⟩
    exact displacement sz' hL (hδ.trans h1) hσ hl hv
      (hzp.trans (mul_le_mul_of_nonneg_right lk (abs_nonneg _))) hS'
  · rintro σ l r hσ hl hr rfl
    obtain ⟨_,_,hφ,hS,_,hwp⟩ := laws σ hσ r hr
    have hv : velocity r - velocity (wStart m.curves (σ,r)) = σ := sub_sub_cancel _ _
    have hS' : entropy r - entropy (wStart m.curves (σ,r)) =
        sw'.jump σ (wStart m.curves (σ,r)) := by
      rw [Cubic.jump, hsw']
      exact hS
    refine ⟨hv, ?_, hS', displacement sw' hL (hδ.trans h1) hσ hl hv
      (hwp.trans (mul_le_mul_of_nonneg_right lk (abs_nonneg _))) hS'⟩
    rw [hrw, Cubic.jump, hgw]
    exact hφ

variable {m : GasSolver G base} {d : ℝ}

private theorem strength (hl : l ∈ closedBall base d) (hr : r ∈ closedBall base d)
    (hv : velocity r - velocity l = σ) : |σ| ≤ 2 * d := by
  rw [← hv, ← Real.dist_eq, two_mul]
  exact ((le_max_left _ _ : dist (velocity r) (velocity l) ≤ dist r l).trans
    (dist_triangle_right r l base)).trans (add_le_add hr hl)

/-- Endpoint smallness alone suffices for a z wave in the ball. -/
theorem Laws.z_pair (h : Laws m (closedBall base d) (2 * d) L p₀)
    (hl : l ∈ closedBall base d) (hr : r ∈ closedBall base d) (hz : r = zEnd m.curves (σ,l)) :
    |σ| ≤ 2 * d ∧ Change G p₀ L σ (-σ + h.rz.jump σ l) (h.sz.jump σ l) l r := by
  have hσ := strength (σ := σ) hl hr (by rw [hz]; exact add_sub_cancel_left _ _)
  exact ⟨hσ,h.z hσ hl hr hz⟩

/-- Endpoint smallness alone suffices for a w wave in the ball. -/
theorem Laws.w_pair (h : Laws m (closedBall base d) (2 * d) L p₀)
    (hl : l ∈ closedBall base d) (hr : r ∈ closedBall base d) (hw : l = wStart m.curves (σ,r)) :
    |σ| ≤ 2 * d ∧ Change G p₀ L σ (σ + h.rw.jump σ l) (h.sw.jump σ l) l r := by
  have hσ := strength (σ := σ) hl hr (by rw [hw]; exact sub_sub_cancel _ _)
  exact ⟨hσ,h.w hσ hl hr hw⟩

/-- A single interaction scale covering every sound wave with both
endpoints in the ball. The choice of reference pressure comes last. -/
theorem exists_box (m : GasSolver G base) :
    ∃ d > 0, d ≤ m.radius ∧ ∃ L : ℝ, Scale L (2 * d) ∧
      ∀ p₀ ∈ closedBall (pressure base) d, Nonempty (Laws m (closedBall base d) (2 * d) L p₀) := by
  obtain ⟨a,ha,hm,L,hL,h⟩ := uniform m
  have hp := zero_lt_one.trans_le hL
  let d := min (a / 2) (1 / (84 * L^2))
  have hd : 0 < d := lt_min (half_pos ha) (by positivity)
  have hδ : 2 * d ≤ a := by linarith only [show d ≤ a / 2 from min_le_left _ _]
  have da : d ≤ a := by linarith only [hd,hδ]
  refine ⟨d,hd,da.trans hm,L,⟨hL,by positivity,?_⟩,?_⟩
  · have hsmall := (le_div_iff₀ (by positivity : 0 < 84 * L^2)).mp
      (show d ≤ 1 / (84 * L^2) from min_le_right _ _)
    linarith only [hsmall]
  · intro p₀ h₀
    exact h _ _ hδ le_rfl p₀ (closedBall_subset_closedBall da h₀) _
      (closedBall_subset_closedBall da) (convex_closedBall _ _)

end PhysicalCubic
end PeriodicEuler
end
end
