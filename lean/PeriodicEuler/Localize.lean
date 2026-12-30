-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace PeriodicEuler
namespace Localize

/-! Localization in §2.3. All variations of line data are taken over the whole
line. The two changes back to the prescribed state are counted separately. -/

variable {u v : Profile} {base : State} {δ a b : ℝ}

/-- Moving the seam anywhere on the covering line preserves the variation.
Split at the next integer and move the final partial interval back one period. -/
theorem variation_one (hp : Function.Periodic u 1) (a : ℝ) :
    eVariationOn u (Icc a (a + 1)) = eVariationOn u (Icc 0 1) := by
  have shift (l r : ℝ) (j : ℤ) :
      eVariationOn u (Icc (l + j) (r + j)) = eVariationOn u (Icc l r) := by
    have hj : Function.Periodic u (j : ℝ) := by simpa using hp.int_mul j
    have he := eVariationOn.comp_eq_of_monotoneOn u (OrderIso.addRight (j : ℝ))
      ((OrderIso.addRight (j : ℝ)).monotone.monotoneOn (Icc l r))
    rw [OrderIso.image_Icc, show u ∘ OrderIso.addRight (j : ℝ) = u from funext hj] at he
    exact he.symm
  have split {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r) :
      eVariationOn u (Icc l m) + eVariationOn u (Icc m r) = eVariationOn u (Icc l r) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc u hl hr (mem_univ m)
  have hl := Int.floor_le a
  have hr := (Int.lt_floor_add_one a).le
  have wrap := shift ⌊a⌋ a 1
  rw [Int.cast_one] at wrap
  rw [← split hr (add_le_add_left hl 1), wrap, add_comm, split hl hr]
  simpa only [zero_add, add_comm (1 : ℝ)] using shift 0 1 ⌊a⌋

/-- Sum the variations over adjacent whole periods with arbitrary initial cut. -/
theorem variation_periods (hp : Function.Periodic u 1) (a : ℝ) (n : ℕ) :
    eVariationOn u (Icc a (a + (n : ℝ))) =
      (n : ℝ≥0∞) * eVariationOn u (Icc 0 1) := by
  let cuts (i : ℕ) : ℝ := a + (i : ℝ)
  have mono : Monotone cuts := fun _ _ h => add_le_add_right (Nat.cast_le.mpr h) _
  have step (i : ℕ) : eVariationOn u (Icc (cuts i) (cuts (i+1))) =
      eVariationOn u (Icc 0 1) := by
    simpa only [cuts, Nat.cast_add, Nat.cast_one, add_assoc] using variation_one hp (cuts i)
  have h := eVariationOn.sum' u mono (n := n)
  simp only [step, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  simpa only [cuts, Nat.cast_zero, add_zero] using h.symm

theorem variation_Icc (hp : Function.Periodic u 1) (hv : VarLe u δ) {n : ℕ}
    (hlen : b - a ≤ (n : ℝ)) :
    eVariationOn u (Icc a b) ≤ ENNReal.ofReal ((n : ℝ) * δ) := by
  have sub : Icc a b ⊆ Icc a (a + n) := Icc_subset_Icc le_rfl (by linarith)
  refine (eVariationOn.mono u sub).trans ?_
  rw [variation_periods hp, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  exact mul_le_mul_right hv.2 _

/-- Clamping retains both endpoint values, including a jump at the right endpoint. -/
def clampAt (a b x : ℝ) : ℝ := max a (min x b)

theorem clamp_mono (a b : ℝ) : Monotone (clampAt a b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem clamp_eq {x : ℝ} (hx : x ∈ Icc a b) : clampAt a b x = x := by
  rw [clampAt, min_eq_left hx.2, max_eq_right hx.1]

theorem variation_clamp (u : Profile) (hab : a ≤ b) :
    eVariationOn (u ∘ clampAt a b) univ = eVariationOn u (Icc a b) := by
  refine le_antisymm (eVariationOn.comp_le_of_monotoneOn u _ ((clamp_mono a b).monotoneOn _)
    fun x _ => ⟨le_max_left _ _, max_le hab (min_le_right x b)⟩) ?_
  have eq : EqOn u (u ∘ clampAt a b) (Icc a b) := by
    intro x hx
    rw [Function.comp_apply, clamp_eq hx]
  exact (eVariationOn.congr eq).le.trans (eVariationOn.mono _ (subset_univ _))

/-- Keep a constant collar on both sides and change to the same far state.
The half-open cutoff implements the right trace convention at the two new jumps. -/
def truncate (base : State) (u : Profile) (a b : ℝ) : Profile := fun x =>
  if x < a - 1 then base else if x < b + 1 then u (clampAt a b x) else base

theorem truncate_eq (base : State) (u : Profile) (a b : ℝ) :
    EqOn (truncate base u a b) u (Icc a b) := by
  intro x hx
  rw [truncate, ite_eq_right (by linarith [hx.1] : ¬ x < a - 1),
    ite_eq_left (by linarith [hx.2] : x < b + 1), clamp_eq hx]

theorem truncate_right (base : State) (hu : PeriodBV u) (a b x : ℝ) :
    ContinuousWithinAt (truncate base u a b) (Ici x) x := by
  have right : ContinuousWithinAt (u ∘ clampAt a b) (Ici x) x := by
    have hc : Continuous (clampAt a b) := by unfold clampAt; fun_prop
    exact (hu.2.1 _).comp hc.continuousWithinAt fun _ hy => clamp_mono a b hy
  by_cases hl : x < a - 1
  · apply (continuousWithinAt_const (b := base)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with y hy
    exact ite_eq_left hy
  by_cases hr : x < b + 1
  · apply right.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with y hy h
    exact (ite_eq_right (not_lt.mpr ((le_of_not_gt hl).trans hy))).trans (ite_eq_left h)
  · apply (continuousWithinAt_const (b := base)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_right (not_lt.mpr ((le_of_not_gt hl).trans hy))).trans
      (ite_eq_right (not_lt.mpr ((le_of_not_gt hr).trans hy)))

private theorem variation_step_le {f : Profile} {s : Set ℝ} {p q : State} {r : ℝ}
    (he : ∀ x ∈ s, f x = if x < r then p else q) :
    eVariationOn f s ≤ edist p q := by
  let cut (x : ℝ) : ℝ := if x < r then 0 else 1
  let g (y : ℝ) : State := if y = 0 then p else q
  have hcut : Monotone cut := by
    intro x y h
    unfold cut
    split_ifs <;> linarith
  have hmem : MapsTo cut s ({0,1} : Set ℝ) := by
    intro x _
    unfold cut
    split <;> simp
  have eq : EqOn f (g ∘ cut) s := by
    intro x hx
    rw [he x hx]
    by_cases h : x < r <;> simp [g, cut, h]
  rw [eVariationOn.congr eq]
  refine (eVariationOn.comp_le_of_monotoneOn g cut (hcut.monotoneOn _) hmem).trans ?_
  simp [eVariationOn.pair, g]

/-- Quantitative cost of the two far jumps, with no charge for clamping. -/
theorem variation_truncate (base : State) (u : Profile) (hab : a ≤ b) :
    eVariationOn (truncate base u a b) univ ≤
      edist base (u a) + eVariationOn u (Icc a b) + edist (u b) base := by
  let f := truncate base u a b
  have left : eVariationOn f (Iic a) ≤ edist base (u a) := by
    apply variation_step_le (r := a - 1)
    intro x hx
    have h : x ≤ a := hx
    simp only [f, truncate, ite_eq_left (show x < b + 1 by linarith), clampAt,
      max_eq_left ((min_le_left x b).trans h)]
  have right : eVariationOn f (Ici b) ≤ edist (u b) base := by
    apply variation_step_le (r := b + 1)
    intro x hx
    have h : b ≤ x := hx
    simp only [f, truncate, ite_eq_right (show ¬x < a - 1 by linarith), clampAt,
      min_eq_right h, max_eq_right hab]
  have split := eVariationOn.union f (isGreatest_Iic (a := a)) (isLeast_Icc hab)
  rw [Iic_union_Icc_eq_Iic hab, eVariationOn.congr (truncate_eq base u a b)] at split
  rw [← Iic_union_Ici (a := b), eVariationOn.union f isGreatest_Iic isLeast_Ici, split]
  exact add_le_add (add_le_add_left left _) right

theorem truncate_data (hu : Small base u δ) (hab : a ≤ b) {n : ℕ}
    (hlen : b - a ≤ (n : ℝ)) {ρ : ℝ} (hsize : ((n : ℝ) + 2) * δ ≤ ρ) :
    LineData base ρ (truncate base u a b) := by
  have hd := hu.2.2.1
  have hδ : δ ≤ ρ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨truncate_right base hu.1 a b, ?_, ?_, a - 1, b + 1, by linarith, ?_⟩
  · intro x
    unfold truncate
    split_ifs
    · simpa using hd.trans hδ
    · exact (hu.2.1 _).trans hδ
    · simpa using hd.trans hδ
  · refine (variation_truncate base u hab).trans ?_
    rw [edist_dist, edist_dist, dist_comm base]
    refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (hu.2.1 a))
      (variation_Icc hu.1.1 hu.2.2 hlen)) (ENNReal.ofReal_le_ofReal (hu.2.1 b))).trans ?_
    rw [← ENNReal.ofReal_add hd (by positivity), ← ENNReal.ofReal_add (by positivity) hd]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro x hx
    unfold truncate
    split_ifs with hl hr
    · rfl
    · exact (hx ⟨le_of_not_gt hl, hr.le⟩).elim
    · rfl

/-- A right trace is determined by almost-everywhere values immediately to its right. -/
theorem right_eq_of_ae {x r : ℝ} (hu : ContinuousWithinAt u (Ici x) x)
    (hv : ContinuousWithinAt v (Ici x) x) (hxr : x < r)
    (he : ∀ᵐ y : ℝ, y ∈ Ioo x r → u y = v y) : u x = v x := by
  apply tendsto_nhds_unique_of_frequently_eq (hu.mono Ioi_subset_Ici_self).tendsto
    (hv.mono Ioi_subset_Ici_self).tendsto
  rw [(nhdsGT_basis x).frequently_iff]
  intro z hz
  obtain ⟨y,⟨hy,h⟩,heq⟩ := exists_good_time (lt_min hz hxr) he
  exact ⟨y,⟨hy,(lt_min_iff.mp h).1⟩,heq ⟨hy,(lt_min_iff.mp h).2⟩⟩

namespace LineSolver

variable {G : Gas} (L : LineSolver G base) {U V W : Flow} {t x : ℝ}

theorem smallRadius_pos : 0 < L.smallRadius :=
  div_pos L.radius_pos (by positivity)

/-- E2 with an exact trace at the initial time. -/
theorem solve_exact {f : Profile} (hf : LineData base L.radius f) :
    ∃ V, L.line V ∧ V 0 = f := by
  obtain ⟨V,hV,h0⟩ := L.solve f hf
  refine ⟨V,hV,funext fun x => right_eq_of_ae (L.right hV 0 ⟨le_rfl,zero_le_one⟩ x)
    (hf.right x) (show x < x + 1 by linarith) ?_⟩
  filter_upwards [h0] with y hy using fun _ => hy

theorem window_data (hu : Small base u δ) (hδ : δ ≤ L.smallRadius)
    (hab : a ≤ b) (hlen : b - a ≤ 2) :
    LineData base L.radius (truncate base u (a - L.speed - 1) (b + L.speed + 1)) := by
  apply truncate_data (n := L.periods) hu (by linarith [L.speed_nonneg])
  · unfold periods
    linarith [Nat.le_ceil (2 * L.speed + 4)]
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < L.periods + 2)).mp hδ

theorem window_subset (a b : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Icc a b ⊆ L.cone (a - L.speed - 1) (b + L.speed + 1) t := by
  have h := mul_le_of_le_one_right L.speed_nonneg ht.2
  rintro z ⟨hz,hz'⟩
  exact ⟨by linarith, by linarith⟩

/-- Pointwise domain of dependence, including points of discontinuity. -/
theorem line_agree (hV : L.line V) (hW : L.line W) (he : EqOn (V 0) (W 0) (Ioo a b))
    (ht : t ∈ Icc (0 : ℝ) 1) : EqOn (V t) (W t) (L.cone a b t) := by
  intro x hx
  obtain ⟨hl,hr⟩ := hx
  have hab : a < b := by linarith [mul_nonneg L.speed_nonneg ht.1]
  apply right_eq_of_ae (L.right hV t ht x) (L.right hW t ht x) hr
  filter_upwards [L.finiteSpeed hV hW a b hab he t ht] with y hy
  exact fun h => hy ⟨hl.trans h.1,h.2⟩

/-- Two unrelated line extensions agree on the overlap of their cones. -/
theorem overlap {a' b' : ℝ} (hV : L.line V) (hW : L.line W)
    (huV : EqOn (V 0) u (Ioo a b)) (huW : EqOn (W 0) u (Ioo a' b'))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    EqOn (V t) (W t) (L.cone a b t ∩ L.cone a' b' t) := by
  have he : EqOn (V 0) (W 0) (Ioo (max a a') (min b b')) := by
    rw [← Ioo_inter_Ioo]
    exact fun _ h => (huV h.1).trans (huW h.2).symm
  unfold cone
  rw [Ioo_inter_Ioo, max_add_add_right, min_sub_sub_right]
  exact L.line_agree hV hW he ht

/-- Construct a single flow by choosing one truncated line solution for each
spatial origin. The choices themselves need no spatial regularity. -/
theorem exists_patched (hu : Small base u δ) (hδ : δ ≤ L.smallRadius) :
    ∃ U, L.Patched u U := by
  choose V hV h0 using fun y : ℝ => L.solve_exact
    (L.window_data hu hδ (show y ≤ y + 1 by linarith) (by linarith))
  refine ⟨fun t x => V x t x, fun t ht x =>
    ⟨V x,hV x,x - L.speed - 1,x + 1 + L.speed + 1,?_,L.window_subset x (x+1) ht
      ⟨le_rfl,by linarith⟩,rfl⟩⟩
  rw [h0]
  exact (truncate_eq _ _ _ _).mono Ioo_subset_Icc_self

variable {L}

theorem Patched.agree (h : L.Patched u U) (hV : L.line V)
    (he : EqOn (V 0) u (Ioo a b)) (ht : t ∈ Icc (0 : ℝ) 1) :
    EqOn (U t) (V t) (L.cone a b t) := by
  intro x hx
  obtain ⟨W,hW,l,r,he',hx',hw⟩ := h t ht x
  exact hw.trans (L.overlap hW hV he' he ht ⟨hx',hx⟩)

theorem Patched.unique (h : L.Patched u U) (h' : L.Patched u V) :
    EqOn U V (Icc 0 1) := by
  intro t ht
  funext x
  obtain ⟨W,hW,a,b,he,hx,hw⟩ := h' t ht x
  exact (h.agree hW he ht hx).trans hw.symm

theorem Patched.initial (h : L.Patched u U) : U 0 = u := by
  funext x
  obtain ⟨V,_,a,b,he,hx,h0⟩ := h 0 ⟨le_rfl,zero_le_one⟩ x
  exact h0.trans (he (by simpa [cone] using hx))

theorem Patched.translate (h : L.Patched u U) (d : ℝ) :
    L.Patched (fun x => u (x+d)) (fun t x => U t (x+d)) := by
  intro t ht x
  obtain ⟨V,hV,a,b,he,⟨hl,hr⟩,hv⟩ := h t ht (x+d)
  refine ⟨_,L.translate hV d,a-d,b-d,?_,⟨by linarith,by linarith⟩,hv⟩
  rintro z ⟨h₁,h₂⟩
  exact he (x := z+d) ⟨by linarith,by linarith⟩

theorem Patched.covariant (h : L.Patched u U) {d : ℝ}
    (hv : L.Patched (fun x => u (x+d)) V) :
    EqOn V (fun t x => U t (x+d)) (Icc 0 1) :=
  hv.unique (h.translate d)

theorem Patched.periodic (h : L.Patched u U) (hp : Function.Periodic u 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : Function.Periodic (U t) 1 := by
  have shifted := h.translate 1
  rw [show (fun x => u (x+1)) = u from funext hp] at shifted
  exact fun x => congrFun (shifted.unique h ht) x

theorem Patched.inChart (h : L.Patched u U) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    InChart G (U t x) := by
  obtain ⟨V,hV,_,_,_,_,hv⟩ := h t ht x
  rw [hv]
  exact L.chart hV t ht x

/-- The same line solution represents the whole rectangle, including the
time and space boundaries. The initial datum and the two exterior jumps are fixed. -/
theorem Patched.window (h : L.Patched u U) (hu : Small base u δ) (hδ : δ ≤ L.smallRadius)
    (hab : a ≤ b) (hlen : b - a ≤ 2) :
    ∃ V, L.line V ∧ V 0 = truncate base u (a - L.speed - 1) (b + L.speed + 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, EqOn (U t) (V t) (Icc a b) := by
  obtain ⟨V,hV,h0⟩ := L.solve_exact (L.window_data hu hδ hab hlen)
  refine ⟨V,hV,h0,fun t ht => (h.agree hV ?_ ht).mono (L.window_subset a b ht)⟩
  rw [h0]
  exact (truncate_eq _ _ _ _).mono Ioo_subset_Icc_self

/-- A single line solution for the two-period test functions of WeakPeriod. -/
theorem Patched.two_periods (h : L.Patched u U) (hu : Small base u δ)
    (hδ : δ ≤ L.smallRadius) :
    ∃ V, L.line V ∧ ∀ t ∈ Icc (0 : ℝ) 1, EqOn (U t) (V t) (Icc 0 2) := by
  obtain ⟨V,hV,_,he⟩ := h.window hu hδ (show (0 : ℝ) ≤ 2 by norm_num) (by norm_num)
  exact ⟨V,hV,he⟩

/-- A witness at x represents a neighborhood of x, so the right traces are
independent of all pointwise choices. -/
theorem Patched.right (h : L.Patched u U) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ContinuousWithinAt (U t) (Ici x) x := by
  obtain ⟨V,hV,a,b,he,hx,hx'⟩ := h t ht x
  apply (L.right hV t ht x).congr_of_eventuallyEq _ hx'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hy
  exact h.agree hV he ht hy

theorem Patched.periodBV (h : L.Patched u U) (hu : Small base u δ)
    (hδ : δ ≤ L.smallRadius) (ht : t ∈ Icc (0 : ℝ) 1) : PeriodBV (U t) := by
  obtain ⟨V,hV,_,he⟩ := h.window hu hδ zero_le_one (by norm_num)
  refine ⟨h.periodic hu.1.1 ht,h.right ht,?_⟩
  unfold BoundedVariationOn
  rw [eVariationOn.congr (he t ht)]
  exact (L.bv hV t ht).mono (subset_univ _)

/-- Domain of dependence for two possibly different periodic data. -/
theorem Patched.finiteSpeed (h : L.Patched u U) (hv : L.Patched v V)
    (he : EqOn u v (Ioo a b)) (ht : t ∈ Icc (0 : ℝ) 1) :
    EqOn (U t) (V t) (L.cone a b t) := by
  intro x hx
  obtain ⟨W,hW,l,r,hw,hx',hw'⟩ := hv t ht x
  have he' : EqOn (W 0) u (Ioo (max a l) (min b r)) := by
    rw [← Ioo_inter_Ioo]
    exact fun _ hz => (hw hz.2).trans (he hz.1).symm
  have hm : x ∈ L.cone a b t ∩ L.cone l r t := ⟨hx,hx'⟩
  unfold cone at hm
  rw [Ioo_inter_Ioo, max_add_add_right, min_sub_sub_right] at hm
  exact (h.agree hW he' ht hm).trans hw'.symm

/-- Restarting from any intermediate slice gives the same values on the
common time interval. The spatial cone at time s is the initial interval
for the comparison on the remaining time slab. -/
theorem Patched.restart (h : L.Patched u U) (resume : L.Resumable)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hv : L.Patched (U s) V) :
    EqOn V (fun t => U (s+t)) (Icc 0 (1-s)) := by
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,by linarith [ht.2,hs.1]⟩
  have hst : s+t ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hs.1 ht.1,by linarith [ht.2]⟩
  funext x
  obtain ⟨W,hW,a,b,he,hx,hw⟩ := h (s+t) hst x
  obtain ⟨R,hR,hr⟩ := resume hW s hs
  have hr0 : R 0 = W s := by
    simpa using hr (show (0 : ℝ) ∈ Icc 0 (1-s) from ⟨le_rfl,sub_nonneg.mpr hs.2⟩)
  have he' : EqOn (R 0) (U s) (L.cone a b s) := by
    rw [hr0]
    exact (h.agree hW he hs).symm
  have hx' : x ∈ L.cone (a + L.speed*s) (b - L.speed*s) t := by
    obtain ⟨hl,hr'⟩ := hx
    exact ⟨by linarith,by linarith⟩
  exact (hv.agree hR he' ht' hx').trans ((congrFun (hr ht) x).trans hw.symm)

/-- Local periodic trajectory on the unit time interval. Freeze at both time
endpoints to give periodic profiles on all of ℝ for use with global test fields.
Only the restriction to [0,1] is asserted to solve the patched problem. -/
theorem localize (L : LineSolver G base) (hu : Small base u δ) (hδ : δ ≤ L.smallRadius) :
    ∃ U, L.Patched u U ∧ U 0 = u ∧ (∀ t, PeriodBV (U t)) ∧ ∀ t x, InChart G (U t x) := by
  obtain ⟨U,h⟩ := L.exists_patched hu hδ
  have hc (t : ℝ) : clampAt 0 1 t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have hp : L.Patched u (U ∘ clampAt 0 1) := by
    intro t ht
    rw [Function.comp_apply, clamp_eq ht]
    exact h t ht
  exact ⟨_,hp,hp.initial,fun t => h.periodBV hu hδ (hc t),fun t => h.inChart (hc t)⟩

end LineSolver

end Localize
end PeriodicEuler
end
end
