-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShockSpeed
public import PeriodicEuler.WidthSpeeds
public import PeriodicEuler.InitialFans
public import PeriodicEuler.CommonBox

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
namespace ShockMean

open EntropyProduction Width.Subflight

set_option autoImplicit false

/-! # Arithmetic mean speed on the Hugoniot locus

Reversing the two states preserves the Rankine–Hugoniot speed and
negates the velocity jump. On the smooth continuation of each branch
this cancels the terms of first order in the two endpoint expansions.
The reverse jump need not itself be admissible. -/

variable {G : Gas} {base l r : State} {s : ℝ}

private abbrev Param := ℝ × State

private theorem reverse (h : RankineHugoniot G l r s) : RankineHugoniot G r l s :=
  ⟨by linear_combination -h.mass, by linear_combination -h.momentum,
    by linear_combination -h.energy⟩

/-- Both branches parameterized from the left, including the continuation
through zero. The backward fast branch takes the opposite parameter. -/
private theorem branch (gas : G.Regular base) (w : Bool) :
    ∃ (b : Param → ℝ) (Y : Param → State),
      ContDiffAt ℝ ∞ b (0,base) ∧ ContDiffAt ℝ ∞ Y (0,base) ∧
      (∀ x, Y (0,x) = x) ∧
      (∀ᶠ x in 𝓝 base, b (0,x) = oriented w (G.soundSpeed x)) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ),base), velocity (Y q) = velocity q.2 + q.1 ∧
        (if w then 0 < b q else b q < 0) ∧ RankineHugoniot G q.2 (Y q) (b q) := by
  obtain ⟨c,K,hc,hK,_,h⟩ := ShockBranch.velocity_branches gas
  have hc0 := WaveSplice.shock_speed_zero gas hc hK (h.mono fun _ hq => ⟨hq.1,hq.2.2.1⟩)
  let T := fun q : Param => (oriented w (-q.1),q.2)
  have hT : ContDiffAt ℝ ∞ T (0,base) := by
    cases w <;> simp [T, oriented] <;> fun_prop
  have hT0 (x : State) : T (0,x) = (0,x) := by cases w <;> simp [T, oriented]
  have hc' := (show ContDiffAt ℝ ∞ c (T (0,base)) by rw [hT0]; exact hc).comp _ hT
  have hK' := (show ContDiffAt ℝ ∞ K (T (0,base)) by rw [hT0]; exact hK).comp _ hT
  let b := fun q => oriented w (c (T q))
  let Y := fun q : Param => (velocity q.2 + q.1, pressure q.2 - (T q).1 * c (T q),
    entropy q.2 + (-(T q).1) ^ 3 * K (T q))
  refine ⟨b,Y,?_,?_,?_,?_,?_⟩
  · cases w
    · exact hc'.neg
    · exact hc'
  · exact (contDiffAt_snd.fst.add contDiffAt_fst).prodMk
      ((contDiffAt_snd.snd.fst.sub (hT.fst.mul hc')).prodMk
        (contDiffAt_snd.snd.snd.add ((hT.fst.neg.pow 3).mul hK')))
  · intro x
    simp [Y,hT0,velocity,pressure,entropy]
  · filter_upwards [hc0] with x hx
    simp only [b,hT0,hx]
  · have ht : Tendsto T (𝓝 (0,base)) (𝓝 (0,base)) := by
      simpa only [hT0] using hT.continuousAt.tendsto
    filter_upwards [ht.eventually h] with q hq
    refine ⟨rfl,?_,?_⟩
    · cases w <;> simp [b,oriented,hq.1]
    · cases w with
      | false => simpa [Y,b,T,oriented] using hq.2.2.1
      | true => simpa [Y,b,T,oriented] using reverse hq.2.2.2

/-- Apply smooth division first to the speed, then to the difference
of the resulting secants at the two ends. -/
private theorem quadratic {b : Param → ℝ} {Y : Param → State}
    (hb : ContDiffAt ℝ ∞ b (0,base)) (hY : ContDiffAt ℝ ∞ Y (0,base))
    (h0 : ∀ x, Y (0,x) = x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q in 𝓝 ((0 : ℝ),base), b q = b (-q.1,Y q) →
      |b q - (b (0,q.2) + b (0,Y q)) / 2| ≤ B * |q.1|^2 := by
  let T := fun q : Param => (-q.1,Y q)
  have hT : ContDiffAt ℝ ∞ T (0,base) := contDiffAt_fst.neg.prodMk hY
  have hT0 (x : State) : T (0,x) = (0,x) := by simp [T,h0]
  have ht : Tendsto T (𝓝 (0,base)) (𝓝 (0,base)) := by
    simpa only [hT0] using hT.continuousAt.tendsto
  obtain ⟨k,hk,_,hsec⟩ := ShockBranch.smooth_secant hb
  have hk' := (show ContDiffAt ℝ ∞ k (T (0,base)) by rw [hT0]; exact hk).comp _ hT
  obtain ⟨A,hA,_,hsub⟩ := ShockBranch.smooth_secant (hk.sub hk')
  let B := |A (0,base) / 2| + 1
  have hB : |A (0,base) / 2| < B := lt_add_one _
  refine ⟨B,le_add_of_nonneg_left (abs_nonneg _),?_⟩
  filter_upwards [hsec, ht.eventually hsec, hsub,
    (hA.continuousAt.div_const 2).abs.eventually (gt_mem_nhds hB)] with q hl hr hd hbound
  intro he
  change b (-q.1,Y q) - b (0,Y q) = -q.1 * k (T q) at hr
  rw [← he] at hr
  simp only [Function.comp_apply,hT0,sub_self,sub_zero] at hd
  have eq : b q - (b (0,q.2) + b (0,Y q)) / 2 = A q / 2 * q.1^2 := by
    linear_combination hl / 2 + hr / 2 + q.1 / 2 * hd
  rw [eq,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (le_of_lt hbound) (sq_nonneg _)

private def jump (q : State × State) : Param := (velocity q.2 - velocity q.1,q.1)

private theorem jump_tendsto (x : State) : Tendsto jump (𝓝 (x,x)) (𝓝 (0,x)) := by
  have h : ContinuousAt jump (x,x) := by unfold jump velocity; fun_prop
  simpa [jump] using h.tendsto

/-- Identify the signed speed and the other state from a nontrivial RH
jump. This applies in either order, regardless of the sign of [u]. -/
private theorem identify (gas : G.Regular base) (w : Bool) {b : Param → ℝ} {Y : Param → State}
    (hY : ContDiffAt ℝ ∞ Y (0,base)) (h0 : Y (0,base) = base)
    (h : ∀ᶠ q in 𝓝 ((0 : ℝ),base), velocity (Y q) = velocity q.2 + q.1 ∧
        (if w then 0 < b q else b q < 0) ∧ RankineHugoniot G q.2 (Y q) (b q)) :
    ∀ᶠ q : State × State in 𝓝 (base,base), ∀ s : ℝ, RankineHugoniot G q.1 q.2 s →
      velocity q.2 ≠ velocity q.1 → (if w then 0 < s else s < 0) →
      q.2 = Y (jump q) ∧ s = b (jump q) := by
  obtain ⟨W,hw,uniq⟩ := PhysicalTimes.shock_unique gas
  have hy : Tendsto Y (𝓝 (0,base)) (𝓝 base) := by simpa only [h0] using hY.continuousAt.tendsto
  have ht := jump_tendsto base
  filter_upwards [continuousAt_fst.tendsto.eventually hw, continuousAt_snd.tendsto.eventually hw,
    (hy.comp ht).eventually hw, ht.eventually h] with q hl hr he hq
  intro s rh hu hs
  have hp : 0 < s * b (jump q) := by
    cases w
    · exact mul_pos_of_neg_of_neg hs hq.2.1
    · exact mul_pos hs hq.2.1
  have hv : velocity q.2 = velocity (Y (jump q)) := by
    rw [hq.1]
    exact (add_sub_cancel _ _).symm
  have eq := uniq _ hl _ hr (Y (jump q)) he s _ hp rh hq.2.2 hv
  have rh' : RankineHugoniot G q.1 q.2 (b (jump q)) := eq.symm ▸ hq.2.2
  exact ⟨eq,(ShockSpeed.actual_eq rh hu).symm.trans (ShockSpeed.actual_eq rh' hu)⟩

private theorem family (gas : G.Regular base) (w : Bool) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q : State × State in 𝓝 (base,base), ∀ s : ℝ,
      RankineHugoniot G q.1 q.2 s → velocity q.2 ≠ velocity q.1 →
      (if w then 0 < s else s < 0) →
      |s - oriented w ((G.soundSpeed q.1 + G.soundSpeed q.2) / 2)| ≤
        B * |velocity q.2 - velocity q.1|^2 := by
  obtain ⟨b,Y,hb,hY,h0,hc,h⟩ := branch gas w
  obtain ⟨B,hB,hquad⟩ := quadratic hb hY h0
  have hi := identify gas w hY (h0 base) h
  have swap : Tendsto Prod.swap (𝓝 (base,base)) (𝓝 (base,base)) :=
    continuousAt_snd.tendsto.prodMk_nhds continuousAt_fst.tendsto
  refine ⟨B,hB,?_⟩
  filter_upwards [hi, swap.eventually hi, (jump_tendsto base).eventually hquad,
    continuousAt_fst.tendsto.eventually hc, continuousAt_snd.tendsto.eventually hc]
    with q hf hr hq hl hu
  intro s rh hn hs
  obtain ⟨hy,he⟩ := hf s rh hn hs
  have rev : s = b (-((jump q).1),Y (jump q)) := by
    rw [← hy]
    simpa only [jump,Prod.fst_swap,Prod.snd_swap,neg_sub] using
      (hr s (reverse rh) hn.symm hs).2
  specialize hq (he.symm.trans rev)
  change |b (jump q) - (b (0,q.1) + b (0,Y (jump q))) / 2| ≤ _ at hq
  rw [← he,← hy,hl,hu] at hq
  have mean (x y : ℝ) : (oriented w x + oriented w y) / 2 = oriented w ((x+y) / 2) := by
    cases w <;> simp [oriented]
    ring
  rw [mean] at hq
  exact hq

/-- A common bound for both families. The Boolean flag is true for fast
fronts and false for slow fronts, as in the width functional. -/
def Bounds (G : Gas) (Ω : Set State) (B : ℝ) : Prop :=
  ∀ {l r : State} {s : ℝ} {w : Bool}, l ∈ Ω → r ∈ Ω → RankineHugoniot G l r s →
    velocity r ≠ velocity l → (if w then 0 < s else s < 0) →
    |s - oriented w ((G.soundSpeed l + G.soundSpeed r) / 2)| ≤
      B * |velocity r - velocity l|^2

/-- The radius and coefficient depend only on the regular gas at the
reference state. There is no lower cutoff on the size of a jump. -/
theorem uniform (gas : G.Regular base) :
    ∃ d > 0, ∃ B : ℝ, 1 ≤ B ∧ Bounds G (closedBall base d) B := by
  obtain ⟨A,hA,hz⟩ := family gas false
  obtain ⟨B,_,hw⟩ := family gas true
  obtain ⟨d,hd,h⟩ := nhds_basis_closedBall.mem_iff.mp (hz.and hw)
  refine ⟨d,hd,max A B,hA.trans (le_max_left _ _),?_⟩
  intro l r s w hl hr rh hn hs
  have ⟨z,f⟩ := h (show (l,r) ∈ closedBall (base,base) d by
    rw [mem_closedBall,Prod.dist_eq]; exact max_le hl hr)
  cases w
  · exact (z s rh hn hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (f s rh hn hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

variable {Ω Ω' : Set State} {B B' ε σ : ℝ} {w : Bool}

/-- Restrict the state domain and enlarge the constant for a common chart. -/
theorem Bounds.mono (h : Bounds G Ω B) (hΩ : Ω' ⊆ Ω) (hB : B ≤ B') : Bounds G Ω' B' := by
  intro l r s w hl hr rh hn hs
  exact (h (hΩ hl) (hΩ hr) rh hn hs).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))

/-- Use the signed velocity strength recorded on a compressive front. -/
theorem Bounds.shock (h : Bounds G Ω B) (hl : l ∈ Ω) (hr : r ∈ Ω)
    (rh : RankineHugoniot G l r s) (strength : velocity r - velocity l = σ)
    (drop : σ < 0) (hs : if w then 0 < s else s < 0) :
    |s - oriented w ((G.soundSpeed l + G.soundSpeed r) / 2)| ≤ B * |σ|^2 := by
  rw [← strength]
  exact h hl hr rh (sub_neg.mp (strength.trans_lt drop)).ne hs

open PrefixLink.CrossingGeometry

/-- The shock constructor stores the exact speed existentially. Momentum
recovers it as the pressure jump divided by the velocity jump. -/
theorem Bounds.edge (h : Bounds G Ω B) (hl : l ∈ Ω) (hr : r ∈ Ω)
    (e : InitialFans.Edge G base ε l (if w then .fast else .slow,σ) r) (drop : σ < 0) :
    |ShockSpeed.actual l r - oriented w ((G.soundSpeed l + G.soundSpeed r) / 2)| ≤
      B * |σ|^2 := by
  generalize ha : (if w then Family.fast else Family.slow) = a at e
  cases e with
  | shock neg strength sign rh =>
    rw [ShockSpeed.actual_eq rh (sub_neg.mp (strength.trans_lt neg)).ne]
    apply h.shock hl hr rh strength neg
    rcases sign with ⟨rfl,hs,_⟩ | ⟨rfl,hs,_⟩ <;> cases w <;> simp_all
  | rare rise => exact (drop.not_gt rise).elim
  | stationary => cases w <;> simp at ha

/-- Only the tracking adjustment of the cut speed remains a mesh input.
The quadratic term of the shock case of Motion follows from RH. -/
theorem Bounds.motion (h : Bounds G Ω B) {p : Width.Subflight} {i : ℕ}
    (hl : p.state i ∈ Ω) (hr : p.state (i+1) ∈ Ω) (hk : p.kind i = .shock s)
    (rh : RankineHugoniot G (p.state i) (p.state (i+1)) s)
    (drop : p.velocityJump i < 0) (hs : if p.family i then 0 < s else s < 0)
    (adj : |p.v (i+1) - s| ≤ ε) : p.Motion G.soundSpeed B ε i := by
  rw [Motion,hk]
  exact ⟨adj,h.shock hl hr rh rfl drop hs⟩

/-- Read both speed estimates directly from the physical comparison row.
The family and strength come from the physical law and only the
perturbation comes from validity of the row. -/
theorem Bounds.physical (h : Bounds G Ω B) {f : FrontConvergence.Front} {C : ℝ}
    (hl : f.left ∈ Ω) (hr : f.right ∈ Ω) (hk : f.kind = .shock σ s)
    (phys : PhysicalFront G base w f) (valid : f.Valid C ε) :
    |f.speed - s| ≤ ε ∧
      |s - oriented w ((G.soundSpeed f.left + G.soundSpeed f.right) / 2)| ≤
        B * |velocity f.right - velocity f.left|^2 := by
  simp only [PhysicalFront,FrontConvergence.Front.Valid,hk] at phys valid
  obtain ⟨drop,strength,hs,rh⟩ := phys
  rw [strength]
  exact ⟨valid.1,h.shock hl hr rh strength drop hs⟩

/-- For a solver wave the negative strength selects the Hugoniot branch.
Both the exact jump equations and the mean speed estimate follow on
one ball inside the solver radius. -/
theorem wave (m : GasSolver G base) :
    ∃ d ∈ Ioo 0 m.radius, ∃ B : ℝ, 1 ≤ B ∧
      ∀ {l r : State} {σ : ℝ} {w : Bool}, l ∈ closedBall base d → r ∈ closedBall base d →
        FrozenFront.Wave m w σ l r → σ < 0 →
        RankineHugoniot G l r (ShockSpeed.actual l r) ∧
        |ShockSpeed.actual l r - oriented w ((G.soundSpeed l + G.soundSpeed r) / 2)| ≤
          B * |σ|^2 := by
  obtain ⟨a,ha,B,hB,h⟩ := uniform (m.estimates.regular base (mem_closedBall_self m.positive.le))
  have hz := (jump_tendsto base).eventually m.hugoniot.z
  have ht : Tendsto (fun q : State × State => (velocity q.2 - velocity q.1,q.2))
      (𝓝 (base,base)) (𝓝 (0,base)) :=
    (continuousAt_fst.tendsto.comp (jump_tendsto base)).prodMk_nhds continuousAt_snd.tendsto
  have hw := ht.eventually m.hugoniot.w
  obtain ⟨b,hb,branches⟩ := nhds_basis_closedBall.mem_iff.mp (hz.and hw)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min m.positive (lt_min ha hb))
  obtain ⟨hm,da,db⟩ := (show d < m.radius ∧ d < a ∧ d < b by
    simpa only [lt_min_iff] using hd')
  refine ⟨d,⟨hd,hm⟩,B,hB,?_⟩
  intro l r σ w hl hr e drop
  have hv := e.strength
  have hn := sub_neg.mp (hv.trans_lt drop)
  have ⟨z,f⟩ := branches (show (l,r) ∈ closedBall (base,base) b by
    rw [mem_closedBall,Prod.dist_eq]; exact (max_le hl hr).trans db.le)
  have hex : ∃ s : ℝ, (if w then 0 < s else s < 0) ∧ RankineHugoniot G l r s := by
    cases w
    · have he : r = PhysicalTimes.zEnd m.curves (σ,l) := e
      simpa [jump,hv,← he] using z (hv.trans_lt drop)
    · have he : l = PhysicalTimes.wStart m.curves (σ,r) := e
      simpa [hv,← he] using f (hv.trans_lt drop)
  obtain ⟨s,hs,rh⟩ := hex
  rw [ShockSpeed.actual_eq rh hn.ne]
  exact ⟨rh,h.shock (closedBall_subset_closedBall da.le hl)
    (closedBall_subset_closedBall da.le hr) rh hv drop hs⟩

end ShockMean
end PeriodicEuler
end
end
