-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BothFamilies
public import PeriodicEuler.WaveRuns
public import PeriodicEuler.Slab

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace PeriodicEuler

variable {G : Gas} {base : State} {L : LineInput G base} {d A H : ℝ}
  {U : Flow} {q : Scheme L d A H} {w : Working G base q.solver q.p.domain q.p.c}

/-- Remaining inputs on the measured fronts. They specify actual
approximating histories and interval geometry on finite windows. -/
structure Observations {G : Gas} {base : State} {L : LineInput G base}
    {d A H : ℝ} (q : Scheme L d A H) (U : Flow)
    (w : Working G base q.solver q.p.domain q.p.c) (models : LineModels L.toLineSolver) where
  coeff : Sound.Coefficients
  large : coeff.bound ≤ q.p.M
  radius : q.p.ρ ≤ coeff.radius
  one : 1 ≤ coeff.L
  size : w.box.fits coeff.L
  pressure : w.pressure.room coeff.L
  tracking : Sound.Draw q U w models
  localWaves : ∀ b l T : ℝ, 0 < b → 0 ≤ l → 2*b + (2*l + b^2) ≤ q.p.ρ → 0 < T →
    (∀ r ∈ Icc 0 T, RegularTime G U r) →
    ∀ g, Sound.Pairs coeff tracking b l T g
  windows : ∀ s a k T : ℝ, 0 ≤ s → 0 ≤ a → 0 ≤ k → a + k ≤ q.p.r → 0 < T →
    (∀ t ∈ Icc 0 T, RegularTime G U (s+t)) →
    WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k s →
    (∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k (s+t)) →
    ∀ g, Nonempty (WindowInput L.toLineSolver models q.solver U q.p.domain q.p.toParameters s a k T w g)

/-- The BV slicing on a reached slab identifies all ordinary jumps on
the restart interval. No bound on the earlier wave masses is needed. -/
theorem Observations.simple {s : ℝ} {R : Set ℝ} {u : Profile}
    (w : Working G base q.solver q.p.domain q.p.c)
    (line : LineBounds L) (slice : CylinderSlicing) (compact : IsCompact q.p.domain)
    (mx : MaximalFlow L u U R) (hs : 0 ≤ s) (endTime : RegularTime G U (s+1))
    (inside : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ q.p.domain) :
    ∀ᵐ t : ℝ, t ∈ Icc s (s+1) → PhysicalTimes.Simple G q.solver (U t) := by
  have reached := (mx.domain _).mp endTime.1
  have valid (r : ℝ) (hr : r ∈ Icc 0 (s+1)) := mx.regular r (mx.graph.downward reached hr)
  have hv : RegularTime G U (0+(s+1)) := by simpa only [zero_add] using endTime
  obtain ⟨graphs⟩ := mx.graphs line slice w compact inside le_rfl
    (show 0 < s+1 by linarith) hv
  have H : PhysicalTimes.Slicing (EntropySlice.augment G U) U graphs.curves
      graphs.speed graphs.D (s+1) := by simpa only [zero_add] using graphs.slicing
  have good := H.ordinary w.laws graphs.range (by linarith) valid
    (fun r hr => inside r hr.1 (valid r hr))
  filter_upwards [good] with t ht
  intro hmem
  exact (ht ⟨hs.trans hmem.1,hmem.2⟩).1.simple

/-- An ordinary capped start in a reached window can be continued for
a full unit, even when it is close to the end of that window. The
data threshold and the wave threshold were both chosen inside the
restart radius. This argument does not require a global solution. -/
theorem Observations.ready {δ b k T s : ℝ} {R : Set ℝ} {u : Profile}
    (w : Working G base q.solver q.p.domain q.p.c)
    (line : LineBounds L) (slice : CylinderSlicing) (compact : IsCompact q.p.domain)
    (hl : LocalInput q) (hc : ChartBounds G (closedBall base d) A)
    (mx : MaximalFlow L u U R) (hu : Small base u δ) (hd : δ ≤ q.p.d₀)
    (inside : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ q.p.domain)
    (room : q.room) (hb : 0 < b) (hk : 0 ≤ k) (hs : 2*b + (2*k + b^2) ≤ q.p.ρ)
    (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (atStart : Sound.Capped q U b k T s) : Sound.Ready q U w b k s := by
  obtain ⟨hmem,cap⟩ := atStart
  have ht := hmem.1
  have hv := valid s hmem
  let m := A^2*(2*q.J+1)
  have hj : 1 ≤ 2*q.J+1 := by linarith [hl.one]
  have hm : 0 ≤ m := mul_nonneg (sq_nonneg _) (zero_le_one.trans hj)
  have lim : b+k ≤ q.p.ρ := by linarith only [hb,hk,hs,sq_nonneg b]
  have cap₀ := (add_le_add cap.1 cap.2).trans lim
  have rad : q.p.ρ ≤ q.p.R/5 := room.1.trans (min_le_left _ _)
  have rad' : q.p.ρ ≤ 1/(132*q.p.c₁) := room.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have rad'' : q.p.ρ ≤ q.p.R/(2*(m+1)) := room.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ : 0 < q.p.ρ := q.p.hρ
  have hcell : 3*b+(3*k+2*b^2) ≤ q.p.R := by linarith only [hs,rad,hρ,hb,hk]
  have hstep : OneStep.Scale b k q.p.c₁ := by
    have pos := zero_lt_one.trans_le q.p.solver
    exact ⟨hb,hk,q.p.solver,by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (lim.trans rad')⟩
  let S := (hl.profile mx hu hd).slices
  have size : VarLe (U s) ((2*q.J+1)*(soundMass (q.solver.W U) s + q.solver.K U s)) :=
    (S.slice s ht hv).size (zero_le_one.trans q.p.hD) S.positive q.cubic
      (cap₀.trans (by linarith only [rad,hρ])) (S.vy s ht hv) (S.py s ht hv)
  have close (x : ℝ) : dist (U s x) base ≤ q.p.R := by
    have h₀ : Small base (U 0) δ := mx.graph.initial.symm ▸ hu
    have hv₀ : RegularTime G U 0 := valid _ ⟨le_rfl,hmem.1.trans hmem.2⟩
    refine (state_near hc (mem_closedBall_self (hu.2.2.1.trans (hd.trans q.small)))
      h₀ (fun y => q.inside (inside _ le_rfl hv₀ y)) ht hv
      (fun y => q.inside (inside _ ht hv y)) size x).trans ?_
    have H1 := (le_div_iff₀ (show 0 < 2*(m+1) by positivity)).mp rad''
    have H2 := mul_le_mul_of_nonneg_left cap₀ hm
    have H3 := mul_le_mul_of_nonneg_left (hd.trans room.2) (sq_nonneg A)
    have H4 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg A) hj) hρ.le
    unfold m at H1 H2
    linarith only [H1,H2,H3,H4,hρ]
  obtain ⟨small,patch⟩ := hl.restart_at mx hu hd ht hv close hcell cap
  have reach := (mx.graph.restart ((mx.domain _).mp hv.1) small le_rfl).1
  have reg : ∀ t ∈ Icc s (s+1), RegularTime G U t := fun t h => mx.regular t (reach h)
  exact ⟨ht,close,reg,hstep,hcell,cap,small,patch,
    fun t h x => w.covers (inside t (ht.trans h.1) (reg t h) x),
    Observations.simple (q := q) w line slice compact mx ht
      (reg _ (right_mem_Icc.mpr (by linarith))) inside⟩

structure Diagrams {G : Gas} {base : State} {L : LineInput G base}
    {d A H : ℝ} (q : Scheme L d A H) (U : Flow)
    (w : Working G base q.solver q.p.domain q.p.c) (models : LineModels L.toLineSolver)
    extends Observations q U w models where
  room : q.room
  scale : 0 ≤ sourceFactor q.p.X q.p.Y * q.p.P
  loss : 6 * (sourceFactor q.p.X q.p.Y * q.p.P * q.p.r^3) ≤ 1

theorem Diagrams.toGeometry {δ K₀ : ℝ} {u : Profile} {R : Set ℝ} {models : LineModels L.toLineSolver} (h : Diagrams q U w models)
    (line : LineBounds L) (slice : CylinderSlicing) (compact : IsCompact q.p.domain)
    (hl : LocalInput q) (hc : ChartBounds G (closedBall base d) A)
    (hk₀ : 0 ≤ K₀) (formula : FrontConvergence.LineErrorFormula L.toLineSolver K₀)
    (mx : MaximalFlow L u U R) (hu : Small base u δ) (hd : δ ≤ q.p.d₀) :
    Geometry q U := by
  have initial : ∀ x, u x ∈ q.p.domain :=
    fun x => q.initial (mem_closedBall.mpr ((hu.2.1 x).trans hd))
  have inside : ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ q.p.domain :=
    fun t _ hv => mx.range hl.states initial t hv.1
  refine ⟨fun b l T => Sound.WaveInputs.of_measures (w := w) h.large h.radius inside ?_,?_,?_⟩
  · intro hb hk hs hT valid
    have endTime : RegularTime G U (0+T) := by
      simpa only [zero_add] using valid T (right_mem_Icc.mpr hT.le)
    obtain ⟨g⟩ := mx.graphs line slice w compact inside le_rfl hT endTime
    refine ⟨g,(h.localWaves _ _ _ hb hk hs hT valid g).measured h.one h.size h.pressure
      ⟨K₀,hk₀,formula⟩ ?_⟩
    exact fun _ hcap => Observations.ready w line slice compact hl hc mx hu hd inside
      h.room hb hk hs valid hcap
  · intro s a k T hs ha hk hr ht hvalid hstart hbound
    obtain ⟨g⟩ := mx.graphs line slice w compact inside hs ht (hvalid T (right_mem_Icc.mpr ht.le))
    obtain ⟨data⟩ := h.windows s a k T hs ha hk hr ht hvalid hstart hbound g
    let w := data.diagrams mx hl.states initial hs ht ha hk hvalid hbound
    refine w.account (B := q.B) (D := q.p.D) formula hk₀ ?_ ?_ ha hvalid hbound
    · intro t hm wa wk
      have ht0 := add_nonneg hs hm.1
      have reg := hvalid t hm
      obtain ⟨small,patch⟩ := hl.restart hc mx hu hd ht0 reg ((add_le_add wa wk).trans hr)
      exact ⟨small,patch,(hl.profile mx hu hd).regular _ ht0 reg⟩
    have h1 : a ≤ 1 := by linarith only [q.p.half,hr,hk]
    have h2 : k + a^2 ≤ q.p.r := by nlinarith
    unfold Parameters.error
    rw [← mul_assoc]
    exact ⟨mul_nonneg h.scale (by positivity),
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h2 3) h.scale) (by norm_num : (0:ℝ) ≤ 6)).trans h.loss⟩
  · intro s hs close reg b l scale small cap
    let d := h.tracking s hs close reg b l scale small cap
    obtain ⟨ok,patch⟩ := hl.restart_at mx hu hd hs (reg s ⟨le_rfl,by linarith⟩)
      close small cap
    have simple := Observations.simple (q := q) w line slice compact mx hs (reg _ (right_mem_Icc.mpr (by linarith))) inside
    exact (d.input formula hk₀ cap simple ok patch reg (fun t ht x =>
      w.covers (mx.range hl.states initial t (reg t ht).1 x))).nonempty

/-- Theorem 1.1, conditional on local line and Riemann theory and the
remaining geometry and approximation data. No assumption is a Lean axiom. -/
theorem periodic_from_diagrams (gas : G.Regular base) (slice : CylinderSlicing)
    (analysis : ∀ d A H : ℝ, 0 < d → 0 < A → 0 < H → ChartBounds G (closedBall base d) A →
      ∃ (line : LineInput G base) (scheme : Scheme line d A H), LocalInput scheme ∧
        LineBounds line ∧ IsCompact scheme.p.domain ∧
        (∃ K₀ : ℝ, 0 ≤ K₀ ∧ FrontConvergence.LineErrorFormula line.toLineSolver K₀) ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ scheme.p.d₀ → ∀ u, Small base u δ →
          ∀ U R, MaximalFlow line u U R → ∃ w models, Nonempty (Diagrams scheme U w models)) :
    CombinedClaim G base := by
  refine periodic_from_geometry gas ?_
  intro d A H hd hA hH hc
  obtain ⟨line,scheme,localData,lineBounds,compact,⟨K₀,hk₀,formula⟩,build⟩ := analysis d A H hd hA hH hc
  exact ⟨line,scheme,localData, fun δ hp hs u hu U R hu' =>
    (build δ hp hs u hu U R hu').choose_spec.choose_spec.some.toGeometry lineBounds slice compact localData hc hk₀ formula hu' hu hs⟩

end PeriodicEuler
end
end
