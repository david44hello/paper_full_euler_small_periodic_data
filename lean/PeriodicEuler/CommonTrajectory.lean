-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LongTrajectory

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
namespace PeriodicEuler
open Budget

/-! One fixed line solver and one fixed state neighbourhood for every
large threshold. Only the allowed wave caps and the constants in
the cluster estimates may depend on the threshold. -/

variable {G : Gas} {base : State} {F : RiemannSolver} {L : LineInput G base}
  {ch : ThermalChart G base} {u : Profile} {U : Flow} {R : Set ℝ}
  {γ r B δ a k T : ℝ} {p : Prepared L F ch.d ch.A ch.H r B}

namespace Neighbourhood
variable (h : Neighbourhood p γ)

include h in
theorem sphere : closedBall base γ ⊆ p.q.p.domain := by
  rw [p.domain]
  exact closedBall_subset_closedBall h.domain

include h in
theorem inside (hu : Small base u γ) (mx : MaximalFlow L u U R) :
    ∀ t ≥ 0, RegularTime G U t → ∀ x, U t x ∈ p.q.p.domain :=
  fun t _ ht => mx.range p.localData.states
    (fun x => h.sphere (mem_closedBall.mpr (hu.2.1 x))) t ht.1

include h in
theorem profile (hu : Small base u γ) (mx : MaximalFlow L u U R) :
    ProfileData p.q.solver G U p.q.p p.q.B p.q.J p.q.M := by
  have hd := zero_le_one.trans p.q.p.hD
  have initial (x : ℝ) := h.sphere (mem_closedBall.mpr (hu.2.1 x))
  have mem := h.inside hu mx
  have l := p.localData
  refine ⟨?_,fun t ht v => l.solver.onProfile hd v.1 (mem t ht v),?_,
    fun t ht v x => l.solver.lower _ (mem t ht v x),?_,l.one,l.fits,l.sound,l.contact⟩
  · rw [mx.graph.initial]
    exact l.solver.onProfile hd hu.1 initial
  · intro t ht v x _
    exact l.solver.pressure _ (SolverEstimates.traces l.solver.closed v.1 (mem t ht v) x)
      _ (mem t ht v x)
  · rw [mx.graph.initial]
    exact fun x => l.solver.upper _ (initial x)

def cap (p : Prepared L F ch.d ch.A ch.H r B) (γ : ℝ) :=
  min p.q.p.r (γ/(2*p.q.J+1))

theorem positive (hγ : 0 < γ) : 0 < cap p γ :=
  lt_min p.q.p.hr (div_pos hγ (by linarith only [p.localData.one]))

include h in
theorem restart (hu : Small base u γ) (mx : MaximalFlow L u U R)
    {s : ℝ} (hs : 0 ≤ s) (hv : RegularTime G U s)
    (limit : soundMass (p.q.solver.W U) s + p.q.solver.K U s ≤ cap p γ) :
    Small base (U s) L.smallRadius ∧ L.Patched (U s) (fun r => U (s+r)) ∧
      p.q.solver.OnProfile (U s) p.q.B p.q.p.D := by
  let S := (h.profile hu mx).slices
  obtain ⟨hr,hγ⟩ := le_min_iff.mp limit
  have size : VarLe (U s) ((2*p.q.J+1)*(soundMass (p.q.solver.W U) s+p.q.solver.K U s)) :=
    (S.slice s hs hv).size (zero_le_one.trans p.q.p.hD) S.positive S.small hr
      (S.vy s hs hv) (S.py s hs hv)
  have bound := (le_div_iff₀' (by linarith only [p.localData.one] : 0 < 2*p.q.J+1)).mp hγ
  have ht : (2*p.q.J+1)*(soundMass (p.q.solver.W U) s+p.q.solver.K U s) ≤ L.smallRadius :=
    (mul_le_mul_of_nonneg_left (hr.trans (show p.q.p.r ≤ p.q.p.R by
      linarith only [p.q.p.hr,p.q.p.localRadius])) (by linarith only [p.localData.one])).trans
      p.q.localSize
  have zero : Small base (U 0) γ := mx.graph.initial.symm ▸ hu
  have initial (x : ℝ) := p.q.inside (h.sphere (mem_closedBall.mpr (zero.2.1 x)))
  have small : Small base (U s) L.smallRadius := by
    refine ⟨hv.1,fun x => ?_,size.weaken ht⟩
    exact (state_near ch.bounds (mem_closedBall_self ch.hd.le) zero initial hs hv
      (fun x => p.q.inside (h.inside hu mx s hs hv x)) (size.weaken bound) x).trans h.fit
  exact ⟨small,(mx.graph.restart ((mx.domain _).mp hv.1) small le_rfl).2,
    (h.profile hu mx).regular s hs hv⟩

include h in
theorem states (hu : Small base u γ) (mx : MaximalFlow L u U R) :
    Nonempty (StateEstimates G U (F.W U) (F.K U) p.q.p) := by
  have zero : Small base (U 0) γ := mx.graph.initial.symm ▸ hu
  obtain ⟨law,avail⟩ := ch.law _ (zero.mono h.chart)
  apply (congrArg (fun f : RiemannSolver =>
    Nonempty (StateEstimates G U (f.W U) (f.K U) p.q.p)) p.solver).mp
  refine ⟨(h.profile hu mx).slices.stateEstimates law (p.q.inside.trans avail) ?_ (h.inside hu mx)⟩
  rw [p.q.scale]
  exact p.q.cost


include h in
theorem fronts (slice : CylinderSlicing) (hu : Small base u γ) (mx : MaximalFlow L u U R)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (small : a+k ≤ cap p γ) (hT : 0 < T)
    (ctrl : Controlled G U (soundMass (F.W U)) (F.K U) a k T) :
    Nonempty (FrontData U (F.W U) (F.K U) p.q.p.toParameters a k T) := by
  have hctrl : Controlled G U (soundMass (p.q.solver.W U)) (p.q.solver.K U) a k T := by
    rw [p.solver]; exact ctrl
  have valid : ∀ t ∈ Icc 0 T, RegularTime G U (0+t) := by simpa using ctrl.valid
  have bound : ∀ᵐ t : ℝ, t ∈ Icc 0 T →
      WaveBounds (soundMass (p.q.solver.W U)) (p.q.solver.K U) a k (0+t) := by
    simpa using hctrl.bounds
  have hr := small.trans (min_le_left _ _)
  have compact : IsCompact p.q.p.domain := by rw [p.domain]; exact isCompact_closedBall _ _
  have initial (x : ℝ) := h.sphere (mem_closedBall.mpr (hu.2.1 x))
  obtain ⟨g⟩ := mx.graphs h.bounds slice h.working compact (h.inside hu mx) le_rfl hT
    (valid T (right_mem_Icc.mpr hT.le))
  obtain ⟨obs⟩ := h.diagrams u hu U R mx
  obtain ⟨d⟩ := obs.windows 0 a k T le_rfl ha hk hr hT valid hctrl.start bound g
  let data := d.diagrams mx p.localData.states initial le_rfl hT ha hk valid bound
  apply (congrArg (fun M : RiemannSolver =>
    Nonempty (FrontData U (M.W U) (M.K U) p.q.p.toParameters a k T)) p.solver).mp
  have h1 : a ≤ 1 := by linarith only [p.q.p.half,hr,hk]
  have h2 : k+a^2 ≤ p.q.p.r := by nlinarith
  have cost : 0 ≤ sourceFactor p.q.p.X p.q.p.Y * p.q.p.error a k ∧
      6 * (sourceFactor p.q.p.X p.q.p.Y * p.q.p.error a k) ≤ 1 := by
    unfold Parameters.error
    rw [← mul_assoc]
    exact ⟨mul_nonneg h.sign (by positivity),
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h2 3) h.sign) (by norm_num : (0:ℝ) ≤ 6)).trans h.loss⟩
  have built := data.account (B := p.q.B) (D := p.q.p.D) h.error.law h.error.nonneg
    (fun s hs wa wk => h.restart hu mx (add_nonneg le_rfl hs.1) (valid s hs)
      ((add_le_add wa wk).trans small)) cost ha valid bound
  simpa only [shift_zero] using built

include h in
theorem segment (slice : CylinderSlicing) (mx : MaximalFlow L u U R)
    (inside : ∀ x, dist (u x) base ≤ γ) (close : ∀ x, dist (u x) base ≤ δ)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (small : a+k ≤ cap p γ) (hT : 0 < T)
    (ctrl : Controlled G U (soundMass (F.W U)) (F.K U) a k T) :
    Nonempty (Segment G U (F.W U) (F.K U) p.q.p.toParameters (2*δ) a k T) := by
  have hu := p.initialAt mx h.sphere inside
    ((add_le_add ctrl.start.1 ctrl.start.2).trans small)
  obtain ⟨state⟩ := h.states hu mx
  obtain ⟨f⟩ := h.fronts slice hu mx ha hk small hT ctrl
  have valid : ∀ t ∈ Icc 0 T, RegularTime G U (0+t) := by simpa using ctrl.valid
  have bound : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (0+t) := by
    simpa using ctrl.bounds
  obtain ⟨th⟩ := p.thermal ch.bounds state hT ctrl.valid (by rw [mx.graph.initial]; exact close)
  have osc : VarLe (U 0) (state.J * γ) := by
    rw [mx.graph.initial]
    exact hu.2.2.weaken (le_mul_of_one_le_left hu.2.2.1 state.Jpos)
  have f' : FrontData (shift U 0) (shift (F.W U) 0) (shift (F.K U) 0) p.q.p.toParameters a k T := by
    simpa only [shift_zero] using f
  have seg : Nonempty (Segment G U (F.W U) (F.K U) p.q.p.toParameters γ a k T) := by
    simpa only [shift_zero] using state.segment (p.bounds ch.bounds) le_rfl hT.le valid
      ctrl.start bound osc f'
  obtain ⟨d⟩ := seg
  exact ⟨d.toFrontData,th,d.initialJump,d.contactJump⟩


end Neighbourhood

/-- The state neighbourhood is fixed before B. The datum may be
measured with any upper bound δ on its distance from the base. -/
def ClusterOn (L : LineInput G base) (F : RiemannSolver) (γ B : ℝ) : Prop :=
  ∃ C C' η : ℝ, 0 < C ∧ 0 < C' ∧ 0 < η ∧
    ∀ a k δ, 0 ≤ a → 0 ≤ k → a+k ≤ η →
    ∀ u : Profile, (∀ x, dist (u x) base ≤ γ) → (∀ x, dist (u x) base ≤ δ) → ∀ U R, MaximalFlow L u U R →
      (∀ T > 0, Controlled G U (soundMass (F.W U)) (F.K U) a k T →
        ClusterEstimates U (F.W U) B C C' a k δ (Icc 0 T) (Ico 0 T)) ∧
      ((∀ T ≥ 0, Controlled G U (soundMass (F.W U)) (F.K U) a k T) →
        ClusterEstimates U (F.W U) B C C' a k δ (Ici 0) (Ici 0))

theorem Neighbourhood.clusters (h : Neighbourhood p γ) (slice : CylinderSlicing)
    (hγ : 0 < γ) : ClusterOn L F γ B := by
  let q := p.q.p.toParameters
  have hC := q.clusterConstant_pos
  have hD := zero_lt_one.trans_le q.hD
  refine ⟨q.clusterConstant,q.clusterConstant * (4*q.D),Neighbourhood.cap p γ,
    hC,by positivity,Neighbourhood.positive hγ,?_⟩
  intro a k δ ha hk small u inside close U R mx
  have step {T : ℝ} := h.segment (T := T) slice mx inside close ha hk small
  rw [← p.threshold]
  constructor
  · intro T hT ht
    obtain ⟨seg⟩ := step hT ht
    exact ClusterEstimates.of_control (seg.control ha hT.le ht) (seg.sharpSum hT ht)
      (fun _ h => by rw [stoppedMean,min_eq_left h.2]) ha hk
  · intro ctrl
    have seg : SegmentFamily G U (F.W U) (F.K U) q (2*δ) a k :=
      fun T hT => step hT (ctrl T hT.le)
    exact ClusterEstimates.of_control (seg.control ha ctrl) (seg.sharpSum ctrl)
      (fun _ _ => rfl) ha hk


/-- The cluster theorem, its summability corollary and the global
existence and decay statements on one local line theory. The physical
construction and the two background inputs remain hypotheses. -/
theorem periodic_common_trajectory (gas : G.Regular base) (line : LineTheory G base)
    (slice : CylinderSlicing) (finite : FiniteConstruction gas line) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ gas.solver.frozenBox.radius ∧
      ∃ γ > (0:ℝ), ∃ B₀ ≥ (1:ℝ),
      (∀ B ≥ B₀, ClusterOn (line.solver r hr) gas.solver.F γ B) ∧
      ∃ d C E : ℝ, 0 < d ∧ d ≤ γ ∧ 0 < C ∧ 0 < E ∧
        ∀ δ ≤ d, ∀ u : Profile, Small base u δ →
          ∃ U : Flow, MaximalFlow (line.solver r hr) u U (Ici 0) ∧
            AsymptoticsOn gas.solver u U r C E δ := by
  obtain ⟨ch⟩ := gas.thermal_chart
  obtain ⟨r,hr,inside,γ,hγ,B₀,hB₀,family⟩ := finite.prepare_all slice (H := ch.H) ch.hd ch.bounds
  refine ⟨r,hr,inside,γ,hγ,B₀,hB₀,?_,?_⟩
  · intro B hB
    obtain ⟨p,⟨h⟩⟩ := family B hB
    exact h.clusters slice hγ
  obtain ⟨p,_⟩ := family B₀ le_rfl
  obtain ⟨d,C,E,hd,le,hc,he,build⟩ := Prepared.positive_data (m := gas.solver)
    (ch := ch) p inside
  refine ⟨min d γ,C,E,lt_min hd hγ,min_le_right _ _,hc,he,?_⟩
  intro δ hmin u hu
  have hδ := hmin.trans (min_le_left d γ)
  obtain ⟨U,R,mx⟩ := (line.solver r hr).maximal hu (hδ.trans le)
  have result : AsymptoticsOn gas.solver u U r C E δ := by
    rcases hu.2.2.1.eq_or_lt with h | h
    · subst δ
      have chart := p.bounds ch.bounds
      rw [p.domain] at chart
      exact AsymptoticsOn.zero hd hc he.le chart hr.le hu
        (fun ε hp ht => build ε hp ht u (hu.mono hp.le) U R mx)
    exact build δ h hδ u hu U R mx
  have domain : R = Ici 0 := Set.ext fun t => ⟨mx.graph.nonneg,
    fun ht => (mx.domain _).mp (result.global.1.2 t ht).1⟩
  exact ⟨U,domain ▸ mx,result⟩

end PeriodicEuler
end
end
