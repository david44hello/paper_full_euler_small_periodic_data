-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Theorem

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
namespace PeriodicEuler
open Budget

/-- A fixed chart for the conserved mean. -/
structure ThermalChart (G : Gas) (base : State) where
  d : ℝ
  A : ℝ
  H : ℝ
  hd : 0 < d
  hH : 0 < H
  bounds : ChartBounds G (closedBall base d) A
  law : ∀ u, Small base u d → ∃ law : EntropyLaw G (conservedMean G u) H,
    closedBall base d ⊆ law.domain

variable {G : Gas} {base : State} {F : RiemannSolver}
  {L : LineInput G base} {u : Profile} {U : Flow} {R : Set ℝ}
  {d A H r B δ a k T : ℝ}

theorem Gas.Regular.thermal_chart (gas : G.Regular base) : Nonempty (ThermalChart G base) := by
  obtain ⟨d,hd,A,H,hc,hH,law⟩ := gas.exists_entropyLaw_of_small
  exact ⟨d,A,H,hd,hH,hc,law⟩

namespace Prepared

theorem bounds (p : Prepared L F d A H r B) (hc : ChartBounds G (closedBall base d) A) :
    ChartBounds G p.q.p.domain p.q.p.chart := by
  rw [p.q.scale]
  exact ⟨hc.positive,fun _ hx _ hy => hc.forward _ (p.q.inside hx) _ (p.q.inside hy),
    fun _ hx _ hy => hc.backward _ (p.q.inside hx) _ (p.q.inside hy)⟩

theorem construct (p : Prepared L F d A H r B)
    (law : ∀ u, Small base u d → ∃ law : EntropyLaw G (conservedMean G u) H,
      closedBall base d ⊆ law.domain)
    (hd : 0 < δ) (le : δ ≤ p.q.p.d₀) (hu : Small base u δ) (mx : MaximalFlow L u U R) :
    Nonempty (Construction G base p.q.p δ u U (F.W U) (F.K U)) := by
  have h := p.adequate δ hd le u hu U R mx
  have init := h.profile.init (base := base) (δ := δ)
    (by rw [mx.graph.initial]; exact hu) le
  let data := h.tracking.representation mx init
  obtain ⟨l,hl⟩ := law u (hu.mono (le.trans p.q.small))
  have inside (x : ℝ) := p.q.initial (mem_closedBall.mpr ((hu.2.1 x).trans le))
  apply (congrArg (fun M : RiemannSolver =>
    Nonempty (Construction G base p.q.p δ u U (M.W U) (M.K U))) p.solver).mp
  refine ⟨data.construction inside l (p.q.inside.trans hl) ?_⟩
  rw [p.q.scale]
  exact p.q.cost

/-- Small caps give the initial variation needed for the restart
algorithm even when δ bounds just the uniform distance to the base. -/
def cap (p : Prepared L F d A H r B) :=
  min p.q.p.r (p.q.p.d₀ / (2*p.q.J+1))

theorem cap_pos (p : Prepared L F d A H r B) : 0 < p.cap :=
  lt_min p.q.p.hr (div_pos p.q.p.initial (by linarith [p.localData.one]))

theorem initialAt {γ : ℝ} (p : Prepared L F d A H r B) (mx : MaximalFlow L u U R)
    (sphere : closedBall base γ ⊆ p.q.p.domain) (h : ∀ x, dist (u x) base ≤ γ)
    (small : soundMass (F.W U) 0 + F.K U 0 ≤ min p.q.p.r (γ / (2*p.q.J+1))) :
    Small base u γ := by
  have hu := (mx.domain _).mpr mx.graph.zero_mem
  have mem (x : ℝ) : U 0 x ∈ p.q.p.domain := by
    rw [mx.graph.initial]
    exact sphere (mem_closedBall.mpr (h x))
  have hl := p.localData
  have m := hl.solver.onProfile (zero_le_one.trans p.q.p.hD) hu mem
  have hj : p.q.solver.PressureJumps (U 0) p.q.J :=
    fun x _ => hl.solver.pressure _ (SolverEstimates.traces hl.solver.closed hu mem x) _ (mem x)
  obtain ⟨hv,hp⟩ := m.acoustic_varLe hl.one (fun x => hl.solver.lower _ (mem x)) hj
  have cap₀ : soundMass (p.q.solver.W U) 0 + p.q.solver.K U 0 ≤ min p.q.p.r (γ / (2*p.q.J+1)) :=
    (congrArg (fun M : RiemannSolver => soundMass (M.W U) 0 + M.K U 0) p.solver).le.trans small
  rw [soundMass,m.W_eq,m.K_eq] at cap₀
  obtain ⟨hr,hs⟩ := le_min_iff.mp cap₀
  have hs' := (le_div_iff₀' (by linarith [hl.one] : 0 < 2*p.q.J+1)).mp hs
  have le : p.q.p.r ≤ p.q.p.R := by linarith [p.q.p.localRadius,p.q.p.hr]
  have tv := (MeasuredSlice.ofRiemann m).size (zero_le_one.trans p.q.p.hD)
    (zero_le_one.trans hl.one) p.q.cubic (hr.trans le) hv hp
  rw [← mx.graph.initial] at h ⊢
  exact ⟨hu,h,tv.weaken hs'⟩

theorem initial (p : Prepared L F d A H r B) (mx : MaximalFlow L u U R)
    (h : ∀ x, dist (u x) base ≤ p.q.p.d₀)
    (small : soundMass (F.W U) 0 + F.K U 0 ≤ p.cap) :
    Small base u p.q.p.d₀ :=
  p.initialAt mx p.q.initial h small

/-- The oscillation on the initial slice costs twice the distance
from the base. This does not use an initial variation bound by δ. -/
theorem thermal (p : Prepared L F d A H r B)
    (hc : ChartBounds G (closedBall base d) A)
    (e : StateEstimates G U (F.W U) (F.K U) p.q.p) (hT : 0 < T)
    (valid : ∀ t ∈ Icc 0 T, RegularTime G U t)
    (close : ∀ x, dist (U 0 x) base ≤ δ) :
    Nonempty (Thermal G U T (2*δ) p.q.p.D) := by
  have mem (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :=
    e.available (e.domain _ ht.1 (valid t ht) x)
  refine ⟨e.H,p.q.p.chart * e.J,e.law,e.cost,?_,fun _ ht x _ => mem _ ht x,?_⟩
  · intro t ht
    have v := valid t ht
    refine ⟨(components v.2.2.1 (right_mem_Icc.mpr ht.1)).1,
      conserved_mean ht.1 v.2.2.1 v.2.2.2,?_⟩
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    exact ((v.2.2.1 entropy (by simp)).2 _ (right_mem_Icc.mpr ht.1)).congr_fun
      (fun x _ => (e.law.represents _ (mem t ht x)).symm) measurableSet_Icc
  intro x _ y _
  have hv := valid 0 (left_mem_Icc.mpr hT.le)
  have bnd := p.bounds hc
  have dist' := (dist_triangle_right (U 0 x) (U 0 y) base).trans (add_le_add (close x) (close y))
  rw [mul_assoc,two_mul]
  exact (bnd.forward _ (e.domain 0 le_rfl hv x) _ (e.domain 0 le_rfl hv y)).trans
    (mul_le_mul_of_nonneg_left (dist'.trans (le_mul_of_one_le_left
      (dist_nonneg.trans dist') e.Jpos)) bnd.positive.le)

variable {t : ThermalChart G base}

theorem segment (p : Prepared L F t.d t.A t.H r B)
    (mx : MaximalFlow L u U R) (close : ∀ x, dist (u x) base ≤ δ)
    (le : δ ≤ p.q.p.d₀) (ha : 0 ≤ a) (hk : 0 ≤ k) (small : a+k ≤ p.cap) (hT : 0 < T)
    (ctrl : Controlled G U (soundMass (F.W U)) (F.K U) a k T) :
    Nonempty (Segment G U (F.W U) (F.K U) p.q.p.toParameters (2*δ) a k T) := by
  have hu := p.initial mx (fun x => (close x).trans le)
    ((add_le_add ctrl.start.1 ctrl.start.2).trans small)
  obtain ⟨h⟩ := p.construct t.law p.q.p.initial le_rfl hu mx
  have hr := small.trans (min_le_left _ _)
  have valid : ∀ t ∈ Icc 0 T, RegularTime G U (0+t) := by simpa using ctrl.valid
  have bound : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds (soundMass (F.W U)) (F.K U) a k (0+t) := by
    simpa using ctrl.bounds
  obtain ⟨f⟩ := h.fronts 0 a k T le_rfl ha hk hr hT valid ctrl.start bound
  obtain ⟨th⟩ := p.thermal t.bounds h.states hT ctrl.valid (by rw [mx.graph.initial]; exact close)
  have osc : VarLe (U 0) (h.states.J * p.q.p.d₀) := by
    rw [mx.graph.initial]
    exact hu.2.2.weaken (le_mul_of_one_le_left p.q.p.initial.le h.states.Jpos)
  have seg : Nonempty (Segment G U (F.W U) (F.K U) p.q.p.toParameters p.q.p.d₀ a k T) := by
    simpa only [shift_zero] using h.states.segment (p.bounds t.bounds) le_rfl hT.le valid
      ctrl.start bound osc f
  obtain ⟨d⟩ := seg
  exact ⟨d.toFrontData,th,d.initialJump,d.contactJump⟩

end Prepared
end PeriodicEuler
end
end
