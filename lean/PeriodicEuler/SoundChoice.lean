-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Inputs
public import PeriodicEuler.DriverScale
public import PeriodicEuler.SubflightLaws
public import PeriodicEuler.LiveTransit

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
namespace PeriodicEuler

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}

/-- Increase the physical coefficient and restrict the state radius, keeping
the event solver, residual speed and speed gap. Recompute the stopping
constant and mass threshold after both choices. -/
def Cycle.Scale.resize (p : Cycle.Scale m) (bound : ℝ) {r : ℝ} (hr : 0 < r) :
    Cycle.Scale m :=
  let C := max p.C bound
  let H := max p.H (max C (max (4*C^2)
    (max (p.B.K * MixedLoad.coeff C) (m.J * (8*C)))))
  have least : 1 ≤ H := p.small.one.trans (le_max_left _ _)
  have pos := zero_lt_one.trans_le least
  let R := min p.R r
  have hR : 0 < R := lt_min p.room.1 hr
  let Δ := min p.Δ (min (1/(128*H^2)) (R/8/H))
  have hd : 0 < Δ := lt_min p.mass (lt_min (by positivity) (by positivity))
  have sub : Δ ≤ 1/(128*H^2) := (min_le_right _ _).trans (min_le_left _ _)
  have size : Δ ≤ R/8/H := (min_le_right _ _).trans (min_le_right _ _)
  {
    D := p.D
    B := p.B
    γ := p.γ
    c := p.c
    C := C
    H := H
    R := R
    Δ := Δ
    gap := p.gap
    floor := p.floor
    excess := p.excess
    physical := p.physical.trans (le_max_left _ _)
    relative := p.relative.trans (le_max_left _ _)
    room := ⟨hR, (min_le_left _ _).trans p.room.2⟩
    mass := hd
    small := ⟨least, hd.le, (min_le_left _ _).trans p.small.le_one,
      (le_div_iff₀' (by positivity)).mp sub⟩
    state := (le_div_iff₀' pos).mp size
    speed := by unfold H; simp [le_max_iff]
    jumps := by unfold H; simp [le_max_iff]
    birth := p.birth.trans (le_max_left _ _)
    transport := by unfold H; simp [le_max_iff]
    crossing := by unfold H; simp [le_max_iff]
    rigid := p.rigid.trans (le_max_left _ _)
  }

/-- The same coefficient must be available in the physical log, the
measured pressure comparison, and the comparison with the line fans. -/
structure SoundChoice (m : GasSolver G base) {L : Localize.LineSolver G base}
    (fans : LineModels L) where
  scale : Cycle.Scale m
  chart : Width.PhysicalChart G base
  size : m.frozenBox.measured.fits scale.C
  pressure : m.frozenBox.chart.room scale.C
  readout : FanReadout.bound m.frozenBox fans.cone fans.height scale.c ≤ scale.C
  ceiling : chart.cMax ≤ scale.C
  region : scale.R ≤ min (min fans.radius m.frozenBox.radius) (chart.subflightBox m).radius

namespace SoundChoice

variable {L : Localize.LineSolver G base} {fans : LineModels L}

/-- Start with any physical scale and width chart. The common region is
chosen before selecting the mesh or any particular strip. -/
def enlarge (fans : LineModels L) (p : Cycle.Scale m) (a : Width.PhysicalChart G base) :
    SoundChoice m fans :=
  let e := m.frozenBox.measured
  let f := m.frozenBox.chart
  let M := max (max e.D (max e.M e.slope)) (max e.J (max f.K f.D))
  let B := FanReadout.bound m.frozenBox fans.cone fans.height p.c
  let N := max M (max B a.cMax)
  let s := p.resize (max N (p.c+m.J+1)) (lt_min (fans.standard.radius_pos m.frozenBox)
    (a.subflightBox m).positive)
  have room : N ≤ s.C := (le_max_left _ _).trans (le_max_right _ _)
  have h : (e.fits s.C ∧ f.room s.C) ∧ B ≤ s.C ∧ a.cMax ≤ s.C := by
    simpa only [N, M, max_le_iff, MeasuredBox.fits, PressureLaw.room] using room
  ⟨s, a, h.1.1, h.1.2, h.2.1, h.2.2, min_le_right _ _⟩

def choose (m : GasSolver G base) (fans : LineModels L) : SoundChoice m fans :=
  enlarge fans (Cycle.scale_exists m).some
    (m.estimates.regular base (mem_closedBall_self m.positive.le)).exists_sqrtChart.some

theorem choose_margin (m : GasSolver G base) (fans : LineModels L) :
    (choose m fans).scale.c + m.J < (choose m fans).scale.C :=
  (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))

variable (s : SoundChoice m fans)

theorem one : 1 ≤ s.scale.C :=
  (FanReadout.one_le_bound m.frozenBox fans.cone fans.height s.scale.c).trans s.readout

/-- The variation multiplier in the physical grid is one. The two
coefficients of the width estimate are independent of amplitude and mesh. -/
def flight {A ε : ℝ} (ha : A ∈ Icc (0 : ℝ) 1) (he : 0 ≤ ε) : Width.FlightBounds :=
  s.chart.flightBounds ((s.chart.subflightBox m).constant |s.scale.c|) ha he zero_le_one

/-- The upper coefficient is shared by the flight estimate, the
comparison at the terminal cut, and the signed sample at the initial cut. -/
def coeff : Sound.Coefficients :=
  let f := s.flight (left_mem_Icc.mpr zero_le_one) le_rfl
  {
    L := s.scale.C
    solver := s.scale.C
    c := f.c
    C := max f.C (max (3 * (s.scale.C + s.scale.C^3) * (OneStep.coarse s.scale.C)^2 / 8)
      (2*m.L*m.K^2 + 4))
    rate := 2 * ((Width.LiveTransit.copies s.scale.C : ℝ) * 2) / s.chart.cMin
    W := Real.sqrt (s.chart.cMax / s.chart.cMin)
    one := s.one
    lower := f.c_pos
    upper := f.c_le.trans (le_max_left _ _)
    crossing := div_nonneg (by positivity) s.chart.min_pos.le
    weight := Real.sqrt_pos.mpr (div_pos s.chart.max_pos s.chart.min_pos)
  }

/-- The two parts pay for the physical prefix and the coarse restart estimate. -/
def c₁ : ℝ := max (64 * s.scale.C^2) ((OneStep.coarse s.scale.C)^2)

def ampl : ℝ := s.coeff.bound

theorem constants : PrefixLink.Constants s.scale.D.p.L (2*s.scale.D.p.d) s.scale.C s.c₁ :=
  ⟨s.scale.D.p.scale, s.scale.physical, le_max_left _ _⟩

theorem coarse : (OneStep.coarse s.scale.C)^2 ≤ s.c₁ := le_max_right _ _

theorem c₁ge : 1 ≤ s.c₁ := s.one.trans s.constants.le

theorem pos : 0 < s.ampl := s.coeff.bound_pos

def ρ : ℝ :=
  min s.coeff.radius (min s.scale.Δ (min s.chart.δ (1 / (132 * s.c₁))))

theorem radius : 0 < s.ρ := by
  have hp := zero_lt_one.trans_le s.c₁ge
  exact lt_min s.coeff.radius_pos (lt_min s.scale.mass (lt_min s.chart.small_pos (by positivity)))

/-- The cap used by the local waves fits both the physical ledger
and the translations in the square root chart. -/
theorem caps {b k : ℝ} (hb : 0 < b) (hk : 0 ≤ k)
    (h : 2*b + (2*k + b^2) ≤ s.ρ) :
    OneStep.Scale b k s.c₁ ∧ 2*b + (2*k + b^2) ≤ s.scale.Δ ∧
      2*b ∈ Icc (0 : ℝ) 1 ∧ 2*b ≤ s.chart.δ := by
  have ha : 2*b ≤ 2*b + (2*k + b^2) := le_add_of_nonneg_right (by positivity)
  have hbk : b+k ≤ 2*b + (2*k + b^2) := by linarith only [hb,hk,sq_nonneg b]
  obtain ⟨_,hd,hr,hs⟩ := (show 2*b + (2*k + b^2) ≤ s.coeff.radius ∧
      2*b + (2*k + b^2) ≤ s.scale.Δ ∧ 2*b + (2*k + b^2) ≤ s.chart.δ ∧
      2*b + (2*k + b^2) ≤ 1 / (132 * s.c₁) by simpa only [ρ, le_min_iff] using h)
  have hp := zero_lt_one.trans_le s.c₁ge
  exact ⟨⟨hb,hk,s.c₁ge,(le_div_iff₀' (by positivity)).mp (hbk.trans hs)⟩,hd,
    ⟨by positivity,ha.trans (hd.trans s.scale.small.le_one)⟩,ha.trans hr⟩

/-- The two endpoint comparisons in `Sound.Sequence` and `Sound.Frame.Start`. -/
theorem terminal :
    3 * (s.scale.C + s.scale.C^3) * (OneStep.coarse s.scale.C)^2 ≤ 8 * s.coeff.C :=
  (div_le_iff₀' (by norm_num : (0 : ℝ) < 8)).mp
    ((le_max_left _ _).trans (le_max_right _ _))

theorem initial {u : Profile} (plan : Sampling.Plan m.F u)
    (hp : plan.coeff = 2*m.L*m.K^2)
    (hm : (m.F.measurements u).1.total + (m.F.measurements u).2 ≤ 1) :
    StripSampling.coeff plan ≤ s.coeff.C := by
  apply (StripSampling.coeff_le plan hm).trans
  rw [hp,mul_one]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- These inequalities supply the two slope fields of `Sound.Frame`
for any amplitude and tolerance, on the same physical grid. -/
theorem slopes {A ε : ℝ} (ha : A ∈ Icc (0 : ℝ) 1) (he : 0 ≤ ε) :
    s.coeff.c ≤ (s.flight ha he).c ∧ (s.flight ha he).C ≤ s.coeff.C :=
  ⟨le_rfl, le_max_left _ _⟩

/-- At the speed floor supplied by the chart the transit budget
of a sound frame is exactly the one in the tracking model. -/
theorem budget {b k : ℝ} {f : Width.FlightBounds} (p : Width.LiveTransit.Period f)
    (solver : p.C = s.scale.C) (contact : p.K = 2*k + b^2) :
    2 * ((Width.LiveTransit.copies p.C : ℝ) * 2) / s.chart.cMin * (p.K + (2*b)^2) ≤
      s.coeff.rate * Sound.runScale b k := by
  rw [solver, contact]
  exact le_rfl

/-- The width weight on the physical chart, in either orientation. -/
def weight (z : State) : ℝ := Real.sqrt (s.chart.cMax / G.soundSpeed z)

theorem weight_bounds {z : State} (hz : z ∈ closedBall base s.chart.δ) :
    1 ≤ s.weight z ∧ s.weight z ≤ s.coeff.W := by
  obtain ⟨hl,hu⟩ := s.chart.speed_mem hz
  have hp := s.chart.min_pos.trans_le hl
  refine ⟨?_,Real.sqrt_le_sqrt (div_le_div_of_nonneg_left s.chart.max_pos.le
    s.chart.min_pos hl)⟩
  simpa only [weight, Real.sqrt_one] using Real.sqrt_le_sqrt ((one_le_div hp).mpr hu)

/-- Apply the frozen inverse-speed estimate to the square of the weight.
The lower bound one lets us remove the other factor in the difference
of squares. This gives the Lipschitz field of `Sound.Sequence`. -/
theorem weight_lip {r : ℝ} (hf : r ≤ m.frozenBox.radius) (ha : r ≤ s.chart.δ) :
    ∀ x ∈ closedBall base r, ∀ y ∈ closedBall base r,
      |s.weight x - s.weight y| ≤ s.chart.cMax * m.frozenBox.K * dist x y := by
  have sub := closedBall_subset_closedBall (x := base) hf
  have state := closedBall_subset_closedBall (x := base) ha
  have square (z : State) (hz : z ∈ closedBall base r) :
      s.weight z ^ 2 = s.chart.cMax * (m.F.speed z)⁻¹ := by
    have hp := s.chart.min_pos.trans_le (s.chart.speed_mem (state hz)).1
    rw [m.speed z (m.frozenBox.subset (sub hz)), weight,
      Real.sq_sqrt (div_nonneg s.chart.max_pos.le hp.le), div_eq_mul_inv]
  intro x hx y hy
  have lo : 1 ≤ s.weight x + s.weight y :=
    (s.weight_bounds (state hx)).1.trans
      (le_add_of_nonneg_right (zero_le_one.trans (s.weight_bounds (state hy)).1))
  calc
    _ ≤ |s.weight x - s.weight y| * (s.weight x + s.weight y) :=
      le_mul_of_one_le_right (abs_nonneg _) lo
    _ = |s.weight x ^ 2 - s.weight y ^ 2| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (zero_le_one.trans lo), mul_comm]
    _ ≤ _ := by
      rw [square x hx, square y hy, ← mul_sub, abs_mul, abs_of_pos s.chart.max_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (m.frozenBox.lip x (sub hx) y (sub hy)) s.chart.max_pos.le

/-- Transport both measured bounds across the solver, domain and speed
identifications. The working box is the frozen box even if the domain
of the line solver has been shrunk. -/
theorem working {F : RiemannSolver} {Ω : Set State} {r c : ℝ}
    (hr : r ≤ m.frozenBox.radius) (eq : F = m.F) (dom : Ω = closedBall base r) (hc : c = m.c) :
    (m.working hr eq dom hc).box.fits s.scale.C ∧
      (m.working hr eq dom hc).pressure.room s.scale.C := by
  subst F Ω c
  exact ⟨s.size,s.pressure⟩

variable {line : LineInput G base} {r d A H : ℝ}

/-- The scale in the physical log and the two comparisons for the
restart drawing use the same `C` as the sound prefixes. -/
theorem restart (q : Scheme line d A H) (hr : r ≤ m.frozenBox.radius)
    (eq : q.solver = m.F) (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c)
    (h₁ : q.p.c₁ = s.c₁) :
    PrefixLink.Constants s.scale.D.p.L (2*s.scale.D.p.d) s.scale.C q.p.c₁ ∧
      (OneStep.coarse s.scale.C)^2 ≤ q.p.c₁ ∧
      (m.working hr eq dom hc).box.fits s.scale.C ∧
      (m.working hr eq dom hc).pressure.room s.scale.C := by
  rw [h₁]
  exact ⟨s.constants,s.coarse,s.working hr eq dom hc⟩

/-- With the coefficient fixed to `s.coeff`, these are the five proofs
in the numerical part of `Observations`. The outer cap may be smaller. -/
theorem numeric (q : Scheme line d A H) (hr : r ≤ m.frozenBox.radius)
    (eq : q.solver = m.F) (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c)
    (hamp : q.p.M = s.ampl) (hρ : q.p.ρ ≤ s.ρ) :
    s.coeff.bound ≤ q.p.M ∧ q.p.ρ ≤ s.coeff.radius ∧ 1 ≤ s.coeff.L ∧
      (m.working hr eq dom hc).box.fits s.coeff.L ∧
      (m.working hr eq dom hc).pressure.room s.coeff.L :=
  ⟨hamp.ge,hρ.trans (min_le_left _ _),s.one,s.working hr eq dom hc⟩

/-- Use `s.c₁`, `s.ampl` and `s.ρ` in the strip constants. Only the
three geometric fields of the observations remain to be supplied. -/
def observations {models : LineModels line.toLineSolver} (s : SoundChoice m models)
    {q : Scheme line d A H} {U : Flow} (hr : r ≤ m.frozenBox.radius)
    (eq : q.solver = m.F) (dom : q.p.domain = closedBall base r) (hc : q.p.c = m.c)
    (hamp : q.p.M = s.ampl) (hρ : q.p.ρ ≤ s.ρ)
    (tracking : Sound.Draw q U (m.working hr eq dom hc) models)
    (localWaves : ∀ b l T : ℝ, 0 < b → 0 ≤ l → 2*b + (2*l + b^2) ≤ q.p.ρ → 0 < T →
      (∀ t ∈ Icc 0 T, RegularTime G U t) → ∀ g, Sound.Pairs s.coeff tracking b l T g)
    (windows : ∀ t a k T : ℝ, 0 ≤ t → 0 ≤ a → 0 ≤ k → a + k ≤ q.p.r → 0 < T →
      (∀ x ∈ Icc 0 T, RegularTime G U (t+x)) →
      WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k t →
      (∀ᵐ x : ℝ, x ∈ Icc 0 T → WaveBounds (soundMass (q.solver.W U)) (q.solver.K U) a k (t+x)) →
      ∀ g, Nonempty (WindowInput line.toLineSolver models q.solver U q.p.domain
        q.p.toParameters t a k T (m.working hr eq dom hc) g)) :
    Observations q U (m.working hr eq dom hc) models := by
  obtain ⟨large,radius,one,size,pressure⟩ := s.numeric q hr eq dom hc hamp hρ
  exact ⟨s.coeff,large,radius,one,size,pressure,tracking,localWaves,windows⟩

end SoundChoice
end PeriodicEuler
end
end
