-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleCriterion
public import PeriodicEuler.SoundChoice

@[expose] public section
noncomputable section
open Filter Metric Set
namespace PeriodicEuler
namespace Cycle

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base}
  {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ}
  {s : List LaunchSpeeds.Front} {α κ γ θ : ℝ}

namespace Scale

variable (p : Scale m)

/-- Pay for the spatial average in Lemma 2.5 without changing the physical
coefficient, the two boxes, the speed gap or the state radius. -/
def boost : Scale m :=
  let H := max p.H ((p.c + 2) * max m.J m.K)
  let Δ := min p.Δ (min (1 / (128 * H^2)) (p.R / 8 / H))
  have le : p.H ≤ H := le_max_left _ _
  have one := p.small.one.trans le
  have pos := zero_lt_one.trans_le one
  have hr := p.room.1
  have hd : 0 < Δ := lt_min p.mass (lt_min (by positivity) (by positivity))
  have sub : Δ ≤ 1 / (128 * H^2) := (min_le_right _ _).trans (min_le_left _ _)
  have size : Δ ≤ p.R / 8 / H := (min_le_right _ _).trans (min_le_right _ _)
  { p with
    H := H
    Δ := Δ
    mass := hd
    small := ⟨one, hd.le, (min_le_left _ _).trans p.small.le_one,
      (le_div_iff₀' (by positivity)).mp sub⟩
    state := (le_div_iff₀' pos).mp size
    speed := p.speed.trans le
    jumps := p.jumps.trans le
    birth := p.birth.trans le
    transport := p.transport.trans le
    crossing := p.crossing.trans le
    rigid := p.rigid.trans le }

theorem boost_cost : (p.c + 2) * max m.J m.K ≤ p.boost.H := le_max_right _ _

theorem le_boost_H : p.H ≤ p.boost.H := le_max_left _ _

theorem boost_Δ_le : p.boost.Δ ≤ p.Δ := min_le_left _ _

theorem upper : m.J ≤ p.c := (le_add_of_nonneg_right p.gap.le).trans p.excess

/-- The one-step gain coefficient γ is independent of the speed gap p.γ.
The two restrictions on the combined cap give the one-step and prefix bounds. -/
theorem caps (ha : 0 < α) (hk : 0 ≤ κ) (gain : 64 * p.C^2 ≤ γ)
    (h : 2*α + (2*κ + α^2) ≤ min p.Δ (1 / (132 * γ))) :
    OneStep.Scale α κ γ ∧ 2*α + (2*κ + α^2) ≤ p.Δ := by
  have num : PrefixLink.Constants p.D.p.L (2*p.D.p.d) p.C γ :=
    ⟨p.D.p.scale,p.physical,gain⟩
  have one := num.one.trans num.le
  have pos := zero_lt_one.trans_le one
  have sub : α + κ ≤ 2*α + (2*κ + α^2) := by linarith only [ha,hk,sq_nonneg α]
  exact ⟨⟨ha,hk,one,(le_div_iff₀' (by positivity)).mp
    (sub.trans (le_min_iff.mp h).2)⟩,(le_min_iff.mp h).1⟩

/-- For a gain at most H², the factor two in the combined cap already
covers the difference between 132 in OneStep and 128 in Smallness. -/
theorem caps_of_size (ha : 0 < α) (hk : 0 ≤ κ)
    (gain : 64 * p.C^2 ≤ γ) (bound : γ ≤ p.H^2)
    (size : 2*α + (2*κ + α^2) ≤ p.Δ) :
    OneStep.Scale α κ γ ∧ 2*α + (2*κ + α^2) ≤ p.Δ := by
  have num : PrefixLink.Constants p.D.p.L (2*p.D.p.d) p.C γ :=
    ⟨p.D.p.scale,p.physical,gain⟩
  refine ⟨⟨ha,hk,num.one.trans num.le,?_⟩,size⟩
  have cap : 132 * (α + κ) ≤ 128 * p.Δ := by linarith only [ha,hk,sq_nonneg α,size]
  calc
    _ = γ * (132 * (α + κ)) := by ring
    _ ≤ p.H^2 * (128 * p.Δ) := mul_le_mul bound cap (by positivity) (sq_nonneg _)
    _ = 128 * p.H^2 * p.Δ := by ring
    _ ≤ 1 := p.small.small

/-- All fields are fixed before choosing any prefix. In particular the
coefficient of every physical motion is still p.C. -/
def allowance (init : LaunchSpeeds.Initial m plan j (plan.η j) p.D.radius s)
    (ht : 0 < θ) (scale : OneStep.Scale α κ γ) (gain : 64 * p.C^2 ≤ γ)
    (sound : (m.F.measurements u).1.total ≤ α) (contacts : (m.F.measurements u).2 ≤ κ)
    (accuracy : PrefixLink.samplingError plan.W plan.coeff (plan.η j) ≤ α^2 / 2)
    (size : 2*α + (2*κ + α^2) ≤ p.Δ) :
    Allowance (launch p.D p.B plan j init p.upper ht) plan j p.H p.Δ where
  C := p.C
  α := α
  κ := κ
  γ := γ
  scale := scale
  solver := p.physical
  gain := gain
  sound := sound
  contacts := contacts
  accuracy := accuracy
  size := size
  coefficient := p.jumps
  speed := p.speed
  birth := p.birth
  transport := p.transport

end Scale

namespace Allowance
open PrefixLink.CrossingGeometry UnitInteractions

variable {A : Clock m} {H Δ : ℝ} (w : Allowance A plan j H Δ)
include w

/-- Read the sampled mass on the diagram with no events. This estimate
does not require any marking or continuation of the initial row. -/
theorem launch_mass (init : LaunchSpeeds.Initial m plan j A.ε A.D.radius s) :
    mass (Extrema.signs (launchData s) (List.range s.length)) ≤ Δ := by
  let d := plan.initialDiagram j A.ε
  have phys : PrefixLink.Physical (d.toRun 0 (fun _ => 0) 0) d.history :=
    Diagram.physical (plan.initialLayout j _) (fun i hi => (Nat.not_lt_zero i hi).elim)
      (d.reads_toRun _ _ _)
  have sample := (plan.packets (plan.initialFans j A.pos rfl) phys).sample w.accuracy
  rw [Extrema.signs,Physical.waves,initial_physical init,← Multiset.map_coe,
    plan.period_values,mass_add,← phys.sound 0 le_rfl,← phys.contact 0 le_rfl]
  exact le_trans (add_le_add sample.1 sample.2) (by
    linarith only [w.sound,w.contacts,w.scale.pos,w.scale.nonneg,w.size])

/-- Both sides of every launch front are reached from the same cut.
The estimate applies to every realization of the initial fans. -/
theorem launch_radius (init : LaunchSpeeds.Initial m plan j A.ε A.D.radius s)
    (scene : A.scene = LaunchSpeeds.scene G s) (entries : A.entries = launchData s) :
    A.radius A.tracker.data ≤ dist (u ((plan.grid j).grid.cut 0)) base + max m.J m.K * Δ := by
  have nn := m.sampling.nonneg.trans (le_max_right m.J m.K)
  have bound := w.launch_mass init
  have sub : closedBall base A.D.radius ⊆ closedBall base m.radius :=
    closedBall_subset_closedBall ((min_le_left _ _).trans A.D.inside)
  have jump (i : ℕ) (hi : i ∈ List.range s.length) (_ : (launchData s i).kind ≠ none) :
      dist (launchData s i).left (launchData s i).right ≤
        max m.J m.K * |(launchData s i).strength| := by
    have mem : i ∈ (LaunchSpeeds.scene G s).labels := Finset.mem_range.mpr (List.mem_range.mp hi)
    obtain ⟨hl,hr,edge⟩ := init.path.member (LaunchSpeeds.entry_mem mem)
    exact Extrema.edge_dist m (sub hl) (sub hr) edge
  refine Clock.radius_initial.mpr
    ⟨add_nonneg dist_nonneg (mul_nonneg nn ((mass_nonneg _).trans bound)),?_⟩
  rw [scene,entries]
  intro i hi
  have mem := List.mem_range.mpr (Finset.mem_range.mp hi)
  have side (W : State) (hw : W = (launchData s i).left ∨ W = (launchData s i).right) :
      W ∈ closedBall base (dist (u ((plan.grid j).grid.cut 0)) base + max m.J m.K * Δ) := by
    obtain ⟨U,hu,h⟩ := Extrema.reach nn (initial_chain init) jump
      (fun _ _ h => (Option.some_ne_none _ h).elim) i mem W hw
    have eq := or_self_iff.mp hu
    rw [eq,dist_comm] at h
    rw [mem_closedBall,add_comm]
    exact (dist_triangle _ _ _).trans (add_le_add
      (h.trans (mul_le_mul_of_nonneg_left bound nn)) le_rfl)
  exact ⟨side _ (.inl rfl),side _ (.inr rfl)⟩

end Allowance

namespace Scale

variable (p : Scale m)

/-- The chart needs just one initial trace in the smaller ball. The
other eighth of the radius pays for the sampled variation. -/
theorem room_of_anchor (cost : (p.c + 2) * max m.J m.K ≤ p.H)
    (init : LaunchSpeeds.Initial m plan j (plan.η j) p.D.radius s) {ht : 0 < θ}
    (w : Allowance (launch p.D p.B plan j init p.upper ht) plan j p.H p.Δ)
    (mesh : plan.η j ≤ 1) (anchor : u ((plan.grid j).grid.cut 0) ∈ closedBall base (p.R/8)) :
    Allowance.Room (launch p.D p.B plan j init p.upper ht) plan j p.H p.R p.Δ := by
  refine ⟨⟨s,init,rfl,rfl⟩,?_,p.room.2,p.small,mesh,cost⟩
  have le : max m.J m.K ≤ p.H :=
    (le_mul_of_one_le_left (m.sampling.nonneg.trans (le_max_right _ _))
      (by linarith only [m.one,p.upper] : 1 ≤ p.c + 2)).trans cost
  have step := (mul_le_mul_of_nonneg_right le p.mass.le).trans p.state
  exact (w.launch_radius init rfl rfl).trans (by linarith only [mem_closedBall.mp anchor,step])

/-- One mesh cutoff works for every threshold and every realization of
the initial roster. No speed perturbations have been selected. -/
theorem eventual_allowance (plan : Sampling.Plan m.F u)
    (scale : OneStep.Scale α κ γ) (gain : 64 * p.C^2 ≤ γ)
    (sound : (m.F.measurements u).1.total ≤ α) (contacts : (m.F.measurements u).2 ≤ κ)
    (size : 2*α + (2*κ + α^2) ≤ p.Δ) :
    ∀ᶠ j in atTop, plan.η j ≤ 1 ∧
      ∀ {s} (init : LaunchSpeeds.Initial m plan j (plan.η j) p.D.radius s)
        {θ : ℝ} (ht : 0 < θ),
      ∃ w : Allowance (launch p.D p.B plan j init p.upper ht) plan j p.H p.Δ,
        w.C = p.C ∧ w.α = α ∧ w.κ = κ ∧ w.γ = γ := by
  have pos : 0 < α^2 / 2 := by have := scale.pos; positivity
  filter_upwards [plan.vanish.eventually (gt_mem_nhds zero_lt_one),
    (PrefixLink.samplingError_tendsto plan.W plan.coeff plan.vanish).eventually
      (gt_mem_nhds pos)] with j mesh accuracy
  exact ⟨mesh.le,fun {_} init {_} ht =>
    ⟨p.allowance init ht scale gain sound contacts accuracy.le size,rfl,rfl,rfl,rfl⟩⟩

def launchBall := min (p.D.of_profile.choose) (p.R/8)

theorem launchBall_pos : 0 < p.launchBall :=
  lt_min (p.D.of_profile.choose_spec.1) (div_pos p.room.1 (by norm_num))

/-- Choose the input ball before the plan and caps. At every sufficiently
fine mesh the same launch roster works for all smaller positive thresholds.
For an arbitrary scale q, use q.boost.prepare_launch q.boost_cost. -/
theorem prepare_launch (cost : (p.c + 2) * max m.J m.K ≤ p.H) :
    ∀ {u : Profile} (plan : Sampling.Plan m.F u),
      (∀ x, u x ∈ closedBall base p.launchBall) → ∀ {α κ γ : ℝ},
      OneStep.Scale α κ γ → 64 * p.C^2 ≤ γ →
      (m.F.measurements u).1.total ≤ α → (m.F.measurements u).2 ≤ κ →
      2*α + (2*κ + α^2) ≤ p.Δ →
      ∀ᶠ j in atTop, ∃ s, ∃ init : LaunchSpeeds.Initial m plan j (plan.η j) p.D.radius s,
        ∃ θ₀ > (0 : ℝ), ∀ θ : ℝ, ∀ ht : 0 < θ, θ ≤ θ₀ →
        let A := launch p.D p.B plan j init p.upper ht
        A.Margin p.γ ∧
        PrefixBook.Scale (plan.initialRoster j A.ε) (TurnCount.planLimits plan p.Δ p.H A.ε)
          p.H p.R p.Δ A.ε A.θ ∧
        Allowance.Room A plan j p.H p.R p.Δ ∧
        ∃ w : Allowance A plan j p.H p.Δ, w.C = p.C ∧ w.α = α ∧ w.κ = κ ∧ w.γ = γ := by
  have pos := p.room.1
  intro u plan inside α κ γ scale gain sound contacts size
  filter_upwards [p.eventual_allowance plan scale gain sound contacts size,
    PrefixBook.eventual_threshold plan p.small pos p.state] with j mesh cutoff
  obtain ⟨s,init,_⟩ := p.D.of_profile.choose_spec.2 (U := u) (fun x => closedBall_subset_closedBall (min_le_left _ _)
    (inside x)) plan j _ (plan.grid j).grid.positive
  obtain ⟨θ₀,hθ,threshold⟩ := cutoff
  refine ⟨s,init,θ₀,hθ,?_⟩
  intro θ ht le
  obtain ⟨w,params⟩ := mesh.2 init ht
  exact ⟨⟨p.gap,p.floor,p.excess⟩,threshold θ ht le,
    p.room_of_anchor cost init w mesh.1
      (closedBall_subset_closedBall (min_le_right _ _) (inside _)),w,params⟩

end Scale
end Cycle

namespace SoundChoice

variable {G : Gas} {base : State} {m : GasSolver G base}
  {L : Localize.LineSolver G base} {fans : LineModels L} (s : SoundChoice m fans)

/-- Only H and Δ change. The same chart, comparison bounds and one-step
coefficient can be used with the new stopping argument. -/
def boost : SoundChoice m fans := { s with scale := s.scale.boost }

theorem cycle_gain : s.c₁ ≤ s.scale.H^2 := by
  have two : 2 ≤ s.scale.C := by
    linarith only [m.one,s.scale.upper,s.scale.relative]
  have large : 16 ≤ 4 * s.scale.C^2 := by nlinarith only [two]
  have sq : (4 * s.scale.C^2)^2 ≤ s.scale.H^2 :=
    pow_le_pow_left₀ (by positivity) s.scale.jumps 2
  refine max_le (le_trans ?_ sq) sq
  linarith only [mul_le_mul_of_nonneg_right large (sq_nonneg s.scale.C)]

/-- In particular s.boost.cycle_caps needs just the combined mass bound
at the new Δ. The cap for the width chart is independent of this step. -/
theorem cycle_caps {α κ : ℝ} (ha : 0 < α) (hk : 0 ≤ κ)
    (size : 2*α + (2*κ + α^2) ≤ s.scale.Δ) :
    OneStep.Scale α κ s.c₁ ∧ 2*α + (2*κ + α^2) ≤ s.scale.Δ :=
  s.scale.caps_of_size ha hk s.constants.gain s.cycle_gain size

end SoundChoice
end PeriodicEuler
end
end
