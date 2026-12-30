-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleFinish

@[expose] public section
noncomputable section
open Set Filter Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry

variable {G : Gas} {b : State} {m : GasSolver G b} {u : Profile}
  {plan : Sampling.Plan m.F u} {j : ℕ} {c θ γ : ℝ}

/-- The mesh used for splitting at the initial time is kept for all
births. The residual speed exceeds the physical ceiling by γ. -/
def launch (D : FirstStep.Box m) (B : MixedFront.Box D.u) (plan : Sampling.Plan m.F u)
    (j : ℕ) {s : List LaunchSpeeds.Front}
    (init : LaunchSpeeds.Initial m plan j (plan.η j) D.radius s)
    (hc : m.J ≤ c) (ht : 0 < θ) : Clock m where
  D := D
  B := B
  c := c
  ε := plan.η j
  θ := θ
  pos := (plan.grid j).grid.positive
  threshold := ht
  upper := hc
  scene := LaunchSpeeds.scene G s
  entries := launchData s
  start := initial_stateRow init c

/-- Fixed-mesh input to the execution. The script and row projection
apply only to finite prefixes. Existence of a terminal configuration
is proved below. -/
structure Driver {G : Gas} {b : State} (m : GasSolver G b)
    {u : Profile} (plan : Sampling.Plan m.F u) (j : ℕ) where
  A : Clock m
  launched : ∃ s, LaunchSpeeds.Initial m plan j (plan.η j) A.D.radius s ∧
    A.scene = LaunchSpeeds.scene G s ∧ A.entries = launchData s
  mesh : A.ε = plan.η j
  γ : ℝ
  margin : A.Margin γ
  D : ℝ
  R : ℝ
  Δ : ℝ
  l : Finiteness.Limits
  read : PrefixBook.Read Memory
  script : Clock.Book A read plan j D R Δ
  scale : PrefixBook.Scale (plan.initialRoster j A.ε) l D R Δ A.ε A.θ

namespace Driver
variable (h : Driver m plan j)

structure End where
  n : ℕ
  stop : ℝ
  data : Memory
  last : Scene ℕ
  final : Scene ℕ
  history : h.A.Chosen h.γ n stop data last ∅
  endTime : (stop = 1 ∧ final = last) ∨ (stop < 1 ∧
    ∃ v, SafeAdjustment G h.A.c h.γ h.A.ε last data.entries v ∧
      (last.withSpeeds v).Clear (1-stop) ∧ final = (last.withSpeeds v).move (1-stop))
  count : n ≤ h.l.allEvents (Finiteness.frontBound h.l h.D h.Δ h.A.θ)
  row : StateRow G b h.A.c h.A.ε final ∅ data.entries
  limits : PrefixBook.Bounds (h.read.book data) h.l h.D h.Δ h.A.ε h.A.θ
  physical : PathLedger.Physical plan j h.A.D.p h.D h.Δ
  extras : BornTags.Extras
  book : physical.book extras = h.read.book data
  threshold : physical.log.θ = h.A.θ
  mesh : physical.log.ε = h.A.ε
  projection : Clock.Current h.A h.read data last physical

theorem complete : Nonempty h.End := by
  obtain ⟨n,count,x,H,⟨t,F,run,final⟩,_,_,row,limits⟩ := h.script.finish h.scale h.margin
  have result := h.script.conclusion h.scale
  obtain ⟨a,extra,log,cut,mesh,projection⟩ :=
    h.script.project run.forget (result.prefixes run.forget).2.1
  exact ⟨⟨n,t,x,F,H,run,final,count,row,limits,a,extra,log,cut,mesh,projection⟩⟩

def endState : h.End := h.complete.some

theorem events (z : h.End) : z.physical.n + (z.physical.book z.extras).m = z.n := by
  have count := ((h.script.conclusion h.scale).prefixes z.history.forget).1
  rw [← z.book] at count
  exact count

theorem start (z : h.End) : z.physical.d.stage 0 = plan.initialStage j (plan.η j) := by
  rw [z.physical.start,z.mesh,h.mesh]

theorem extra (z : h.End) :
    (z.physical.book z.extras).nonphysical ≤ plan.η j / 2 := by
  rw [z.book,← h.mesh]
  exact z.limits.errors

/-- Choose one threshold before asking for the script. The event
bound in the conclusion is uniform over the order of simultaneous
groups and all choices of the perturbed speeds. -/
theorem prepare (D : FirstStep.Box m) (B : MixedFront.Box D.u)
    {C R Δ : ℝ} (hγ : 0 < γ) (floor : γ ≤ m.M⁻¹) (large : m.J + γ ≤ c)
    (small : Finiteness.Smallness C Δ) (radius : 0 < R) (size : C*Δ ≤ R/8) :
    ∃ ρ > 0, ∀ {u : Profile} (plan : Sampling.Plan m.F u),
      (∀ x, u x ∈ closedBall b ρ) → ∀ᶠ k in atTop, ∃ θ₀ > (0:ℝ),
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ A : Clock m,
        A.θ = θ ∧ A.ε = plan.η k ∧ A.D = D ∧ A.c = c ∧
        ∀ v, Clock.Book A v plan k C R Δ → ∃ h : Driver m plan k,
          h.A = A ∧ h.read = v ∧ Nonempty h.End := by
  obtain ⟨ρ,hρ,build⟩ := D.of_profile
  refine ⟨ρ,hρ,?_⟩
  intro u plan inside
  filter_upwards [PrefixBook.eventual_threshold plan small radius size] with k good
  obtain ⟨θ₀,hpos,scale⟩ := good
  obtain ⟨s,init,_⟩ := build inside plan k _ (plan.grid k).grid.positive
  refine ⟨θ₀,hpos,?_⟩
  intro θ ht he
  let A := launch D B plan k init (show m.J ≤ c by linarith) ht
  refine ⟨A,rfl,rfl,rfl,rfl,?_⟩
  intro v ledger
  let h : Driver m plan k :=
    ⟨A,⟨s,init,rfl,rfl⟩,rfl,γ,⟨hγ,floor,large⟩,C,R,Δ,
      TurnCount.planLimits plan Δ C (plan.η k),v,ledger,scale θ ht he⟩
  exact ⟨h,rfl,rfl,h.complete⟩

end Driver
end Cycle
end PeriodicEuler
end
end
