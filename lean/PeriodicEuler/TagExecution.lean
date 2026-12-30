-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagStart
public import PeriodicEuler.TagPhysical
public import PeriodicEuler.TagTune
public import PeriodicEuler.TagDecode
public import PeriodicEuler.CycleBoost

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry
variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ}
    {x z : Memory} {t τ : ℝ} {F H : Scene ℕ} {s p : Pending} {n i N : ℕ}
    {e : Ticket} {R D Δ v : ℝ}

namespace TagRows.Scheme
variable {g : TagRows.Scheme A z}

def Speeds (g : TagRows.Scheme A z) : Prop :=
  ∀ {n t x F s}, A.tracker.Prefix 1 n t x F s →
    A.radius x ≤ Mixed.radius A.D A.B → ∀ {w}, A.tracker.Tuned x F w →
      ∀ i ∈ F.labels, ∀ a, (x.entries i).kind = some a →
        w i ∈ Icc (g.band.lo a.1) (g.band.hi a.1)

/-- The closing book is fixed before the induction. Advancing from
a prefix never changes the time or physical cut of an earlier entry. -/
theorem take (final : A.tracker.Prefix 1 N τ z H p)
    (reel : g.reel = Clock.record final) (init : g.init = plan.initialStage j A.ε)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε A.D.radius l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
    (small : A.radius z ≤ Mixed.radius A.D A.B) (speed : g.Speeds)
    (run : A.tracker.Prefix 1 n t x F s) (sub : x.log <+: z.log) :
    Nonempty (g.StateAt x F s t) := by
  induction run with
  | start => exact g.initial init launch
  | fly prev tune first _ ih =>
    obtain ⟨r⟩ := ih sub
    exact r.fly final prev sub tune first
      (speed prev ((Clock.radius_mono sub.subset).trans small) tune)
  | @replace n t x y F K s pair prev hp rule _ ih =>
    obtain ⟨f,new,_,rfl,rfl⟩ := rule
    let e : Ticket := ⟨t,F,pair,x.entries,f,new⟩
    obtain ⟨l,split⟩ := sub
    change (x.log ++ [e]) ++ l = z.log at split
    rw [List.append_assoc,List.singleton_append] at split
    have hsub : x.log <+: z.log := ⟨e::l,split⟩
    obtain ⟨r⟩ := ih hsub
    have valid : e.Valid A := (Clock.prefix_history final).valid e (by rw [← split];simp)
    have prior := Ticket.prior_eq (Clock.prefix_history final) split.symm
    change Nonempty (g.StateAt ⟨e.next,x.log ++ [e]⟩ (e.after A) (s.erase e.pair) e.time)
    by_cases phys : e.physical
    · have steps : Ticket.steps z = Ticket.steps x ++ e::l.filter Ticket.physical := by
        simp [Ticket.steps,← split,List.filter_append,phys]
      have index : x.size < z.size := by simp [Memory.size,steps]
      have head : z.atStep x.size index = e := by simp [Memory.atStep,Memory.size,steps]
      have pending : (g.reel.cut x.size index).pending = s := by
        rw [reel,Clock.record_pending,head,Ticket.pendingAt,prior]
        exact Clock.pending_eq prev ⟨pair,hp⟩
      exact r.binary (e := e) rfl rfl valid index head pending
        (by simp [Memory.size,Ticket.steps,List.filter_append,phys])
        (by simp [Ticket.mixed,List.filter_append,phys])
        (fun b hb => (g.earlier final prev hsub hb).1)
    obtain ⟨_,row⟩ := (Clock.invariant prev).2.2
    obtain ⟨a,l,ord,_,chain⟩ := row.cyclic.cut prev.pending hp
    let cut : Ticket.Cut A e := ⟨l,a,s,prev.pending,hp,ord,chain⟩
    exact r.cross cut rfl valid (by simpa using phys) rfl prior rfl rfl

end TagRows.Scheme

namespace Allowance

theorem available (w : Allowance A plan j D Δ) (z : Room A plan j D R Δ)
    (margin : A.Margin v) (mesh : A.ε ≤ v/2) (cap : v ≤ m.J)
    (ceiling : A.c + m.J + A.ε ≤ w.C) : w.Available R := by
  obtain ⟨b,_,_,rigid,large,speeds⟩ :=
    TagRows.exists_band A v w.C margin.pos margin.floor margin.speed mesh ceiling cap
  intro n t x F s prev safe _
  let g : TagRows.Scheme A x := ⟨Clock.record prev, plan.initialStage j A.ε,b⟩
  obtain ⟨r⟩ := TagRows.Scheme.take (g := g) prev rfl rfl z.launch
    (safe.trans z.domain) speeds prev List.prefix_rfl
  exact ⟨r.q,r.tables.reads rfl w rigid large⟩

end Allowance

/-- Nonaccumulation in a unit interval, with physical and mixed paths
projected on the actual circle. The constants and initial caps precede
every mesh and threshold. The moving speed margin is fixed independently
of the number of edits. -/
theorem Scale.unit (p : Scale m) (cost : (p.c+2) * max m.J m.K ≤ p.H)
    (strict : p.c + m.J < p.C) :
    ∀ {u : Profile} (plan : Sampling.Plan m.F u),
      (∀ x, u x ∈ closedBall base p.launchBall) → ∀ {α κ γ : ℝ},
      OneStep.Scale α κ γ → 64 * p.C^2 ≤ γ →
      (m.F.measurements u).1.total ≤ α → (m.F.measurements u).2 ≤ κ →
      2*α + (2*κ + α^2) ≤ p.Δ →
      ∀ᶠ j in atTop, ∃ θ₀ > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ d : Driver m plan j, d.A.D = p.D ∧ d.A.c = p.c ∧ d.A.θ = θ ∧
          d.γ = p.γ ∧ d.R = p.R ∧ d.endState.PrefixErrors ∧
          d.endState.n ≤ d.l.allEvents (Finiteness.frontBound d.l d.D d.Δ θ) := by
  intro u plan small α κ γ scale gain sound contacts size
  have hγ := p.gap
  have cap : p.γ ≤ m.J := by
    have hl := FanReadout.sound_floor m (mem_closedBall_self m.positive.le)
    exact p.floor.trans (hl.trans (p.D.bounds.sound base (mem_closedBall_self p.D.positive.le)).2)
  filter_upwards [p.prepare_launch cost plan small scale gain sound contacts size,
    plan.vanish.eventually (gt_mem_nhds (half_pos hγ)),
    plan.vanish.eventually (gt_mem_nhds (sub_pos.mpr strict))] with j hj tiny tol
  obtain ⟨s,init,θ₀,hθ,start⟩ := hj
  refine ⟨θ₀,hθ,?_⟩
  intro θ ht le
  obtain ⟨margin,sc,room,w,c,_,_,_⟩ := start θ ht le
  have gap : p.c + m.J + plan.η j ≤ w.C := by rw [c]; linarith only [tol]
  have ok : w.Available p.R := w.available room margin tiny.le cap gap
  let d := ok.driver room rfl margin sc
  exact ⟨d,rfl,rfl,rfl,rfl,rfl,ok.prefixErrors room rfl margin sc d.endState,d.endState.count⟩

end Cycle

end PeriodicEuler
end
end
