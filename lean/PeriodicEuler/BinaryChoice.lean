-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MeetingRule
public import PeriodicEuler.MixedFront

@[expose] public section
noncomputable section
open Metric Set
namespace PeriodicEuler
namespace BinaryChoice
open PrefixLink.CrossingGeometry Family InitialFans
open UnitInteractions (Event front)
open SimpleFront (superposed slowStrength fastStrength)

variable {G : Gas} {base : State} {m : GasSolver G base} {p : PhysicalEvents.Box m}
  {u : SimpleFront.Box p} {q : MeetingRule.Box p} {ε θ : ℝ}

/-- The three actual states, read in cyclic order at a physical
collision. The partner strengths carry their original signs. -/
structure Meeting (u : SimpleFront.Box p) (q : MeetingRule.Box p) (ε : ℝ) where
  left : State
  middle : State
  right : State
  first : Family × ℝ
  next : Family × ℝ
  start : left ∈ closedBall base (min u.radius q.radius)
  center : middle ∈ closedBall base (min u.radius q.radius)
  finish : right ∈ closedBall base (min u.radius q.radius)
  one : Edge G base (2*ε) left first middle
  two : Edge G base (2*ε) middle next right
  allowed : MeetingRule.Allowed first next

namespace Meeting
variable (a : Meeting u q ε)

def accurate := MeetingRule.event m.F a.left a.right a.first a.next
def fast := MeetingRule.primaryFast a.first
def product := |a.first.2 * a.next.2|
def choose (θ : ℝ) : Event :=
  if θ ≤ a.product then a.accurate else
    superposed a.accurate.x a.accurate.y a.accurate.z a.accurate.k

def point (θ : ℝ) : State :=
  if θ ≤ a.product then a.right else
    u.endpoint a.left (slowStrength a.fast a.accurate.x a.accurate.y a.accurate.z)
      a.accurate.k (fastStrength a.fast a.accurate.x a.accurate.y a.accurate.z)

theorem initial : MeetingRule.Accurate p a.left a.middle a.right a.first a.next :=
  q.resolve (closedBall_subset_closedBall (min_le_right _ _) a.start)
    (closedBall_subset_closedBall (min_le_right _ _) a.center)
    (closedBall_subset_closedBall (min_le_right _ _) a.finish) a.one a.two a.allowed

theorem input : SimpleFront.Incoming m a.left a.middle a.right a.fast
    a.accurate.x a.accurate.y a.accurate.z a.accurate.k :=
  a.initial.incoming (P := SimpleFront.Incoming m a.left a.middle a.right)
    (fun f g => .w_contact f g) (fun f g => .contact_z f g) (fun f => .sounds f)

theorem reads (θ : ℝ) : PhysicalEvents.Box.Reads m a.left a.middle a.right (a.choose θ) := by
  rw [choose]
  split
  · exact a.initial.reads
  exact a.input.simplified

theorem threshold (θ : ℝ) :
    (a.choose θ).X₁ + (a.choose θ).X₂ + (a.choose θ).X₃ = a.product := by
  rw [choose]
  split <;> exact a.initial.labels.product

theorem binary (θ : ℝ) : LocalGeneration.Binary (a.choose θ) := by
  rw [choose]
  split <;> exact a.initial.labels.binary

theorem small_branch (h : (a.choose θ).X₁ + (a.choose θ).X₂ + (a.choose θ).X₃ < θ) :
    (a.choose θ).u = (a.choose θ).x + (a.choose θ).y ∧
    (a.choose θ).v = (a.choose θ).z ∧ (a.choose θ).l = (a.choose θ).k := by
  rw [a.threshold] at h
  rw [choose,ite_eq_right h.not_ge]
  exact ⟨rfl,rfl,rfl⟩

theorem residual (θ : ℝ) :
    dist (a.point θ) a.right ≤ if θ ≤ a.product then 0 else u.K * a.product := by
  unfold point
  split
  · exact (dist_self _).le
  have hp : a.accurate.x * (a.accurate.y + a.accurate.z + a.accurate.k) =
      a.first.2 * a.next.2 := a.initial.labels.signed_product
  have h := u.product (closedBall_subset_closedBall (min_le_left _ _) a.start)
    (closedBall_subset_closedBall (min_le_left _ _) a.center)
    (closedBall_subset_closedBall (min_le_left _ _) a.finish) a.input
  rw [hp] at h
  exact h


/-- Prescribed outgoing strengths solve the local physical Riemann
problem up to precisely the state jump from point to right. -/
theorem outgoing (θ : ℝ) :
    let f := a.choose θ
    let α := if a.fast then f.v else f.u
    let β := if a.fast then f.u else f.v
    ∃ A B, TwoSounds.Outgoing m (closedBall base p.radius) u.δ
      a.left A B (a.point θ) α f.l β ∧ a.point θ ∈ closedBall base p.radius := by
  have hl := closedBall_subset_closedBall (min_le_left u.radius q.radius) a.start
  have hy := closedBall_subset_closedBall (min_le_left u.radius q.radius) a.center
  have hr := closedBall_subset_closedBall (min_le_left u.radius q.radius) a.finish
  dsimp only [choose,point]
  split
  · have lab := a.initial.labels
    have e : a.accurate = SimpleFront.full m.F a.left a.right a.fast
        a.accurate.x a.accurate.y a.accurate.z a.accurate.k := by
      have hu : a.accurate.u = MeetingRule.strength m.F a.left a.right
          (MeetingRule.primary a.first) := lab.u
      have hv : a.accurate.v = MeetingRule.strength m.F a.left a.right
          (MeetingRule.secondary a.first) := lab.v
      have hk : a.accurate.l = m.F.k a.left a.right := lab.out
      conv => lhs; rw [show a.accurate = ⟨a.accurate.x,a.accurate.y,a.accurate.z,
        a.accurate.k,a.accurate.u,a.accurate.v,a.accurate.l⟩ from rfl]
      rw [hu,hv,hk]
      unfold MeetingRule.primary MeetingRule.secondary fast SimpleFront.full
      split <;> rfl
    obtain ⟨hs,he⟩ := u.accurate hl hr
    obtain ⟨hpath,_⟩ := u.outgoing (u.subset hl) hs
    rw [he] at hpath
    rw [e]
    cases a.fast <;> exact ⟨_,_,hpath,u.physical hr⟩
  obtain ⟨hpath,mem⟩ := u.outgoing (u.subset hl) (u.superposed_small hl hy hr a.input)
  exact ⟨_,_,hpath,mem⟩

structure Recorded (θ : ℝ) (d : Diagram) (i : ℕ) : Prop where
  event : d.event i = a.choose θ
  order : d.primaryFast i = a.fast
  incoming : ∀ f, d.input i f = MeetingRule.input a.first a.next f
  primary : d.output i (d.primary i) = front (d.event i).u
  secondary : d.output i (d.secondary i) = InitialFans.outgoing ε |(d.event i).z| (d.event i).v
  stationary : d.output i contact = front (d.event i).l

variable {a} {d : Diagram} {i : ℕ}

theorem Recorded.labels (h : a.Recorded θ d i) (he : 0 < ε) : d.Labels i := by
  have hp : d.primary i = MeetingRule.primary a.first := by rw [Diagram.primary,h.order]; rfl
  have hq : d.secondary i = MeetingRule.secondary a.first := by rw [Diagram.secondary,h.order]; rfl
  have l := a.initial.labels
  constructor
  · rw [hp,h.incoming,h.event,choose]; split <;> exact l.xy
  · rw [hq,h.incoming,h.event,choose]; split <;> exact l.z
  · rw [h.incoming,h.event,choose]; split <;> exact l.k
  · rw [h.primary]; exact ⟨UnitInteractions.mass_front _, fun _ => rfl⟩
  · rw [h.secondary]; exact (outgoing_spec he _ _).1
  exact h.stationary


theorem Recorded.resolution (h : a.Recorded θ d i) :
    PrefixLink.Resolution (closedBall base p.d) (2*p.d) p.L (d.event i) := by
  rw [h.event]
  exact p.resolve a.initial.left a.initial.middle a.initial.right (a.reads θ)

end Meeting

/-- All binary physical encounters in one prefix, with the same mesh
and threshold. The replacement names the last physical state, so an
accurate event has zero residual and a simplified one has a single
nonphysical jump to the former right state. -/
structure Log (p : PhysicalEvents.Box m) (d : Diagram) (n : ℕ) where
  simplified : SimpleFront.Box p
  physical : MeetingRule.Box p
  ε : ℝ
  θ : ℝ
  mesh : 0 < ε
  threshold : 0 < θ
  meeting : ∀ i, i < n → Meeting simplified physical ε
  record : ∀ i, ∀ hi : i < n, (meeting i hi).Recorded θ d i

namespace Log
variable {d : Diagram} {n : ℕ} (g : Log p d n)

include g in
theorem labels (i : ℕ) (hi : i < n) : d.Labels i :=
  (g.record i hi).labels g.mesh

include g in
theorem resolution (i : ℕ) (hi : i < n) :
    PrefixLink.Resolution (closedBall base p.d) (2*p.d) p.L (d.event i) :=
  (g.record i hi).resolution

include g in
theorem binary (i : ℕ) (hi : i < n) : LocalGeneration.Binary (d.event i) := by
  rw [(g.record i hi).event]
  exact (g.meeting i hi).binary _

theorem small (i : ℕ) (hi : i < n)
    (test : (d.event i).X₁ + (d.event i).X₂ + (d.event i).X₃ < g.θ) :
    (d.event i).v = (d.event i).z ∧ (d.event i).l = (d.event i).k := by
  rw [(g.record i hi).event] at test ⊢
  exact ((g.meeting i hi).small_branch test).2

theorem fan (i : ℕ) (hi : i < n) (hz : (d.event i).z = 0) :
    d.output i (d.secondary i) = ↑(InitialFans.split g.ε (d.event i).v) := by
  rw [(g.record i hi).secondary,InitialFans.outgoing,hz,abs_zero,ite_eq_left rfl]

theorem generation (lay : d.Layout n) {C : ℝ} (hc : 44*p.L^2 ≤ C) :
    ∃ row parents, row 0 = BornTags.History.firstRow d ∧
      (∀ i ≤ n, Finiteness.Roster.values (row i) =
        d.history.sounds i + d.history.contacts i) ∧
      (BornTags.History.sequential d g.ε row parents).Updates n C :=
  BornTags.History.labelDiagram lay g.labels g.binary (fun i hi =>
    (g.resolution i hi).solver p.scale hc) g.fan

end Log
end BinaryChoice
end PeriodicEuler
end
end
