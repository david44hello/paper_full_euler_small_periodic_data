-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleOrder
public import PeriodicEuler.CycleFlight
public import PeriodicEuler.CyclePhysical
public import PeriodicEuler.CycleMixed
public import PeriodicEuler.PathLedger

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace Cycle
open PrefixLink.CrossingGeometry FreeFlight

/-! A flight leaves the side states and the list of older encounters
unchanged. Every replacement appends a complete record, even inside a
simultaneous group. The threshold, fixed speed and starting mesh are
kept throughout. -/

structure Ticket where
  time : ℝ
  before : Scene ℕ
  pair : ℕ × ℕ
  trace : Data
  packet : Data
  names : List ℕ

structure Memory where
  entries : Data
  log : List Ticket

def Memory.append (h : Memory) (t : ℝ) (F : Scene ℕ) (p : ℕ × ℕ)
    (g : Data) (new : List ℕ) : Memory where
  entries := splice h.entries g new
  log := h.log ++ [⟨t,F,p,h.entries,g,new⟩]

variable {G : Gas} {b : State} {m : GasSolver G b}

structure Clock (m : GasSolver G b) where
  D : FirstStep.Box m
  B : MixedFront.Box D.u
  c : ℝ
  ε : ℝ
  θ : ℝ
  pos : 0 < ε
  threshold : 0 < θ
  upper : m.J ≤ c
  scene : Scene ℕ
  entries : Data
  start : StateRow G b c ε scene ∅ entries

namespace Clock
variable (A : Clock m)

def domain := closedBall b (Mixed.radius A.D A.B)

/-- The physical rule uses the exact pair of consecutive states.
A mixed crossing preserves the physical strength and transports the
residual. New labels are independent of the generation assignment. -/
inductive Solves (F : Scene ℕ) (f : Data) (p : ℕ × ℕ) : Data → List ℕ → Prop where
  | binary {g new} (a : FirstStep.Pair A.D A.ε)
      (left : f p.1 = ⟨a.left,a.middle,some a.first⟩)
      (right : f p.2 = ⟨a.middle,a.right,some a.next⟩)
      (out : Physical.Replacement a A.θ A.c (Physical.tolerance a A.θ) F f p g new) :
      Solves F f p g new
  | mixed (x : Family × ℝ) (jump : (f p.1).kind = none) (wave : (f p.2).kind = some x)
      (out : Mixed.Replacement A.D A.B A.c A.ε F f p x) :
      Solves F f p (Mixed.output A.D F f p x) (Mixed.names F)

def tracker : Tracker ℕ Memory where
  initial := A.scene
  data := ⟨A.entries,[]⟩
  nominal h := nominal G A.c h.entries
  ε := A.ε
  c := A.c
  solve t x F p y H := ∃ g new, A.Solves F x.entries p g new ∧
    y = x.append t F p g new ∧ H = result G A.c F p g new

variable {A} {F : Scene ℕ} {s : Pending} {h : Memory} {n : ℕ} {t : ℝ}
  {p : ℕ × ℕ} {g f : Data} {new : List ℕ}

theorem Solves.packet (h : A.Solves F f p g new) :
    ∃ η ≥ A.ε, Packet G b A.c η F f p g new := by
  cases h with
  | binary a _ _ output => exact ⟨_,Physical.le_tolerance _ _,output.packet⟩
  | mixed _ _ _ output => exact ⟨_,le_rfl,output.packet⟩

theorem Solves.after (h : A.Solves F f p g new) :
    ∀ i ∈ new, (g i).left ∈ closedBall b A.D.d ∧ (g i).right ∈ closedBall b A.D.d := by
  cases h with
  | binary _ _ _ out => exact out.inside
  | mixed _ _ _ out => exact out.inside

/-- This assertion does not need the a priori mass estimates. The
provisional tolerance may increase while we work with a prefix.
The mesh used to split a newly born fan remains unchanged. -/
theorem invariant (prev : A.tracker.Prefix 1 n t h F s) :
    h.log.length = n ∧ Waiting G A.c h.entries s ∧
      ∃ η, StateRow G b A.c η F s h.entries := by
  induction prev with
  | start => exact ⟨rfl,Waiting.empty _ _ _,_,A.start⟩
  | @fly n t d x F v prev tune first _ ih =>
    exact ⟨ih.1,Waiting.fly (G := G) (f := x.entries) tune d,
      _,ih.2.2.choose_spec.fly tune first⟩
  | @replace n t x y F H s p prev hp rule _ ih =>
    obtain ⟨g,new,step,rfl,rfl⟩ := rule
    obtain ⟨δ,_,packet⟩ := step.packet
    obtain ⟨η,row⟩ := ih.2.2
    have big : Packet G b A.c (max δ η) F x.entries p g new :=
      { packet with legal := fun i hi => (packet.legal i hi).mono (le_max_left _ _) }
    refine ⟨?_,ih.2.1.update prev.pending packet,_,
      (big.at_site prev.pending hp row (le_max_right _ _)).2.2⟩
    simp [Memory.append,ih.1]

/-- The only additional checks at the current scene are membership
in the solver neighbourhood and the size of its rarefaction pieces. -/
def SafeRow (A : Clock m) (h : Memory) (F : Scene ℕ) : Prop :=
  Inside A.domain F h.entries ∧
    ∀ i ∈ F.labels, ∀ a : Family × ℝ, (h.entries i).kind = some a →
      a.1 ≠ .contact → 0 < a.2 → a.2 ≤ 2*A.ε

theorem tight (prev : A.tracker.Prefix 1 n t h F s) (safe : A.SafeRow h F) :
    StateRow G b A.c A.ε F s h.entries := by
  obtain ⟨η,row⟩ := (invariant prev).2.2
  refine ⟨row.cyclic,?_,row.strength⟩
  intro i hi
  cases kind : (h.entries i).kind with
  | none => simpa only [Entry.Legal,kind] using row.legal _ hi
  | some x =>
    have edge := row.edge hi kind
    have bound := safe.2 _ hi x kind
    rw [Entry.Legal,kind]
    generalize (h.entries i).left = l at edge ⊢
    generalize (h.entries i).right = r at edge ⊢
    cases edge with
    | shock drop strength order jump => exact .shock drop strength order jump
    | stationary ne vel pres ent => exact .stationary ne vel pres ent
    | rare rise _ strength iso law =>
      refine .rare rise (bound ?_ rise) strength iso law
      rcases law with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp


theorem within (safe : A.SafeRow h F) : Inside (closedBall b A.D.d) F h.entries := by
  have sub : A.domain ⊆ closedBall b A.D.d :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))
  exact fun i hi => ⟨sub (safe.1 i hi).1,sub (safe.1 i hi).2⟩

/-- Every pending pair has a physical response in its current order.
A tie between two rarefactions is ruled out by the common trace.
Both branches are available at the original fixed threshold. -/
theorem response (prev : A.tracker.Prefix 1 n t h F s) (safe : A.SafeRow h F)
    (hp : p ∈ s) : ∃ g new, A.Solves F h.entries p g new := by
  have hit := prev.pending.incoming p hp
  have row := tight prev safe
  have link := row.cyclic.middle prev.pending hp
  have wait := (invariant prev).2.1
  rcases wait.classify prev.pending row (within safe) A.D.bounds
    (zero_lt_one.trans_le m.one) A.upper hp with ⟨extra,x,hx⟩|⟨x,y,hx,hy,allowed⟩
  · exact ⟨_,_,.mixed x extra hx
      (Mixed.of_row A.D A.B row safe.1 A.upper p hit.left hit.right link extra hx)⟩
  have mem : A.domain ⊆ closedBall b (min A.D.u.radius A.D.q.radius) :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _))
  have edges := row.edge hit.right hy
  rw [← link] at edges
  let a := A.D.meeting (mem (safe.1 _ hit.left).1) (mem (safe.1 _ hit.left).2)
    (mem (safe.1 _ hit.right).2) (row.edge hit.left hx) edges allowed
  have h₁ : h.entries p.1 = ⟨a.left,a.middle,some a.first⟩ := by
    change h.entries p.1 = ⟨(h.entries p.1).left,(h.entries p.1).right,some x⟩
    rw [← hx]
  have h₂ : h.entries p.2 = ⟨a.middle,a.right,some a.next⟩ := by
    change h.entries p.2 = ⟨(h.entries p.1).right,(h.entries p.2).right,some y⟩
    rw [← hy,link]
  obtain ⟨g,new,out⟩ := Physical.packet a A.θ F h.entries p A.pos A.upper h₁ h₂
  exact ⟨g,new,.binary a h₁ h₂ out⟩

theorem progress (prev : A.tracker.Prefix 1 n t h F s) (safe : A.SafeRow h F)
    (hp : p ∈ s) : ∃ y H, A.tracker.solve t h F p y H ∧ F.Local H (F.site p.1 0) := by
  obtain ⟨g,new,rule⟩ := response prev safe hp
  obtain ⟨_,_,pack⟩ := rule.packet
  exact ⟨_,_,⟨_,_,rule,rfl,rfl⟩,pack.local_result (prev.pending.incoming _ hp)⟩

/-- There is no need to assume progress of the tracker, even for
the last pending member of a group right at time one. -/
theorem ready {R : ℝ} {v : PrefixBook.Read Memory}
    (inside : ∀ {n t x F s}, A.tracker.Prefix 1 n t x F s →
      v.Safe R A.ε x → A.SafeRow x F) :
    PrefixBook.Ready A.tracker v R A.ε := by
  refine ⟨A.pos,?_,?_⟩
  · intro n t x F prev _ _
    exact (invariant prev).2.2.choose_spec.rigid_separated
  intro n t x F s prev control p hp _
  exact progress prev (inside prev control) hp



/- Identify the current signed entries in a controlled physical
history. This only asks for label membership and state locations.
The bound on positive wave sizes follows from the entire prefix. -/
variable {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ} {D R Δ : ℝ}
  {v : PrefixBook.Read Memory}

structure Current (A : Clock m) (v : PrefixBook.Read Memory)
    (h : Memory) (F : Scene ℕ) (a : PathLedger.Physical plan j A.D.p D Δ) : Prop where
  states : Inside (closedBall b (v.radius h)) F h.entries
  marks : ∀ i ∈ F.labels, ∀ y, (h.entries i).kind = some y → y.1 ≠ .contact →
    ∃ f ∈ a.d.stage a.n y.1, f.σ = y.2

theorem Current.safe {a : PathLedger.Physical plan j A.D.p D Δ}
    (cur : Current A v h F a) (limit : R ≤ Mixed.radius A.D A.B)
    (safe : v.Safe R A.ε h) (mesh : a.log.ε = A.ε) : A.SafeRow h F := by
  have sub := closedBall_subset_closedBall (x := b) (safe.1.trans limit)
  refine ⟨fun i hi => ⟨sub (cur.states i hi).1,sub (cur.states i hi).2⟩,?_⟩
  intro i hi y hy sound pos
  obtain ⟨f,hf,eq⟩ := cur.marks _ hi _ hy sound
  rw [← eq,← mesh]
  exact a.stage le_rfl sound hf (eq.symm ▸ pos)

/-- All per-prefix estimates and the local motion rule are proved
from the same marked executions and geometric readouts. -/
structure Book (A : Clock m) (v : PrefixBook.Read Memory) (plan : Sampling.Plan m.F u)
    (j : ℕ) (D R Δ : ℝ) where
  ledger : PrefixBook.Ledger A.tracker v (plan.initialRoster j A.ε) D R Δ A.ε A.θ
  limit : R ≤ Mixed.radius A.D A.B
  project : ∀ {n t h F s}, A.tracker.Prefix 1 n t h F s → v.Safe R A.ε h →
    ∃ (a : PathLedger.Physical plan j A.D.p D Δ) (x : BornTags.Extras),
      a.book x = v.book h ∧ a.log.θ = A.θ ∧ a.log.ε = A.ε ∧ Current A v h F a

namespace Book
variable (z : Book A v plan j D R Δ)

include z in
theorem row (prev : A.tracker.Prefix 1 n t h F s) (safe : v.Safe R A.ε h) :
    A.SafeRow h F := by
  obtain ⟨_,_,_,_,he,cur⟩ := z.project prev safe
  exact cur.safe z.limit safe he

include z in
theorem conclusion {l : Finiteness.Limits}
    (scale : PrefixBook.Scale (plan.initialRoster j A.ε) l D R Δ A.ε A.θ) :
    PrefixBook.Result A.tracker v l D R Δ A.ε A.θ :=
  z.ledger.conclusion scale (ready (fun prev => z.row prev))

end Book
end Clock
end Cycle
end PeriodicEuler
end
end
