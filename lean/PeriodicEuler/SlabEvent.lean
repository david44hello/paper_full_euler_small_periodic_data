-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleTrace
public import PeriodicEuler.PassageSweep
public import PeriodicEuler.StripHistory

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle.SlabEvent

open AssignedStrips (Run Point Item Event)
open PrefixLink.CrossingGeometry Family
open PassageWindow (family)
open MeetingRule (input)

set_option autoImplicit false

/-! The incoming terms of Lemma 4.8 at one physical ticket. Both orientations
use the signed strengths in the ticket, including at a reflected endpoint. -/

/-- The entire list posted to one family. A crossing records the signed
singleton in the partner family. A merger retains both occurrences in
physical order, even when their strengths coincide. -/
inductive Posts {R : Run} (w : Bool) (p : Point) (σ : AssignedStrips.Segment R → ℝ)
    (a c : Family × ℝ) (u : UnitInteractions.Event) : List (Item R) → Prop where
  | empty (absent : input a c (family w) = 0) : Posts w p σ a c u []
  | contact {f : AssignedStrips.Segment R} {k : ℝ} (top : f.top = p)
      (sound : input a c (family w) = {σ f}) (partner : input a c .contact = {k})
      (wave : σ f = u.x) (value : k = u.k) (live : k ≠ 0) :
      Posts w p σ a c u [.contact f k]
  | opposite {f : AssignedStrips.Segment R} {v : ℝ} (top : f.top = p)
      (sound : input a c (family w) = {σ f}) (partner : input a c (family (!w)) = {v})
      (wave : σ f = if w then u.x else u.z) (value : v = if w then u.z else u.x)
      (live : v ≠ 0) (stationary : u.k = 0) :
      Posts w p σ a c u [.opposite f v]
  | same {f g : AssignedStrips.Segment R} {meet : f.top = g.top}
      (left : f.top = p) (right : g.top = p)
      (sound : input a c (family w) = {σ f} + {σ g})
      (first : σ f = u.x) (second : σ g = u.y)
      (negative : σ f < 0 ∨ σ g < 0) (stationary : u.k = 0)
      (distinct : f ≠ g) : Posts w p σ a c u [.same f g meet]

variable {D : Bool → Run} {point : Bool → Point} {strength : ∀ w, AssignedStrips.Segment (D w) → ℝ}

/-- One event supplies the contact history and both strip lists. -/
structure Realizes (point : Bool → Point) (strength : ∀ w, AssignedStrips.Segment (D w) → ℝ)
    (a c : Family × ℝ) (u : UnitInteractions.Event) (r : Event (D true) (D false)) : Prop where
  matchIn : StripHistory.Matches u (r.interaction (strength true) (strength false))
  w : Posts true (point true) (strength true) a c u (r.w (strength false))
  z : Posts false (point false) (strength false) a c u (r.z (strength true))

/-- Select the list for either orientation without transporting segments. -/
def items (strength : ∀ w, AssignedStrips.Segment (D w) → ℝ) (r : Event (D true) (D false)) :
    (w : Bool) → List (Item (D w))
  | true => r.w (strength false)
  | false => r.z (strength true)

theorem Realizes.posts {a c : Family × ℝ} {u : UnitInteractions.Event}
    {r : Event (D true) (D false)} (h : Realizes point strength a c u r) (w : Bool) :
    Posts w (point w) (strength w) a c u (items strength r w) := by
  cases w
  · exact h.z
  · exact h.w

/-- In a crossing the fast front is the left input and the slow front
is the right input. A same-family post keeps the two labels in order. -/
def Labels {R : Run} (w : Bool) (label : AssignedStrips.Segment R → ℕ)
    (i j : ℕ) : List (Item R) → Prop
  | [] => True
  | [.contact f _] | [.opposite f _] => label f = if w then i else j
  | [.same f g _] => label f = i ∧ label g = j
  | _ => False

private def Supplied (point : Bool → Point) (strength : ∀ w, AssignedStrips.Segment (D w) → ℝ)
    (label : ∀ w, AssignedStrips.Segment (D w) → ℕ) (i : ℕ) (a : Family × ℝ) : Prop :=
  ∀ w, a.1 = family w → ∃ s : AssignedStrips.Segment (D w),
    strength w s = a.2 ∧ s.top = point w ∧ label w s = i

private theorem classify {a c : Family × ℝ} {F : RiemannSolver} {l r : State}
    {u : UnitInteractions.Event} (ok : MeetingRule.Allowed a c)
    (ha : a.2 ≠ 0) (hc : c.2 ≠ 0)
    {i j : ℕ} {label : ∀ w, AssignedStrips.Segment (D w) → ℕ} (ne : i ≠ j)
    (left : Supplied point strength label i a) (right : Supplied point strength label j c)
    (slots : let v := MeetingRule.event F l r a c
             u.x = v.x ∧ u.y = v.y ∧ u.z = v.z ∧ u.k = v.k) :
    ∃ t : Event (D true) (D false), Realizes point strength a c u t ∧
      ∀ w, Labels w (label w) i j (items strength t w) := by
  have distinct {w : Bool} {s t : AssignedStrips.Segment (D w)}
      (ls : label w s = i) (lt : label w t = j) : s ≠ t :=
    fun eq => ne (ls.symm.trans ((congrArg (label w) eq).trans lt))
  obtain ⟨f,x⟩ := a
  obtain ⟨g,y⟩ := c
  change x ≠ 0 at ha
  change y ≠ 0 at hc
  obtain ⟨hx,hy,hz,hk⟩ := slots
  cases f <;> cases g <;> simp [MeetingRule.Allowed, LaunchSpeeds.rank] at ok
  all_goals
    simp only [MeetingRule.event, ContactInteraction.wEvent, ContactInteraction.zEvent,
      TwoSounds.solverEvent, TwoSounds.event] at hx hy hz hk
  · obtain ⟨s,hs,ps,ls⟩ := left true rfl
    obtain ⟨t,ht,pt,lt⟩ := right true rfl
    refine ⟨.wSame s t (ps.trans pt.symm), ⟨⟨hk,hz,hx.trans hs.symm,hy.trans ht.symm⟩,
      .same ps pt ?_ (hs.trans hx.symm) (ht.trans hy.symm) ?_ hk (distinct ls lt), .empty ?_⟩, ?_⟩
    · simp [input, family, hs, ht]
    · rwa [hs, ht]
    · simp [input, family]
    · intro w; cases w
      · trivial
      · exact ⟨ls,lt⟩
  · obtain ⟨s,hs,ps,ls⟩ := left true rfl
    refine ⟨.wContact s y, ⟨⟨hk,hx.trans hs.symm,hy,hz⟩,
      .contact ps ?_ ?_ (hs.trans hx.symm) hk.symm hc, .empty ?_⟩, ?_⟩
    · simp [input, family, hs]
    · simp [input]
    · simp [input, family]
    · intro w; cases w
      · trivial
      · exact ls
  · obtain ⟨s,hs,ps,ls⟩ := left true rfl
    obtain ⟨t,ht,pt,lt⟩ := right false rfl
    refine ⟨.opposite t s, ⟨⟨hk,hy,.inr ⟨hx.trans hs.symm,hz.trans ht.symm⟩⟩,
      .opposite ps ?_ ?_ (hs.trans hx.symm) (ht.trans hz.symm) ?_ hk,
      .opposite pt ?_ ?_ (ht.trans hz.symm) (hs.trans hx.symm) ?_ hk⟩, ?_⟩
    · simp [input, family, hs]
    · simp [input, family, ht]
    · rwa [ht]
    · simp [input, family, ht]
    · simp [input, family, hs]
    · rwa [hs]
    · intro w; cases w
      · exact lt
      · exact ls
  · obtain ⟨t,ht,pt,lt⟩ := right false rfl
    refine ⟨.zContact t x, ⟨⟨hk,hx.trans ht.symm,hy,hz⟩, .empty ?_,
      .contact pt ?_ ?_ (ht.trans hx.symm) hk.symm ha⟩, ?_⟩
    · simp [input, family]
    · simp [input, family, ht]
    · simp [input]
    · intro w; cases w
      · exact lt
      · trivial
  · obtain ⟨s,hs,ps,ls⟩ := left false rfl
    obtain ⟨t,ht,pt,lt⟩ := right false rfl
    refine ⟨.zSame s t (ps.trans pt.symm), ⟨⟨hk,hz,hx.trans hs.symm,hy.trans ht.symm⟩,
      .empty ?_, .same ps pt ?_ (hs.trans hx.symm) (ht.trans hy.symm) ?_ hk (distinct ls lt)⟩, ?_⟩
    · simp [input, family]
    · simp [input, family, hs, ht]
    · rwa [hs, ht]
    · intro w; cases w
      · exact ⟨ls,lt⟩
      · trivial

variable {G : Gas} {b : State} {m : GasSolver G b} {A : Clock m}
    {e : Ticket} {a : FirstStep.Pair A.D A.ε}

/-- Read both incident labels at the physical site. The threshold choice
changes only outgoing slots, so a single classification covers both solvers. -/
theorem exists_labeled_event (valid : e.Valid A) (pair : Ticket.PairRead A e a)
    (label : ∀ w, AssignedStrips.Segment (D w) → ℕ)
    (supply : ∀ w, ∀ i ∈ e.before.labels, e.before.site i 0 = e.site →
      ∀ σ, (e.trace i).kind = some (family w, σ) →
        ∃ seg : AssignedStrips.Segment (D w), strength w seg = σ ∧ seg.top = point w ∧
          label w seg = i) :
    ∃ t : Event (D true) (D false), Realizes point strength a.first a.next (a.choose A.θ) t ∧
      ∀ w, Labels w (label w) e.pair.1 e.pair.2 (items strength t w) := by
  have ne : e.pair.1 ≠ e.pair.2 :=
    fun eq => valid.incoming.faster.ne (congrArg e.before.speed eq.symm)
  apply classify (F := m.F) (l := a.left) (r := a.right) a.allowed
    (LaunchSpeeds.strength_ne a.one) (LaunchSpeeds.strength_ne a.two) ne
  · intro w hw
    apply supply w e.pair.1 valid.incoming.left rfl
    rw [pair.left, ← hw]
  · intro w hw
    apply supply w e.pair.2 valid.incoming.right valid.incoming.same
    rw [pair.right, ← hw]
  · rw [BinaryChoice.Meeting.choose]
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- The two posted segments of any merger are distinct, even at equal
signed strengths. No global injectivity of the label function is required. -/
theorem exists_event (valid : e.Valid A) (pair : Ticket.PairRead A e a)
    (label : ∀ w, AssignedStrips.Segment (D w) → ℕ)
    (supply : ∀ w, ∀ i ∈ e.before.labels, e.before.site i 0 = e.site →
      ∀ σ, (e.trace i).kind = some (family w, σ) →
        ∃ seg : AssignedStrips.Segment (D w), strength w seg = σ ∧ seg.top = point w ∧
          label w seg = i) :
    ∃ t : Event (D true) (D false), Realizes point strength a.first a.next (a.choose A.θ) t := by
  obtain ⟨t,h,_⟩ := exists_labeled_event valid pair label supply
  exact ⟨t,h⟩

end Cycle.SlabEvent
end PeriodicEuler
end
end
